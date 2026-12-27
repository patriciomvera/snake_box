import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s31306 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3408175) (lf 7305631313796454940698) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1144031962157006934) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758963909) (lf 8486322028001467220020) (lf 13758963909) (lf 13758963909)) (node (lf 6510321697) (lf 1022413883442593828) (lf 6510321697) (lf 6510321697))) (node (node (lf 1006739467) (lf 3514795) (lf 999887084515426336) (lf 1006739467)) (node (lf 12550758539) (lf 1144009971319816220) (lf 12550758539) (lf 12550758539)) (node (lf 51132727140365) (lf 8486466144289054965814) (lf 51132727140365) (lf 51132727140365)) (node (lf 109412288176133264657432618) (lf 6936615359831718608908) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10134659219) (lf 117653515763717) (lf 891813887195267128) (lf 10134659219)) (node (lf 12148170899) (lf 8043564137036567134252) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 8486511192379956658252) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 936825694213242892) (lf 974947) (lf 974947))) (node (node (lf 33537319477275) (lf 918834388467810358) (lf 33537319477275) (lf 33537319477275)) (node (lf 1515689) (lf 9298194935630231552044) (lf 1515689) (lf 1515689)) (node (lf 1810525) (lf 1022401787203895308) (lf 1810525) (lf 1810525)) (node (lf 140204511707358) (lf 8191093040436098662420) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 1204363) (lf 3178809) (lf 8191201130125690634266) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1135030259721961477) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007486189767) (lf 7896134304032744914996) (lf 127007486189767) (lf 127007486189767)) (node (lf 843875) (lf 138000520953904) (lf 843875) (lf 843875))) (node (node (lf 112709673787531) (lf 3457387) (lf 999889283538468900) (lf 112709673787531)) (node (lf 103915460059277) (lf 1035927976698888220) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 9372080996614564446262) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893029) (lf 5903651734897633214476) (lf 893029) (lf 893029))) (node (node (lf 12147957909) (lf 810742499852582956) (lf 8191291220809935880252) (lf 12147957909)) (node (lf 93089501971846011145191444) (lf 6863008545114027376684) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14832787605) (lf 8412697195586731589710) (lf 14832787605) (lf 14832787605)) (node (lf 8389566565) (lf 7674566188674247294990) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569877) (lf 927843783054671877) (lf 51131384569877) (lf 51131384569877)) (node (lf 33539064504365) (lf 8486322024702932336686) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305037) (lf 1022439170599796748) (lf 15101305037) (lf 15101305037)) (node (lf 3178761) (lf 891794094777942036) (lf 3178761) (lf 3178761)))) (node (node (node (lf 122887) (lf 3260743) (lf 8191093047033168429088) (lf 122887)) (node (lf 3825541159) (lf 1135033558256893957) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 9298167918430513791028) (lf 5973286981) (lf 5973286981)) (node (lf 1044961022799544484) (lf 124807186939964) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 13892722831) (lf 3252619) (lf 8117414160427787976742) (lf 13892722831)) (node (lf 1433647) (lf 1135019264605519900) (lf 1433647) (lf 1433647)) (node (lf 122609573945487) (lf 8412679170193105797178) (lf 122609573945487) (lf 122609573945487)) (node (lf 1135037413527748780) (lf 8117288045344570212364) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 2214797335) (lf 1144008872278605868) (lf 990906273405534288) (lf 2214797335)) (node (lf 828761849185206420) (lf 8486340038001930223660) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103367511432038389123694614) (lf 8412724221582542372950) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114783927) (lf 8117414147233648443406) (lf 17114783927) (lf 17114783927))) (node (node (lf 87971266216078) (lf 1008918475643289676) (lf 87971266216078) (lf 87971266216078)) (node (lf 12685058221) (lf 9298077843139431333934) (lf 12685058221) (lf 12685058221)) (node (lf 12913153249393756520526) (lf 1022431474555158548) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3227927) (lf 7674566193072293806102) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1187975) (lf 3473751) (lf 7305757417884556427296) (lf 1187975)) (node (lf 1400875) (lf 1008900880973791260) (lf 1400875) (lf 1400875)) (node (lf 5302214667) (lf 7896125297933001785398) (lf 5302214667) (lf 5302214667)) (node (lf 7047274597) (lf 1022439174357893188) (lf 7047274597) (lf 7047274597))) (node (node (lf 5436219409) (lf 3506559) (lf 96762929332272) (lf 5436219409)) (node (lf 1450033) (lf 1144034160575987740) (lf 1450033) (lf 1450033)) (node (lf 6510223439) (lf 9372080998813587701818) (lf 6510223439) (lf 6510223439)) (node (lf 17114718383) (lf 8191183108030599725068) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269787) (lf 963869282075574277) (lf 1269787) (lf 1269787)) (node (lf 1107986675685277846) (lf 8412679162496524402732) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1794139) (lf 9298194960918998990938) (lf 1794139) (lf 1794139)) (node (lf 2056411) (lf 8117261028144852451348) (lf 2056411) (lf 2056411))) (node (node (lf 1843361) (lf 1135020364117164039) (lf 1843361) (lf 1843361)) (node (lf 12617973920) (lf 9298140893534214635566) (lf 12617973920) (lf 12617973920)) (node (lf 140202699579599) (lf 1022424877887946778) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326241) (lf 936831191234363414) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286731) (lf 3260721) (lf 8191075029336124031002) (lf 286731)) (node (lf 125905692598437) (lf 1026940568519524357) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412634141899923931268) (lf 7896044232040197341236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510223393) (lf 1022431475628900388) (lf 6510223393) (lf 6510223393))) (node (node (lf 9597722763) (lf 3457381) (lf 6936768495413189017636) (lf 9597722763)) (node (lf 26941055082509) (lf 927840484519739420) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947084) (lf 8486484158687564480566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941707) (lf 5903624713299868942348) (lf 1941707) (lf 1941707))) (node (node (lf 10403111059) (lf 123151744991239) (lf 8191291218610912624696) (lf 10403111059)) (node (lf 12550824099) (lf 9297942734051098345516) (lf 12550824099) (lf 12550824099)) (node (lf 6107586627) (lf 9298185946023162839116) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 999876089399148556) (lf 811059) (lf 811059))) (node (node (lf 51129237069845) (lf 981884783251111990) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178124558541550665770) (lf 6862999539014284247086) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605901) (lf 792710506875322380) (lf 68725718605901) (lf 68725718605901)) (node (lf 1040481) (lf 792714902438805524) (lf 1040481) (lf 1040481)))) (node (node (node (lf 1597587) (lf 3359035) (lf 8117450182627737239578) (lf 1597587)) (node (lf 96218610196643) (lf 1144037459580928096) (lf 96218610196643) (lf 96218610196643)) (node (lf 127008023044291) (lf 9298086853637220974644) (lf 127008023044291) (lf 127008023044291)) (node (lf 1859779) (lf 124806381633584) (lf 1859779) (lf 1859779))) (node (node (lf 918813498284261508) (lf 3375473) (lf 8191291207615796346916) (lf 918813498284261508)) (node (lf 130304812916909) (lf 927843783054671900) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535523106831) (lf 8265060181606887161914) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389501029) (lf 693631312589963276) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256632912558071889926) (lf 918828890909671468) (lf 936857579513495614) (lf 10256632912558071889926)) (node (lf 93091568025196665124454420) (lf 8043600165833586163756) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14765670548) (lf 8486511193479468286030) (lf 14765670548) (lf 14765670548)) (node (lf 8523800679) (lf 738668408375377934) (lf 8523800679) (lf 8523800679))) (node (node (lf 85837127663780156267462668) (lf 1008908577555300357) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723570860077) (lf 7600896323561772761134) (lf 68723570860077) (lf 68723570860077)) (node (lf 1135030266232520908) (lf 1022408384407977998) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3293449) (lf 999880487445446676) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1171591) (lf 3375437) (lf 747685504979615776) (lf 1171591)) (node (lf 7046766629) (lf 1144040758250029158) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 9298194940028278063156) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 1130525564877914172) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13892968591) (lf 3375485) (lf 990883183661137958) (lf 13892968591)) (node (lf 34637770711055) (lf 1008919572671741980) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609439662223) (lf 8265123232001670463546) (lf 122609439662223) (lf 122609439662223)) (node (lf 909391) (lf 738667308863750156) (lf 909391) (lf 909391))) (node (node (lf 3825410069) (lf 918829986595848197) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930791) (lf 8043699245025388494892) (lf 34638441930791) (lf 34638441930791)) (node (lf 1108007568553951430) (lf 9298185951520720978006) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577798329) (lf 999877188910563342) (lf 16577798329) (lf 16577798329))) (node (node (lf 122056529330318) (lf 1135019264605519877) (lf 122056529330318) (lf 122056529330318)) (node (lf 1135011022429913260) (lf 8265069182209072152622) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101321435) (lf 1022413882503069718) (lf 15101321435) (lf 15101321435)) (node (lf 3162395) (lf 738672808166719510) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1187973) (lf 3227993) (lf 8191201133424225517600) (lf 1187973)) (node (lf 3020251147) (lf 1144008871808172060) (lf 3020251147) (lf 3020251147)) (node (lf 14698520779) (lf 8486421108292781178934) (lf 14698520779) (lf 14698520779)) (node (lf 15638257833) (lf 1022439174492110918) (lf 15638257833) (lf 15638257833))) (node (node (lf 14026940559) (lf 98965106622469) (lf 936845485422542896) (lf 14026940559)) (node (lf 11879702697) (lf 1144037459110920220) (lf 11879702697) (lf 11879702697)) (node (lf 123709085573325) (lf 8486430127586663841868) (lf 123709085573325) (lf 123709085573325)) (node (lf 7449944113) (lf 846753701665669132) (lf 7449944113) (lf 7449944113))) (node (node (lf 50031738707979) (lf 1008905281637974068) (lf 50031738707979) (lf 50031738707979)) (node (lf 1405154423445192728) (lf 8265123224305089069100) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 104576584816600607743361050) (lf 9298185957018279116896) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 114852565098911132447113276) (lf 6789122476433113088020) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11208532131) (lf 1144027564110495822) (lf 11208532131) (lf 11208532131)) (node (lf 1597507) (lf 9371954891426951331886) (lf 1597507) (lf 1597507)) (node (lf 9371954918371161194702) (lf 1022413883174158368) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3309861) (lf 8191246163922941165590) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 738675007189975066) (lf 1138821)) (node (lf 8412526037914533249156) (lf 1135026961925505114) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 9371783757939645825076) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890896033) (lf 1130506871703568422) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10403045515) (lf 3408231) (lf 8191147092427720228900) (lf 10403045515)) (node (lf 90673421238059478307651620) (lf 1135006070465789980) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724033677) (lf 8486511180285328752694) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958091) (lf 6936642381429482881036) (lf 1958091) (lf 1958091))) (node (node (lf 14161240211) (lf 126452897726492) (lf 8191345261806441168952) (lf 14161240211)) (node (lf 33538661834773) (lf 7527082324569524437036) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728707) (lf 9372081008709192351820) (lf 1728707) (lf 1728707)) (node (lf 2023635) (lf 6789068429939049660430) (lf 2023635) (lf 2023635))) (node (node (lf 18143888187405) (lf 1135007169977434117) (lf 18143888187405) (lf 18143888187405)) (node (lf 94905178124557991190806554) (lf 8043591159733843034158) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332555702301) (lf 76972458229772) (lf 53332555702301) (lf 53332555702301)) (node (lf 3195139) (lf 828743699457835028) (lf 3195139) (lf 3195139)))) (node (node (node (lf 172037) (lf 3506491) (lf 8191291202118238208026) (lf 172037)) (node (lf 127005875364007) (lf 1035953267547095140) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 9298122882434240004148) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280644) (lf 1022424879901212728) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 1171471) (lf 3482023) (lf 6936768496512700645414) (lf 1171471)) (node (lf 130303739076749) (lf 1035930175722176540) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 9371864826031473524794) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389500973) (lf 8191048000041778364428) (lf 8389500973) (lf 8389500973))) (node (node (lf 12282175639) (lf 1008900880973791237) (lf 990906273405468734) (lf 12282175639)) (node (lf 103915996995749) (lf 9297978762848117375020) (lf 103915996995749) (lf 103915996995749)) (node (lf 1761367) (lf 9371972923417646891086) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 8117315068041846112270) (lf 7986798647) (lf 7986798647))) (node (node (lf 14966595739) (lf 1135009369000722437) (lf 14966595739) (lf 14966595739)) (node (lf 68723570810909) (lf 9297996778346138517550) (lf 68723570810909) (lf 68723570810909)) (node (lf 69825498701915) (lf 124804099932174) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 936830092259754004) (lf 3211535) (lf 3211535)))) (node (node (node (lf 139271) (lf 3490125) (lf 7674638256163890004000) (lf 139271)) (node (lf 12416524455) (lf 1144052852877934716) (lf 12416524455) (lf 12416524455)) (node (lf 15638012101) (lf 7600896327959819272246) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288167) (lf 114357464334398) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 2214731791) (lf 3473789) (lf 8560226090190170095654) (lf 2214731791)) (node (lf 97318524477583) (lf 981902372551442460) (lf 97318524477583) (lf 97318524477583)) (node (lf 8781587041621250719886) (lf 8412724206189379584058) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927727) (lf 747674509863337996) (lf 7449927727) (lf 7449927727))) (node (node (lf 5973155865) (lf 1135002771930857477) (lf 5973155865) (lf 5973155865)) (node (lf 34638307581975) (lf 9371864818334892130348) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553853078) (lf 9372081014206750490710) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16510681272) (lf 5903651739295679725588) (lf 16510681272) (lf 16510681272))) (node (node (lf 10625756950164750401552) (lf 1144026464598868044) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 69823216672815) (lf 9371873826633658515502) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202833862863) (lf 1022431474689376278) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440925) (lf 8117315072439892623382) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1253521) (lf 3391835) (lf 999887084515213344) (lf 1253521)) (node (lf 11745468587) (lf 918829986595848220) (lf 11745468587) (lf 11745468587)) (node (lf 13893197963) (lf 8043708257722201391158) (lf 13893197963) (lf 13893197963)) (node (lf 893027) (lf 124809334456408) (lf 893027) (lf 893027))) (node (node (lf 11879587985) (lf 94560953008133) (lf 8560289146082511536176) (lf 11879587985)) (node (lf 797232803100295312) (lf 1144040757645852700) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 123709085556937) (lf 8265105227498765598796) (lf 123709085556937) (lf 123709085556937)) (node (lf 860241) (lf 936825693676224524) (lf 860241) (lf 860241))) (node (node (lf 12550627467) (lf 1135006071070359604) (lf 12550627467) (lf 12550627467)) (node (lf 1515703) (lf 9371927868729675431980) (lf 1515703) (lf 1515703)) (node (lf 121510733439131) (lf 9372081019704308629600) (lf 121510733439131) (lf 121510733439131)) (node (lf 139104999932092) (lf 7674566191972782178324) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 8338730055520019054755) (lf 1026938369496236037) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 9371981913024715604014) (lf 14161600707) (lf 14161600707)) (node (lf 6510338137) (lf 124805307678752) (lf 6510338137) (lf 6510338137)) (node (lf 3260711) (lf 8560226081394077073430) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3408183) (lf 7674674281662374150170) (lf 1138823)) (node (lf 30239724216359) (lf 1144034161180262490) (lf 30239724216359) (lf 30239724216359)) (node (lf 113812943986883) (lf 8412634130898297126964) (lf 113812943986883) (lf 113812943986883)) (node (lf 123709957996704) (lf 1022431475763118118) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1155085) (lf 3539303) (lf 846766895805202468) (lf 1155085)) (node (lf 103915728511147) (lf 927841584031383580) (lf 103915728511147) (lf 103915728511147)) (node (lf 8707854109071898132676) (lf 9298185933928534933558) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056363) (lf 8117234002149041668108) (lf 2056363) (lf 2056363))) (node (node (lf 10182728842672787832836) (lf 139646432673797) (lf 8117459208518689669180) (lf 10182728842672787832836)) (node (lf 31339638464533) (lf 8264952087519248678956) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 8486466157483194499150) (lf 14430134419) (lf 14430134419)) (node (lf 1859795) (lf 6051225688587089690638) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521677) (lf 1144014369836744758) (lf 51129505521677) (lf 51129505521677)) (node (lf 1126003273486385306) (lf 7527091332868290822190) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123709890977997) (lf 1022431474018287628) (lf 123709890977997) (lf 123709890977997)) (node (lf 3416479) (lf 846758097967349780) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1220741) (lf 3547567) (lf 6493992592248802672672) (lf 1220741)) (node (lf 8486322024707362447494) (lf 1135032459483644004) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 4899528773) (lf 9298140896832749518900) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132933) (lf 1130511271226540092) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9961593105863934074886) (lf 3391859) (lf 7674674288259443916838) (lf 9961593105863934074886)) (node (lf 8707655931444491223180) (lf 963882476215304220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945543) (lf 9298086856935755857978) (lf 122609573945543) (lf 122609573945543)) (node (lf 15906676909) (lf 6936696424625011425292) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429905047) (lf 1035922479140667397) (lf 122052099637310) (lf 14429905047)) (node (lf 101716973625493) (lf 7896044227642150830124) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 8265123247394833252438) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023639) (lf 8117360104038119899150) (lf 2023639) (lf 2023639))) (node (node (lf 10403111055) (lf 1144016568860000314) (lf 10403111055) (lf 10403111055)) (node (lf 16980091067) (lf 8043699246124900122670) (lf 16980091067) (lf 16980091067)) (node (lf 52232909938767) (lf 1022420479438716948) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195157) (lf 8191345242015231868948) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335889) (lf 3440975) (lf 7674674284960909033504) (lf 335889)) (node (lf 15637749925) (lf 837764092583575580) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 8412553067204515938358) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266394278) (lf 1022425980218163268) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 3383707) (lf 846773492874969136) (lf 3288473613)) (node (lf 8781442908838841073806) (lf 1008926169741606940) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 9298185936127558189114) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 7231916387398939181068) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780629) (lf 1144009971790233646) (lf 10805780629) (lf 10805780629)) (node (lf 101717107957927) (lf 9298086849239174463532) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549291054346977304) (lf 9371954915616207143002) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 1007707) (lf 6936669407425293664276) (lf 1007707) (lf 1007707))) (node (node (lf 10625756950164750401552) (lf 1026933971449659397) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685025441) (lf 9298122879135705120814) (lf 12685025441) (lf 12685025441)) (node (lf 140202699612375) (lf 1022413882771505178) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178785) (lf 828744800714293270) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1646745) (lf 3539291) (lf 936836689329520672) (lf 1646745)) (node (lf 11745452195) (lf 1008901980485435420) (lf 11745452195) (lf 11745452195)) (node (lf 1679437) (lf 9371873831031705026614) (lf 1679437) (lf 1679437)) (node (lf 909355) (lf 999920071810465884) (lf 909355) (lf 909355))) (node (node (lf 1204243) (lf 102258473926661) (lf 936849882932035640) (lf 1204243)) (node (lf 3959873587) (lf 6862972516317008347180) (lf 3959873587) (lf 3959873587)) (node (lf 941365585509941392) (lf 8265123241897275113548) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974965) (lf 8117450174931155845132) (lf 974965) (lf 974965))) (node (node (lf 120409073868939) (lf 1144013270459334708) (lf 120409073868939) (lf 120409073868939)) (node (lf 12416622745) (lf 9371954890327439704108) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 9372081023002843512934) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457101795695841518534718) (lf 6936714443421567451156) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 55528894308389) (lf 1135024762163740679) (lf 55528894308389) (lf 55528894308389)) (node (lf 11953940561512800755716) (lf 7600878312461798129716) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 6510338081) (lf 124805307891744) (lf 6510338081) (lf 6510338081)) (node (lf 3440941) (lf 6789122479731647971354) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 286725) (lf 3440943) (lf 7674566195271317061658) (lf 286725)) (node (lf 99517413499043) (lf 1008926169741606917) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840344261) (lf 9297978767246163886132) (lf 125907840344261) (lf 125907840344261)) (node (lf 6510288977) (lf 1022420480512458788) (lf 6510288977) (lf 6510288977))) (node (node (lf 1812045835) (lf 3375461) (lf 8191345248612301635616) (lf 1812045835)) (node (lf 6862972516324592599178) (lf 819754091852234780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 51132458639373) (lf 9298122883533751631926) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958125) (lf 7674485122781442850828) (lf 1958125) (lf 1958125))) (node (node (lf 10403094675) (lf 119852807454725) (lf 8191246182614638837816) (lf 10403094675)) (node (lf 12550856883) (lf 8264925065921484406828) (lf 12550856883) (lf 12550856883)) (node (lf 6107619411) (lf 9298167931624653324364) (lf 6107619411) (lf 6107619411)) (node (lf 974931) (lf 8117504218126684389388) (lf 974931) (lf 974931))) (node (node (lf 51129505521691) (lf 927841584031383557) (lf 51129505521691) (lf 51129505521691)) (node (lf 1515673) (lf 9371981911925203976236) (lf 1515673) (lf 1515673)) (node (lf 53332555817037) (lf 1022405085738827788) (lf 53332555817037) (lf 53332555817037)) (node (lf 1148555360443678942) (lf 747678906165018644) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1335435) (lf 3211577) (lf 891797393312825370) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1135030260326170720) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 8043708256622689763380) (lf 127008023060679) (lf 127008023060679)) (node (lf 811075) (lf 1022424879364341808) (lf 811075) (lf 811075))) (node (node (lf 112711552835723) (lf 3506539) (lf 8191246171619522560036) (lf 112711552835723)) (node (lf 103915728511141) (lf 1135007169977434140) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 7600977394952135344186) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1024109) (lf 6051225687487578062860) (lf 1024109) (lf 1024109))) (node (node (lf 810731505810817156) (lf 819749699107340332) (lf 990895278289256508) (lf 810731505810817156)) (node (lf 93091568025198314593337380) (lf 7527091331768779194412) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14161584277) (lf 9298140911126400680014) (lf 14161584277) (lf 14161584277)) (node (lf 8389566517) (lf 8117288046444081840142) (lf 8389566517) (lf 8389566517))) (node (node (lf 51131384569869) (lf 963872580610506757) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 9297978763947629002798) (lf 33539064504349) (lf 33539064504349)) (node (lf 16980386013) (lf 1044959917515800588) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 936830091722735636) (lf 3211529) (lf 3211529)))) (node (node (node (lf 188423) (lf 3293511) (lf 6494001599448057430048) (lf 188423)) (node (lf 7046766631) (lf 1135033558995271782) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 9371954894725486215220) (lf 7047028805) (lf 7047028805)) (node (lf 1062975421309026468) (lf 138001326473276) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 113811198713999) (lf 3449251) (lf 8191201136722760400934) (lf 113811198713999)) (node (lf 34637904994343) (lf 1144026463994478620) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439695047) (lf 8486466146488078221370) (lf 122609439695047) (lf 122609439695047)) (node (lf 1957999) (lf 8191075021639542636556) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 1144008872412823596) (lf 999913472794493008) (lf 3825410071)) (node (lf 846776247694688404) (lf 9297996777246626889772) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 122609976631495) (lf 8486511197877514797142) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 936826793187852302) (lf 16577781975) (lf 16577781975))) (node (node (lf 999887088542466190) (lf 1008918475777507404) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 16980091061) (lf 9371864819434403758126) (lf 16980091061) (lf 16980091061)) (node (lf 123710025195735) (lf 1022405086409916438) (lf 123710025195735) (lf 123710025195735)) (node (lf 3277079) (lf 8117288050842128351254) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253511) (lf 3490135) (lf 7674692299359418548256) (lf 1253511)) (node (lf 3154485291) (lf 1026915279751708700) (lf 3154485291) (lf 3154485291)) (node (lf 99739700883462732043010058) (lf 8043699250522946633782) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047274537) (lf 1044959921273897028) (lf 7047274537) (lf 7047274537))) (node (node (lf 9731956877) (lf 3539327) (lf 990888681219276848) (lf 9731956877)) (node (lf 3288719405) (lf 1026943867054456860) (lf 3288719405) (lf 3288719405)) (node (lf 5436465169) (lf 8043708269816829296716) (lf 5436465169) (lf 5436465169)) (node (lf 16040714415) (lf 846753699920838668) (lf 16040714415) (lf 16040714415))) (node (node (lf 50029725442067) (lf 981883680853491717) (lf 50029725442067) (lf 50029725442067)) (node (lf 1107986125593821334) (lf 8486466138791496826924) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608357357961290) (lf 9371981937213971415130) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056379) (lf 8191048004439824875540) (lf 2056379) (lf 2056379))) (node (node (lf 15100813457) (lf 1135020364855738446) (lf 15100813457) (lf 15100813457)) (node (lf 12617908384) (lf 9371927869829187059758) (lf 12617908384) (lf 12617908384)) (node (lf 14967038159) (lf 1022431474957811738) (lf 14967038159) (lf 14967038159)) (node (lf 3178789) (lf 82469278171158) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 6936714446720102334490) (lf 286739)) (node (lf 125906229502117) (lf 1035947767908483077) (lf 125906229502117) (lf 125906229502117)) (node (lf 1630279) (lf 8043618184630142189620) (lf 1630279) (lf 1630279)) (node (lf 123710025212113) (lf 124805576327204) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 10403029131) (lf 3506533) (lf 7231916400593078714404) (lf 10403029131)) (node (lf 33538393350157) (lf 981883680853491740) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827939107644646129676) (lf 9298140897932261146678) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941675) (lf 6051198665889813790732) (lf 1941675) (lf 1941675))) (node (node (lf 12013723795) (lf 123154362794012) (lf 8560226100085774745656) (lf 12013723795)) (node (lf 12550824083) (lf 9371729710346070769708) (lf 12550824083) (lf 12550824083)) (node (lf 6107586579) (lf 9371972922318135263308) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 8191345237617185357836) (lf 679987) (lf 679987))) (node (node (lf 33537051025421) (lf 1008906378532012037) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550665754) (lf 7527082325669036064814) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 51133398229021) (lf 1022413881831981068) (lf 51133398229021) (lf 51133398229021)) (node (lf 1024097) (lf 7674638249566820237332) (lf 1024097) (lf 1024097)))) (node (node (node (lf 1597603) (lf 3391803) (lf 8191246166121964421146) (lf 1597603)) (node (lf 127004935774371) (lf 1144037459110920199) (lf 127004935774371) (lf 127004935774371)) (node (lf 127008023109831) (lf 9371873829932193398836) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859747) (lf 1022438073504071728) (lf 1859747) (lf 1859747))) (node (node (lf 7527046280383705464964) (lf 3408241) (lf 990882084149723172) (lf 7527046280383705464964)) (node (lf 130304007577741) (lf 963872580610506780) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232238784527) (lf 8412634134196832010298) (lf 52232238784527) (lf 52232238784527)) (node (lf 7315693645) (lf 7674539165976971395084) (lf 7315693645) (lf 7315693645))) (node (node (lf 10256777027746147745798) (lf 963864887183458348) (lf 990900775847247934) (lf 10256777027746147745798)) (node (lf 93091568025198314593222676) (lf 8264961094718503436332) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14094467220) (lf 9298167932724164952142) (lf 14094467220) (lf 14094467220)) (node (lf 8523800663) (lf 7674584203072756809742) (lf 8523800663) (lf 8523800663))) (node (node (lf 85837127663781805736230924) (lf 1008908580038639674) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 68723570860061) (lf 7896044228741662457902) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826911) (lf 1022413881966198798) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 8117450179329202356244) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1237127) (lf 3391821) (lf 8191102054232423186464) (lf 1237127)) (node (lf 3825606697) (lf 1144052852273938437) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 9371981916323250487348) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798886) (lf 124807723647038) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7600842263877932630150) (lf 3391869) (lf 999890383050096678) (lf 7600842263877932630150)) (node (lf 91277957943850287122169894) (lf 1035941170838618140) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532684431) (lf 8486484160886587736122) (lf 131405532684431) (lf 131405532684431)) (node (lf 909359) (lf 7674584201973245181964) (lf 909359) (lf 909359))) (node (node (lf 5972893717) (lf 927837185984806917) (lf 5972893717) (lf 5972893717)) (node (lf 34638441930775) (lf 8265060173910305767468) (lf 34638441930775) (lf 34638441930775)) (node (lf 999917328870719638) (lf 9371972927815693402198) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2015464) (lf 990869989521817614) (lf 2015464) (lf 2015464))) (node (node (lf 122056126677134) (lf 1135019265209892940) (lf 122056126677134) (lf 122056126677134)) (node (lf 34638576148527) (lf 8412643134799017001006) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025162959) (lf 124804636590102) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244315) (lf 8191093041535610290198) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1253509) (lf 3277145) (lf 936836688792502304) (lf 1253509)) (node (lf 3959808043) (lf 810743593928343580) (lf 3959808043) (lf 3959808043)) (node (lf 13758980235) (lf 9298077847537477845046) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 124808529117264) (lf 15638241481) (lf 15638241481))) (node (node (lf 10805715085) (lf 100064618266629) (lf 8117504237917893689392) (lf 10805715085)) (node (lf 11879702673) (lf 1135032458745249820) (lf 11879702673) (lf 11879702673)) (node (lf 114912858316945) (lf 9298086866831360507980) (lf 114912858316945) (lf 114912858316945)) (node (lf 7449747505) (lf 8117414146134136815628) (lf 7449747505) (lf 7449747505))) (node (node (lf 10404368996933625331722) (lf 1026919677798285317) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1405154423310975000) (lf 8412697176895033917484) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 104576584825607806998102042) (lf 9371972933313251541088) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104127525053) (lf 6936696429023057936404) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11476967587) (lf 981902372551442437) (lf 11476967587) (lf 11476967587)) (node (lf 4765294659) (lf 8486529190285791756334) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1022418281220735008) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 936831191771381782) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 747682204699901978) (lf 1204357)) (node (lf 8412526040113556504708) (lf 1144034160575987717) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 7600977391653600460852) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123709958095056) (lf 124805710331942) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 11476885643) (lf 3424615) (lf 6936804524210208047140) (lf 11476885643)) (node (lf 90673421238059478307651596) (lf 1144013269854748700) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301325) (lf 9298167919530025418806) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958059) (lf 666609714825691148) (lf 1958059) (lf 1958059))) (node (node (lf 7748434236364146507923) (lf 138546786828293) (lf 936852081955291196) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 7600869300864496861228) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728659) (lf 8043744299713359953998) (lf 1728659) (lf 1728659)) (node (lf 2023603) (lf 7305577264003856629774) (lf 2023603) (lf 2023603))) (node (node (lf 33537319477269) (lf 1135007170581987382) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399648939) (lf 8264952088618760306734) (lf 103916399648939) (lf 103916399648939)) (node (lf 68725987057693) (lf 124803965501452) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227907) (lf 7674674278363839266836) (lf 3227907) (lf 3227907)))) (node (node (node (lf 303109) (lf 3522875) (lf 999883785980543002) (lf 303109)) (node (lf 6715398561535624495238) (lf 1035953267681312868) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466157489772093574) (lf 9371909858729212428340) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076773038304280612) (lf 999900278990553144) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 43433863553039) (lf 3506545) (lf 8117360117232259432486) (lf 43433863553039)) (node (lf 130304812884109) (lf 1135009369000722460) (lf 130304812884109) (lf 130304812884109)) (node (lf 100949364644900102929465358) (lf 8043708259921224646714) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7315497005) (lf 6051252709085342334988) (lf 7315497005) (lf 7315497005))) (node (node (lf 14429659287) (lf 1008900883457245228) (lf 999913472794427454) (lf 14429659287)) (node (lf 103915996995733) (lf 9371765739143089799212) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587207) (lf 9298194954321929224270) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986667575) (lf 8191102044336818536462) (lf 7986667575) (lf 7986667575))) (node (node (lf 10805764239) (lf 1135009369605242938) (lf 10805764239) (lf 10805764239)) (node (lf 68723570745373) (lf 9371783754641110941742) (lf 68723570745373) (lf 68723570745373)) (node (lf 53332690001999) (lf 1022401787740766228) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244303) (lf 8191291198819703324692) (lf 3244303) (lf 3244303)))) (node (node (node (lf 204805) (lf 3539277) (lf 792721501253402656) (lf 204805)) (node (lf 15637749927) (lf 783720896249823260) (lf 15637749927) (lf 15637749927)) (node (lf 15638077641) (lf 7896044233139708969014) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 138002668585022) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473615) (lf 3506557) (lf 7674674293757002055728) (lf 3288473615)) (node (lf 131403384938639) (lf 1008923970718318620) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 8486511182484352008250) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 8117315066942334484492) (lf 8523735119) (lf 8523735119))) (node (node (lf 10268893333) (lf 1135002772535476270) (lf 10268893333) (lf 10268893333)) (node (lf 93696104730989123407855654) (lf 8265069181109560524844) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 8412724223781565628506) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1900728) (lf 6051225691885624573972) (lf 1900728) (lf 1900728))) (node (node (lf 1297089471455658008) (lf 963883575726948357) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 1432179320012849198) (lf 8043744282121173909550) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 15101321423) (lf 124804636803094) (lf 15101321423) (lf 15101321423)) (node (lf 3473693) (lf 6936768487716607623190) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1384593) (lf 3440987) (lf 8191237162221244547104) (lf 1384593)) (node (lf 11611234467) (lf 927837185984806940) (lf 11611234467) (lf 11611234467)) (node (lf 14698504387) (lf 8265069186607118663734) (lf 14698504387) (lf 14698504387)) (node (lf 893003) (lf 124809468690520) (lf 893003) (lf 893003))) (node (node (lf 14027071633) (lf 95666571690012) (lf 846777889176649784) (lf 14027071633)) (node (lf 1466419) (lf 1144052852273938460) (lf 1466419) (lf 1466419)) (node (lf 123709085556881) (lf 8486466156383682871372) (lf 123709085556881) (lf 123709085556881)) (node (lf 860209) (lf 76971720032268) (lf 860209) (lf 860209))) (node (node (lf 14698111115) (lf 1135006071204577332) (lf 14698111115) (lf 14698111115)) (node (lf 12416639145) (lf 8412724198492798189612) (lf 12416639145) (lf 12416639145)) (node (lf 121510733373595) (lf 9298194966416557129828) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 720657310145576980) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 1035945568885194757) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 9372080992216517935150) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 53332690018337) (lf 1022424878290599968) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309863) (lf 999881586957287446) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 828746999737548826) (lf 1204359)) (node (lf 56628540153895) (lf 1026943867054456837) (lf 56628540153895) (lf 56628540153895)) (node (lf 118210990497987) (lf 8486421107193269551156) (lf 118210990497987) (lf 118210990497987)) (node (lf 123709823778976) (lf 124805710544934) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 42334217805837) (lf 3359083) (lf 8191201135623248773156) (lf 42334217805837)) (node (lf 97318390292621) (lf 963870381587218460) (lf 97318390292621) (lf 97318390292621)) (node (lf 8117504253868195217548) (lf 9371972910223507357750) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1663147) (lf 8191020978444014092300) (lf 1663147) (lf 1663147))) (node (node (lf 10182836929063844724740) (lf 139646903238684) (lf 8191246184813662093372) (lf 10182836929063844724740)) (node (lf 64325255864357) (lf 8486313016404165951532) (lf 64325255864357) (lf 64325255864357)) (node (lf 14698569923) (lf 9298122896727891165262) (lf 14698569923) (lf 14698569923)) (node (lf 1859763) (lf 6125039686479826386958) (lf 1859763) (lf 1859763))) (node (node (lf 51131384602653) (lf 1144014369970962486) (lf 51131384602653) (lf 51131384602653)) (node (lf 9224218816401005428890) (lf 7600878309163263246382) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 139103322218715) (lf 124803965714444) (lf 139103322218715) (lf 139103322218715)) (node (lf 3482023) (lf 846758099712180244) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1351813) (lf 3195205) (lf 6936714450018637217824) (lf 1351813)) (node (lf 8486322024707295297670) (lf 1144039658134208517) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5436416071) (lf 9371927873127721943092) (lf 5436416071) (lf 5436416071)) (node (lf 128108474179749) (lf 1022425979681292348) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 9731956875) (lf 3424627) (lf 828753596807315494) (lf 9731956875)) (node (lf 8707709976289488486540) (lf 981896874993221660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967751) (lf 9371873833230728282170) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484301) (lf 720652910354235404) (lf 16980484301) (lf 16980484301))) (node (node (lf 7896026202252887867526) (lf 1135001672419213317) (lf 999920069864292414) (lf 7896026202252887867526)) (node (lf 103915996881045) (lf 8043618180232095678508) (lf 103915996881045) (lf 103915996881045)) (node (lf 52232641470535) (lf 8412697199984778100822) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023607) (lf 8191147080333092323342) (lf 2023607) (lf 2023607))) (node (node (lf 14966546583) (lf 1144016568994218042) (lf 14966546583) (lf 14966546583)) (node (lf 103916399665325) (lf 8265060175009817395246) (lf 103916399665325) (lf 103916399665325)) (node (lf 69825364451415) (lf 1130506870495608852) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277077) (lf 5903651740395191353366) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598033) (lf 3457359) (lf 828750298272432160) (lf 598033)) (node (lf 12416589993) (lf 918828887084204060) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 9297996782744185028662) (lf 6107537483) (lf 6107537483)) (node (lf 9076843046387410583718) (lf 1022431477776384068) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 5435957261) (lf 3408255) (lf 8117414165925346115632) (lf 5435957261)) (node (lf 1071953480082866318) (lf 1026940568519524380) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 53331750412365) (lf 9371972912422530613306) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040911055) (lf 7674674273965792755724) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393365) (lf 1144009971924451374) (lf 12416393365) (lf 12416393365)) (node (lf 101717107859607) (lf 9371873825534146887724) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549287205854838808) (lf 8486529214475047567450) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1007675) (lf 693635710636474388) (lf 1007675) (lf 1007675))) (node (node (lf 1319065) (lf 1035941170838618117) (lf 1319065) (lf 1319065)) (node (lf 12416589985) (lf 9371909855430677545006) (lf 12416589985) (lf 12416589985)) (node (lf 14967070935) (lf 846761398985261082) (lf 14967070935) (lf 14967070935)) (node (lf 3211553) (lf 8117396137233185439766) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646761) (lf 3277151) (lf 8117504229121800667168) (lf 1646761)) (node (lf 12550791339) (lf 1026916379263352860) (lf 12550791339) (lf 12550791339)) (node (lf 44535388921925) (lf 8043744286519220420662) (lf 44535388921925) (lf 44535388921925)) (node (lf 811083) (lf 5903597691702104670220) (lf 811083) (lf 811083))) (node (node (lf 1543675923) (lf 102263507337244) (lf 101160975843384) (lf 1543675923)) (node (lf 12282405043) (lf 7527055302971760164908) (lf 12282405043) (lf 12282405043)) (node (lf 1008921229322190992) (lf 9298140910026889052236) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958563) (lf 8191237151226128269324) (lf 958563) (lf 958563))) (node (node (lf 981886983751221386) (lf 837769590141796357) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1515701) (lf 8486529189186280128556) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029609626) (lf 1022395190134030348) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1148555360443678942) (lf 738671706910261268) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 55528894341157) (lf 1135024762902249558) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495683) (lf 7896026217641687826484) (lf 13490495683) (lf 13490495683)) (node (lf 6510321753) (lf 1022439171941974048) (lf 6510321753) (lf 6510321753)) (node (lf 3457325) (lf 6936696432321592819738) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548869) (lf 3457327) (lf 720660608680460314) (lf 548869)) (node (lf 125905692565667) (lf 1008926172224684122) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369576645) (lf 9371765743541136310324) (lf 15369576645) (lf 15369576645)) (node (lf 53332287299617) (lf 1022424878559035428) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 5033271307) (lf 3391845) (lf 6936723459416915230756) (lf 5033271307)) (node (lf 1417261) (lf 837768490630152220) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 9371909859828724056118) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941731) (lf 8117206980551277395980) (lf 1941731) (lf 1941731))) (node (node (lf 12013707411) (lf 123151744991237) (lf 936849883469054008) (lf 12013707411)) (node (lf 12282388643) (lf 8412499018511429255212) (lf 12282388643) (lf 12282388643)) (node (lf 5839151171) (lf 9371954907919625748556) (lf 5839151171) (lf 5839151171)) (node (lf 974899) (lf 8191291194421656813580) (lf 974899) (lf 974899))) (node (node (lf 15944730714125) (lf 963870384741597238) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 9372080991117006307372) (lf 1531963) (lf 1531963)) (node (lf 68725987057755) (lf 1022407284762116108) (lf 68725987057755) (lf 68725987057755)) (node (lf 1040509) (lf 7674593213570546450452) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1597579) (lf 3277113) (lf 84668301426714) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1135030260460388448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118211393151171) (lf 8265069185507607035956) (lf 118211393151171) (lf 118211393151171)) (node (lf 1876195) (lf 1022425978875985968) (lf 1876195) (lf 1876195))) (node (node (lf 112711552868493) (lf 3539307) (lf 936838888352776228) (lf 112711552868493)) (node (lf 97318390243469) (lf 1144014369366392860) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 7896125300132025040954) (lf 1695823) (lf 1695823)) (node (lf 893005) (lf 6789095450437302304780) (lf 893005) (lf 893005))) (node (node (lf 1237015) (lf 837764092583575557) (lf 999902477678215228) (lf 1237015)) (node (lf 93091568025198314593337364) (lf 7600878308063751618604) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832672917) (lf 9371927887421373104206) (lf 14832672917) (lf 14832672917)) (node (lf 7852564533) (lf 8191075022739054264334) (lf 7852564533) (lf 7852564533))) (node (node (lf 85837127663781805736280084) (lf 963872583764852794) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570860085) (lf 9371765740242601426990) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218701) (lf 1022399588314824718) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227913) (lf 81369766543380) (lf 3227913) (lf 3227913)))) (node (node (node (lf 319495) (lf 3342663) (lf 747685503234785312) (lf 319495)) (node (lf 3288670245) (lf 1144040757645852677) (lf 3288670245) (lf 3288670245)) (node (lf 5973352521) (lf 9298185932829023305780) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 990895278759051324) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 3187075) (lf 936839987327385638) (lf 11745222795)) (node (lf 26941189316623) (lf 963883575726948380) (lf 26941189316623) (lf 26941189316623)) (node (lf 113813078204559) (lf 9298122885732774887482) (lf 113813078204559) (lf 113813078204559)) (node (lf 909415) (lf 6493992581253686394892) (lf 909415) (lf 909415))) (node (node (lf 5972893719) (lf 810743593928343557) (lf 8560289163674697580624) (lf 5972893719)) (node (lf 846777897163456660) (lf 9371783753541599313964) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122609976631447) (lf 9298167937122211463254) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781943) (lf 78071231660046) (lf 16577781943) (lf 16577781943))) (node (node (lf 122056529363094) (lf 1026932871938015237) (lf 122056529363094) (lf 122056529363094)) (node (lf 16980091053) (lf 7896134300734210031662) (lf 16980091053) (lf 16980091053)) (node (lf 123710025195727) (lf 1022408384944848918) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293463) (lf 6936714444521079078934) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384583) (lf 3178841) (lf 846764696781946912) (lf 1384583)) (node (lf 3020251171) (lf 1035922479140667420) (lf 3020251171) (lf 3020251171)) (node (lf 13893214411) (lf 8265060179407863906358) (lf 13893214411) (lf 13893214411)) (node (lf 15638257893) (lf 1022431477910601798) (lf 15638257893) (lf 15638257893))) (node (node (lf 10805715087) (lf 3244417) (lf 999895880608235568) (lf 10805715087)) (node (lf 11215841098488869093392) (lf 1035951066443415580) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510223437) (lf 8265069198701746569292) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712428351662) (lf 7305757406889440149516) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 50031738724379) (lf 1008905279020367877) (lf 50031738724379) (lf 50031738724379)) (node (lf 1515577) (lf 9298122878036193493036) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357961242) (lf 9372081016405773746266) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566557) (lf 6051252713483388846100) (lf 8389566557) (lf 8389566557))) (node (node (lf 1335331) (lf 1144027563506122757) (lf 1335331) (lf 1335331)) (node (lf 12349472928) (lf 8412724199592309817390) (lf 12349472928) (lf 12349472928)) (node (lf 17114587351) (lf 1022407286104293408) (lf 17114587351) (lf 17114587351)) (node (lf 3195173) (lf 990874387568115734) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 738675005445144602) (lf 548883)) (node (lf 6641602578041397330052) (lf 1135026961187028997) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 47834058006599) (lf 8264979113515059462196) (lf 47834058006599) (lf 47834058006599)) (node (lf 123710025212065) (lf 999889283874275364) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 11476770955) (lf 3539301) (lf 7674638258362913259556) (lf 11476770955)) (node (lf 33538124849165) (lf 1008905279020367900) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114897932) (lf 9371927874227233570870) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1958115) (lf 6493920523659648335884) (lf 1958115) (lf 1958115))) (node (node (lf 14161207443) (lf 125351036682245) (lf 990893079266000952) (lf 14161207443)) (node (lf 6863008549520194945170) (lf 6715425585324827770924) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761491) (lf 9298194953222417596492) (lf 1761491) (lf 1761491)) (node (lf 111830139851395718072385586) (lf 8560280119092047478796) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 51129237069837) (lf 1008906381015384118) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550600218) (lf 7600869301964008489006) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718605853) (lf 1022420478901846028) (lf 68725718605853) (lf 68725718605853)) (node (lf 211114689265760) (lf 8117360107336654782484) (lf 211114689265760) (lf 211114689265760)))) (node (node (node (lf 7158066364012550996100) (lf 3440955) (lf 936833390794637338) (lf 7158066364012550996100)) (node (lf 100617059360931) (lf 1144037459715145824) (lf 100617059360931) (lf 100617059360931)) (node (lf 7896134315035445444742) (lf 8043744285419708792884) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 1022439173015715888) (lf 1876069) (lf 1876069))) (node (node (lf 918828891447050372) (lf 3441009) (lf 999889283538681892) (lf 918828891447050372)) (node (lf 103915460010125) (lf 981886979388424220) (lf 103915460010125) (lf 103915460010125)) (node (lf 43435743043599) (lf 8486421110491804434490) (lf 43435743043599) (lf 43435743043599)) (node (lf 7315693613) (lf 693631314334793740) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517546404981246148614) (lf 981879282806915077) (lf 999907975236206654) (lf 84023517546404981246148614)) (node (lf 103916265447603) (lf 8412535047308448284716) (lf 103916265447603) (lf 103916265447603)) (node (lf 120960373522580) (lf 9371954909019137376334) (lf 120960373522580) (lf 120960373522580)) (node (lf 8523800631) (lf 738668410120208398) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805797015) (lf 1008908580172857402) (lf 10805797015) (lf 10805797015)) (node (lf 33538661785629) (lf 8264979110216524578862) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690034775) (lf 1022424877082640398) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 8191237155624174780436) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1368199) (lf 3440973) (lf 6936768493214165762080) (lf 1368199)) (node (lf 11342766245) (lf 1144052852743716988) (lf 11342766245) (lf 11342766245)) (node (lf 15638012103) (lf 9372080995515052818484) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 114355853721662) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 1187857) (lf 3416479) (lf 936839987864404006) (lf 1187857)) (node (lf 91277957880799342247591950) (lf 1135020364117164060) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8781650092566125297862) (lf 9298140900131284402234) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735143) (lf 8117306059743079727116) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825475609) (lf 1008901980485435397) (lf 3825475609) (lf 3825475609)) (node (lf 31339772698647) (lf 8412634126500250615852) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553951382) (lf 9298194958719975735382) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16510681272) (lf 7674521155976508391444) (lf 16510681272) (lf 16510681272))) (node (node (lf 1318945) (lf 1144026463994478597) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 8486430111093989425198) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862871) (lf 1022424877619511318) (lf 140202833862871) (lf 140202833862871)) (node (lf 3277083) (lf 6936723451720333836310) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1384581) (lf 3293529) (lf 87966836310048) (lf 1384581)) (node (lf 3959775267) (lf 819750793317302300) (lf 3959775267) (lf 3959775267)) (node (lf 13893198019) (lf 9371864823832450269238) (lf 13893198019) (lf 13893198019)) (node (lf 15638241449) (lf 999913473130086480) (lf 15638241449) (lf 15638241449))) (node (node (lf 11879456909) (lf 138547525812229) (lf 8191291214212866113584) (lf 11879456909)) (node (lf 11879686313) (lf 1144039658134208540) (lf 11879686313) (lf 11879686313)) (node (lf 123709085573321) (lf 9371873843126332932172) (lf 123709085573321) (lf 123709085573321)) (node (lf 893033) (lf 8191201122429109239820) (lf 893033) (lf 893033))) (node (node (lf 12550627475) (lf 1035926877187244037) (lf 12550627475) (lf 12550627475)) (node (lf 12416639157) (lf 8486484153190006341676) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350219) (lf 9298194964217533874272) (lf 122610379350219) (lf 122610379350219)) (node (lf 139105000063196) (lf 720657308400746516) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12013838499) (lf 1008923973201428566) (lf 12013838499) (lf 12013838499)) (node (lf 13356277955) (lf 9371972905825460846638) (lf 13356277955) (lf 13356277955)) (node (lf 6510338141) (lf 1022420480244023328) (lf 6510338141) (lf 6510338141)) (node (lf 3211559) (lf 8117504223624242528278) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 8117360110635189665818) (lf 1335429)) (node (lf 8412526040113757855876) (lf 1144034161046044762) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217785703672605851654) (lf 8043699249423435006004) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123709958095008) (lf 1022424878693253158) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 13624369291) (lf 3457383) (lf 828752497295687716) (lf 13624369291)) (node (lf 90673421238057828838834188) (lf 837769590141796380) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323533) (lf 9371954895824997842998) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859787) (lf 7674512144379207122956) (lf 1859787) (lf 1859787))) (node (node (lf 1220629) (lf 138547391594524) (lf 990895278289043516) (lf 1220629)) (node (lf 33538930286629) (lf 7896017206044386557996) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698602707) (lf 8265105228598277226574) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 7674512145478718750734) (lf 2056419) (lf 2056419))) (node (node (lf 51129505521685) (lf 1135007170716205110) (lf 51129505521685) (lf 51129505521685)) (node (lf 1126003273486450858) (lf 9297969756748374245422) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 68725718491165) (lf 1022424876948422668) (lf 68725718491165) (lf 68725718491165)) (node (lf 3260675) (lf 828743701202665492) (lf 3260675) (lf 3260675)))) (node (node (node (lf 565253) (lf 3309887) (lf 8191345245313766752282) (lf 565253)) (node (lf 8486285992611741450374) (lf 1135032458745249797) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466157489704943750) (lf 8265123228703135580212) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 107598382910851810972958756) (lf 124807186726972) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 9961448974183116652550) (lf 3539313) (lf 8191147093527231856678) (lf 9961448974183116652550)) (node (lf 6936768500368374268044) (lf 1144016568389681180) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929432590) (lf 8265069188806141919290) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484325) (lf 6493974566855176880140) (lf 16980484325) (lf 16980484325))) (node (node (lf 12282159251) (lf 1026915279751708677) (lf 1044949469739221054) (lf 12282159251)) (node (lf 103916265447589) (lf 7527109346167288709164) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232775721031) (lf 9371981930616901648462) (lf 52232775721031) (lf 52232775721031)) (node (lf 2089207) (lf 6936768483318561112078) (lf 2089207) (lf 2089207))) (node (node (lf 14966595735) (lf 1135009369739460666) (lf 14966595735) (lf 14966595735)) (node (lf 12685107381) (lf 7600977388355065577518) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701911) (lf 720657310883774484) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 8560226080294565445652) (lf 3260687) (lf 3260687)))) (node (node (node (lf 335877) (lf 3359055) (lf 8117360113933724549152) (lf 335877)) (node (lf 11879653541) (lf 810742494416699420) (lf 11879653541) (lf 11879653541)) (node (lf 1044949476249747652) (lf 8043618185729653817398) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 135805189808295) (lf 138003473989694) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5435957263) (lf 3539325) (lf 828759094365454384) (lf 5435957263)) (node (lf 792729753094504590) (lf 1135024762163740700) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8781650092566125265038) (lf 9298167921729048674362) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735087) (lf 6936768482219049484300) (lf 8523735087) (lf 8523735087))) (node (node (lf 10805780631) (lf 1135002772669693998) (lf 10805780631) (lf 10805780631)) (node (lf 93696104730989123407855638) (lf 8412643133699505373228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054346977352) (lf 8486511200076538052698) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1024123) (lf 6493947549655459119124) (lf 1024123) (lf 1024123))) (node (node (lf 1297089471455658000) (lf 981897974504865797) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12685090993) (lf 8265105211006091182126) (lf 12685090993) (lf 12685090993)) (node (lf 17114603743) (lf 1022439171270885398) (lf 17114603743) (lf 17114603743)) (node (lf 3490077) (lf 6936804516513626652694) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1646737) (lf 3473755) (lf 7674737335355692335136) (lf 1646737)) (node (lf 12550774955) (lf 963865983540641820) (lf 12550774955) (lf 12550774955)) (node (lf 14698504331) (lf 8412643139197063512118) (lf 14698504331) (lf 14698504331)) (node (lf 892971) (lf 127558583386200) (lf 892971) (lf 892971))) (node (node (lf 14027202705) (lf 98959536390149) (lf 8117414170323392626744) (lf 14027202705)) (node (lf 3691421747) (lf 6641611587432091074604) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229322191048) (lf 9298122895628379537484) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 663601) (lf 990868890009976844) (lf 663601) (lf 663601))) (node (node (lf 14698373275) (lf 1144013269854748677) (lf 14698373275) (lf 14698373275)) (node (lf 12416639129) (lf 8486511174787770613804) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 9371981942711529554020) (lf 122610245066907) (lf 122610245066907)) (node (lf 8523735103) (lf 8117288049742616723476) (lf 8523735103) (lf 8523735103))) (node (node (lf 29140078338083) (lf 1135024762163740677) (lf 29140078338083) (lf 29140078338083)) (node (lf 1613893) (lf 6863008549512073887796) (lf 1613893) (lf 1613893)) (node (lf 6510338129) (lf 1022425977802244128) (lf 6510338129) (lf 6510338129)) (node (lf 3375405) (lf 6051252716781923729434) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335431) (lf 3473719) (lf 846761396502233114) (lf 1335431)) (node (lf 30239724199971) (lf 1026943869269082208) (lf 30239724199971) (lf 30239724199971)) (node (lf 127007083520195) (lf 9298077846437966217268) (lf 127007083520195) (lf 127007083520195)) (node (lf 1859683) (lf 846773493613166640) (lf 1859683) (lf 1859683))) (node (node (lf 80999653353768227677749252) (lf 3391851) (lf 936838887815757860) (lf 80999653353768227677749252)) (node (lf 103915460059301) (lf 981884780365135900) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707800064226900869260) (lf 9298194941127789690934) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023323630321834) (lf 6936651388628737638412) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10182836931263069331460) (lf 139647037456412) (lf 936852082492309564) (lf 10182836931263069331460)) (node (lf 33538661720085) (lf 9297969755648862617644) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698569875) (lf 9371909873022863589454) (lf 14698569875) (lf 14698569875)) (node (lf 1728691) (lf 6493974567954688507918) (lf 1728691) (lf 1728691))) (node (node (lf 33537050976269) (lf 918836583665713157) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126002723126591642) (lf 7896026214343152943150) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14832853197) (lf 990868890479984652) (lf 14832853197) (lf 14832853197)) (node (lf 3514795) (lf 8117414150532183326740) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1613957) (lf 3293509) (lf 7674584212968361459744) (lf 1613957)) (node (lf 2751782949) (lf 1144039658604183652) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 8412724202890844700724) (lf 5973286983) (lf 5973286983)) (node (lf 1062977070778040516) (lf 936852083230507068) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 96216999387275) (lf 3473779) (lf 8117396146029278461990) (lf 96216999387275)) (node (lf 8707709974640019669132) (lf 1008918473160097820) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858267791) (lf 8043744288718243676218) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484269) (lf 7674566187574735667212) (lf 16980484269) (lf 16980484269))) (node (node (lf 1253401) (lf 1135001673023848492) (lf 936857580050448454) (lf 1253401)) (node (lf 846777897163571364) (lf 8264979109117012951084) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232641372183) (lf 9298140915524447191126) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783975) (lf 7674674275065304383502) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966546575) (lf 981896874993221637) (lf 14966546575) (lf 14966546575)) (node (lf 139100906021045) (lf 8412634127599762243630) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825364451407) (lf 1022424877485293588) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 693636810148102166) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598041) (lf 3490127) (lf 8191183119025716002848) (lf 598041)) (node (lf 15637815465) (lf 963864884028997660) (lf 15637815465) (lf 15637815465)) (node (lf 5302214723) (lf 9371783759039157452854) (lf 5302214723) (lf 5302214723)) (node (lf 9076870067985174806694) (lf 124807723810884) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288604689) (lf 3441023) (lf 8191201142220318539824) (lf 3288604689)) (node (lf 1071953480082833550) (lf 1035947767908483100) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436465229) (lf 9298194943326812946490) (lf 5436465229) (lf 5436465229)) (node (lf 16040911023) (lf 828739303156154380) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416458905) (lf 837768490630152197) (lf 12416458905) (lf 12416458905)) (node (lf 135802102669463) (lf 8043744281021662281772) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210438467608) (lf 9298185953719744233562) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2072827) (lf 7674539170375017906196) (lf 2072827) (lf 2072827))) (node (node (lf 1319057) (lf 1135020364117164037) (lf 1319057) (lf 1319057)) (node (lf 103366442483872) (lf 8265123225404600696878) (lf 103366442483872) (lf 103366442483872)) (node (lf 14967070927) (lf 1022420479841370138) (lf 14967070927) (lf 14967070927)) (node (lf 3244321) (lf 846759197478977558) (lf 3244321) (lf 3244321)))) (node (node (node (lf 7379454317793767374980) (lf 3318163) (lf 8191291205416773091360) (lf 7379454317793767374980)) (node (lf 11745452171) (lf 1035923578652311580) (lf 11745452171) (lf 11745452171)) (node (lf 42336231399437) (lf 8265105215404137693238) (lf 42336231399437) (lf 42336231399437)) (node (lf 811051) (lf 6051171644292049518604) (lf 811051) (lf 811051))) (node (node (lf 1812111379) (lf 112155286536197) (lf 990893079265787960) (lf 1812111379)) (node (lf 12550840499) (lf 7600842279266732589100) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322158224) (lf 9371927886321861476428) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958547) (lf 8117459182130410602508) (lf 958547) (lf 958547))) (node (node (lf 18143888236565) (lf 837769595174993974) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 9298185928430976794668) (lf 12416622761) (lf 12416622761)) (node (lf 9224362949183415074970) (lf 1022398488668962828) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 140204511772910) (lf 7231862348601457147924) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 88253503491431971867082756) (lf 1144031961552699397) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758931139) (lf 8043600170231632674868) (lf 13758931139) (lf 13758931139)) (node (lf 6510321745) (lf 1044959918857977888) (lf 6510321745) (lf 6510321745)) (node (lf 3506477) (lf 720660606935629850) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 155659) (lf 3211569) (lf 8117288053041151606810) (lf 155659)) (node (lf 125906229436579) (lf 1008926172358901850) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369609413) (lf 7527109350565335220276) (lf 15369609413) (lf 15369609413)) (node (lf 6510288929) (lf 1022425978070679588) (lf 6510288929) (lf 6510288929))) (node (node (lf 1812062219) (lf 3424613) (lf 8191102056431446442020) (lf 1812062219)) (node (lf 33538393350181) (lf 918833285130780700) (lf 33538393350181) (lf 33538393350181)) (node (lf 100344237589254090412032012) (lf 8265123229802647207990) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056429) (lf 5682263784414951669772) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 123154228576284) (lf 8117504242315940200504) (lf 14161191059)) (node (lf 12282388627) (lf 8486285994806401679404) (lf 12282388627) (lf 12282388627)) (node (lf 5839151123) (lf 8486529206778466173004) (lf 5839151123) (lf 5839151123)) (node (lf 811091) (lf 990868890010189836) (lf 811091) (lf 811091))) (node (node (lf 33537051025429) (lf 981884780365135877) (lf 33537051025429) (lf 33537051025429)) (node (lf 34638710399003) (lf 6715425586424339398702) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555816989) (lf 1022408384273760268) (lf 53332555816989) (lf 53332555816989)) (node (lf 8523849825) (lf 6936768486617095995412) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 1335443) (lf 3309881) (lf 990876586591371290) (lf 1335443)) (node (lf 88859811120685952419553286) (lf 1144037459110920197) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127007486173379) (lf 8486430114392524308532) (lf 127007486173379) (lf 127007486173379)) (node (lf 1892579) (lf 1022431476434206768) (lf 1892579) (lf 1892579))) (node (node (lf 774698310208405636) (lf 3285391) (lf 8117504231320823922724) (lf 774698310208405636)) (node (lf 103915728511117) (lf 918836583665713180) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784583) (lf 8043699252721969889338) (lf 52232238784583) (lf 52232238784583)) (node (lf 892973) (lf 6936669403027247153164) (lf 892973) (lf 892973))) (node (node (lf 47832447000599) (lf 918828887084204037) (lf 8191345264005464424508) (lf 47832447000599)) (node (lf 93091568007182266614972436) (lf 7896026213243641315372) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14765670596) (lf 8412724217184495861838) (lf 14765670596) (lf 14765670596)) (node (lf 2023543) (lf 6936714440123032567822) (lf 2023543) (lf 2023543))) (node (node (lf 85837127663781805736280076) (lf 981886979388424197) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 33539064438813) (lf 7527109347266800336942) (lf 33539064438813) (lf 33539064438813)) (node (lf 16980353229) (lf 1022405085873045518) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 990873288056487956) (lf 3260681) (lf 3260681)))) (node (node (node (lf 581639) (lf 3244363) (lf 7674593220167616217120) (lf 581639)) (node (lf 3825541157) (lf 1144040758115811430) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 9371972909123995729972) (lf 7047159881) (lf 7047159881)) (node (lf 57731273252903) (lf 999902478013808700) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13892706443) (lf 3219847) (lf 91265371193382) (lf 13892706443)) (node (lf 34637904994319) (lf 981897974504865820) (lf 34637904994319) (lf 34637904994319)) (node (lf 131406606491847) (lf 9371909862027747311674) (lf 131406606491847) (lf 131406606491847)) (node (lf 1040495) (lf 6936714439023520940044) (lf 1040495) (lf 1040495))) (node (node (lf 2214797333) (lf 837765192095219717) (lf 999920069864292440) (lf 2214797333)) (node (lf 1499191) (lf 7600977387255553949740) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 9371954913417183887446) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577650871) (lf 990869989521604622) (lf 16577650871) (lf 16577650871))) (node (node (lf 122056529363086) (lf 1035940071326973957) (lf 122056529363086) (lf 122056529363086)) (node (lf 139100905971885) (lf 8043708253324154880046) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202833862875) (lf 1130494776001740822) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326231) (lf 7674584207470803320854) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646727) (lf 3211609) (lf 8117414157129253093408) (lf 1646727)) (node (lf 3959791659) (lf 1135001672419213340) (lf 3959791659) (lf 3959791659)) (node (lf 13758980291) (lf 8412634131997808754742) (lf 13758980291) (lf 13758980291)) (node (lf 15638257865) (lf 124807858028614) (lf 15638257865) (lf 15638257865))) (node (node (lf 11879456911) (lf 95666571689989) (lf 8191246178216592326704) (lf 11879456911)) (node (lf 11879702701) (lf 1135030259721961500) (lf 11879702701) (lf 11879702701)) (node (lf 114912858317001) (lf 8412643151291691417676) (lf 114912858317001) (lf 114912858317001)) (node (lf 909417) (lf 7674692288364302270476) (lf 909417) (lf 909417))) (node (node (lf 50031738707987) (lf 1008905281503756340) (lf 50031738707987) (lf 50031738707987)) (node (lf 11511025036863824265240) (lf 9371909854331165917228) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 104576584825608357357895706) (lf 8486529217773582450784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389566525) (lf 6493974571253223391252) (lf 8389566525) (lf 8389566525))) (node (node (lf 2617548835) (lf 1144027563976278094) (lf 2617548835) (lf 2617548835)) (node (lf 103366442483872) (lf 9298167915131978907694) (lf 103366442483872) (lf 103366442483872)) (node (lf 17114587343) (lf 1022408385615937568) (lf 17114587343) (lf 17114587343)) (node (lf 3260709) (lf 999881586957074454) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 7674584209669826576410) (lf 77978150488493595035746308)) (node (lf 8412490009117514285188) (lf 1135026961791287386) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 47834057990211) (lf 9297996781644673400884) (lf 47834057990211) (lf 47834057990211)) (node (lf 123710025113761) (lf 1022420480646676518) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 13624254603) (lf 3359079) (lf 8117360116132747804708) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 1035926877187244060) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510062301381) (lf 8412724203990356328502) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056431) (lf 6789068428839538032652) (lf 2056431) (lf 2056431))) (node (node (lf 12013756563) (lf 126450682527749) (lf 999900278654959672) (lf 12013756563)) (node (lf 1482805) (lf 6862999537914772619308) (lf 1482805) (lf 1482805)) (node (lf 1794259) (lf 9371981929517390020684) (lf 1794259) (lf 1794259)) (node (lf 2023651) (lf 6051198666989325418510) (lf 2023651) (lf 2023651))) (node (node (lf 51131384569883) (lf 1008906381149601846) (lf 51131384569883) (lf 51131384569883)) (node (lf 94905178115550791936065562) (lf 7896017207143898185774) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725987057741) (lf 1130506869958737932) (lf 68725987057741) (lf 68725987057741)) (node (lf 3162371) (lf 8191147083631627206676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 106501) (lf 3473723) (lf 8117504225823265783834) (lf 106501)) (node (lf 127005338427555) (lf 1035953265466703877) (lf 127005338427555) (lf 127005338427555)) (node (lf 8486430125394151096454) (lf 8265105214304626065460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731139018789) (lf 1130506872911527992) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 918828891648401540) (lf 3457393) (lf 8191345250811324891172) (lf 918828891648401540)) (node (lf 130304812884133) (lf 1008908577555300380) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232104501263) (lf 9298077849736501100602) (lf 52232104501263) (lf 52232104501263)) (node (lf 8389501005) (lf 8117261023746805940236) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256777044238889312262) (lf 981879285692973100) (lf 114355115524158) (lf 10256777044238889312262)) (node (lf 101716973740181) (lf 8486322023603420708908) (lf 101716973740181) (lf 101716973740181)) (node (lf 14765555860) (lf 9298185947122674466894) (lf 14765555860) (lf 14765555860)) (node (lf 7986798679) (lf 8191093037137563779086) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805797007) (lf 1026922976333217797) (lf 10805797007) (lf 10805797007)) (node (lf 68723570810925) (lf 8412553062806469427246) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690034767) (lf 1022431474152505358) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162383) (lf 8191246162823429537812) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1630343) (lf 3457357) (lf 792721499508572192) (lf 1630343)) (node (lf 11879653543) (lf 1144052852273938439) (lf 11879653543) (lf 11879653543)) (node (lf 14027399365) (lf 7527109351664846848054) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777095) (lf 124808529051710) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1140973581) (lf 3441021) (lf 8191291208715307974694) (lf 1140973581)) (node (lf 91277957943849737030778894) (lf 1144027563506122780) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8191291231262545068174) (lf 9371927876426256826426) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 6936723446222775697420) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972959257) (lf 1008901982968873006) (lf 5972959257) (lf 5972959257)) (node (lf 34638307680295) (lf 9298077842039919706156) (lf 34638307680295) (lf 34638307680295)) (node (lf 1108003719927611542) (lf 9371981935014948159574) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2015416) (lf 675621313871790100) (lf 2015416) (lf 2015416))) (node (node (lf 1297054836503805968) (lf 1144026464464650316) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 69823216705583) (lf 9298086850338686091310) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101321431) (lf 1022425977131155478) (lf 15101321431) (lf 15101321431)) (node (lf 3375389) (lf 7674593214670058078230) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1646725) (lf 3359067) (lf 990879885126254624) (lf 1646725)) (node (lf 3959775243) (lf 837765192095219740) (lf 3959775243) (lf 3959775243)) (node (lf 14698537163) (lf 7896134305132256542774) (lf 14698537163) (lf 14698537163)) (node (lf 1049465172316979368) (lf 1022439175163199568) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14026940557) (lf 139647037456389) (lf 999895880608448560) (lf 14026940557)) (node (lf 11879686289) (lf 1135033558256893980) (lf 11879686289) (lf 11879686289)) (node (lf 123709085573265) (lf 8043744298613848326220) (lf 123709085573265) (lf 123709085573265)) (node (lf 7315726417) (lf 891789696731430924) (lf 7315726417) (lf 7315726417))) (node (node (lf 14698111123) (lf 1135006070465789957) (lf 14698111123) (lf 14698111123)) (node (lf 12416639157) (lf 9298140892434703007788) (lf 12416639157) (lf 12416639157)) (node (lf 122610379350171) (lf 9371981940512506298464) (lf 122610379350171) (lf 122610379350171)) (node (lf 139105000063164) (lf 7305631310497920057364) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 12013854883) (lf 1008923973335646294) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 9298194936729743179822) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 1130506871300915232) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227943) (lf 8191291199919214952470) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 828746997992718362) (lf 1597573)) (node (lf 1368103) (lf 1144034160575987719) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 8265060178308352278580) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1013431976714698912) (lf 1022425978204897318) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7453250302387237781643) (lf 3506535) (lf 846766894060372004) (lf 7453250302387237781643)) (node (lf 90673421238059478307602444) (lf 918834384642424860) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 8486529194683838267446) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859755) (lf 666609716570521612) (lf 1859755) (lf 1859755))) (node (node (lf 83417800140907063963435012) (lf 138547525812252) (lf 999902477678002236) (lf 83417800140907063963435012)) (node (lf 33538930286613) (lf 8043591158634331406380) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134467) (lf 8412679181188222074958) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 666610816082149390) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477261) (lf 1144014369366392837) (lf 33537319477261) (lf 33537319477261)) (node (lf 1126003273486450842) (lf 9371756733043346669614) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101305051) (lf 1022425976460066828) (lf 15101305051) (lf 15101305051)) (node (lf 3326211) (lf 8191183112428646236180) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1155205) (lf 3350935) (lf 6125057710773940551712) (lf 1155205)) (node (lf 8486322021408760414342) (lf 1135032459349426276) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 8486484157588052852788) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 1022424880169648188) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9961593089371192508422) (lf 3359091) (lf 6936804525309719674918) (lf 9961593089371192508422)) (node (lf 8707709976289488486564) (lf 927853678659469340) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644899552838074382) (lf 8486430117691059191866) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906676941) (lf 6789122472035066576908) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429642899) (lf 1026915281966759980) (lf 120952453791806) (lf 14429642899)) (node (lf 103916265447573) (lf 7600896322462261133356) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232775720983) (lf 9372081009808703979598) (lf 52232775720983) (lf 52232775720983)) (node (lf 2023655) (lf 7674638246268285353998) (lf 2023655) (lf 2023655))) (node (node (lf 14966595727) (lf 1144016568389681157) (lf 14966595727) (lf 14966595727)) (node (lf 12685107373) (lf 7896125293534955274286) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701903) (lf 1022405086275698708) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178773) (lf 999880487445659668) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204817) (lf 3408207) (lf 828750296527601696) (lf 204817)) (node (lf 12416524453) (lf 819749693805658140) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 8264979114614571089974) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 122052435230782) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731789) (lf 3359103) (lf 7231970450385677025328) (lf 2214731789)) (node (lf 1071953480082866342) (lf 1144031961552699420) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8781650092016033906830) (lf 9371954898024021098554) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 792710504392294412) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416393367) (lf 1144009971319816197) (lf 12416393367) (lf 12416393367)) (node (lf 93696104730988573316399126) (lf 8486430109994477797420) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12691792317210438467608) (lf 9298167939321234718810) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1040507) (lf 6789095454835348815892) (lf 1040507) (lf 1040507))) (node (node (lf 1297089471455625232) (lf 1008919572671741957) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12685090977) (lf 8486466139891008454702) (lf 12685090977) (lf 12685090977)) (node (lf 122610245099727) (lf 1022405086678351898) (lf 122610245099727) (lf 122610245099727)) (node (lf 3522845) (lf 7674674279463350894614) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1384601) (lf 3490139) (lf 891800693055733792) (lf 1384601)) (node (lf 11611234443) (lf 981880382318559260) (lf 11611234443) (lf 11611234443)) (node (lf 8043708269824413548682) (lf 9298086854736732602422) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 909387) (lf 999920070199853148) (lf 909387) (lf 909387))) (node (node (lf 7674638256168252850316) (lf 100064618266652) (lf 8191201146618365050936) (lf 7674638256168252850316)) (node (lf 3959857203) (lf 6715398563727063498796) (lf 3959857203) (lf 3959857203)) (node (lf 8265082710607389065360) (lf 9371909871923351961676) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13577299093589848621104) (lf 7305793435686459179020) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 120409073868947) (lf 1144013270325116980) (lf 120409073868947) (lf 120409073868947)) (node (lf 12416622761) (lf 9298167914032467279916) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956933029675210) (lf 9372081021903331885156) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8523604031) (lf 8191075026037589147668) (lf 8523604031) (lf 8523604031))) (node (node (lf 55528357437477) (lf 1135024762768031830) (lf 55528357437477) (lf 55528357437477)) (node (lf 11953940559313576148996) (lf 7527091336166825705524) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 53332689952801) (lf 1022431475360464928) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391789) (lf 6493974574551758274586) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 8117414153830718210074) (lf 1597575)) (node (lf 56628540203047) (lf 1035951066443415557) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393167559) (lf 9371864822732938641460) (lf 118211393167559) (lf 118211393167559)) (node (lf 827491) (lf 1022420481317765168) (lf 827491) (lf 827491))) (node (node (lf 81000833945388945089052676) (lf 3441003) (lf 90165859565604) (lf 81000833945388945089052676)) (node (lf 95119232770189) (lf 1008906378532012060) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 9371981917422762115126) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 675616915825278988) (lf 1941613) (lf 1941613))) (node (node (lf 12147925139) (lf 810742494416699397) (lf 8117504244514963456060) (lf 12147925139)) (node (lf 64324987297813) (lf 9371756731943835041836) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832787653) (lf 8265123242996786741326) (lf 14832787653) (lf 14832787653)) (node (lf 1126035161941164210) (lf 720654009865863182) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 51129237020685) (lf 918836587491065914) (lf 51129237020685) (lf 51129237020685)) (node (lf 1548349) (lf 8264961095818015064110) (lf 1548349) (lf 1548349)) (node (lf 16980353243) (lf 1130524462145044492) (lf 16980353243) (lf 16980353243)) (node (lf 3383707) (lf 8191201126827155750932) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3342661) (lf 738678305724858400) (lf 1105927)) (node (lf 3288670247) (lf 1144039658738401380) (lf 3288670247) (lf 3288670247)) (node (lf 5436416069) (lf 8486511179185817124916) (lf 5436416069) (lf 5436416069)) (node (lf 1062977070778040484) (lf 1022431477239513148) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 11745239183) (lf 3506547) (lf 846767993571999782) (lf 11745239183)) (node (lf 8707709976289488437388) (lf 1026932871938015260) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131406606508239) (lf 8265105217603160948794) (lf 131406606508239) (lf 131406606508239)) (node (lf 15906480301) (lf 720652912099065868) (lf 15906480301) (lf 15906480301))) (node (node (lf 1677910037) (lf 1135001673158066220) (lf 8191291226307494019142) (lf 1677910037)) (node (lf 846777897163571348) (lf 8412553061706957799468) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 103367511432038939215151174) (lf 9371927891819419615318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783959) (lf 828740402667782158) (lf 17114783959) (lf 17114783959))) (node (node (lf 14966513807) (lf 1008918473160097797) (lf 14966513807) (lf 14966513807)) (node (lf 139100906021037) (lf 8486421103894734667822) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825364418639) (lf 936830092997951508) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211543) (lf 693636811892932630) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760605869320014184452) (lf 3424599) (lf 846764695037116448) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 981879282806915100) (lf 15637881001) (lf 15637881001)) (node (lf 6107553867) (lf 7600977392753112088630) (lf 6107553867) (lf 6107553867)) (node (lf 1908841) (lf 1022438074846249028) (lf 1908841) (lf 1908841))) (node (node (lf 5436088337) (lf 3473791) (lf 936845484885524528) (lf 5436088337)) (node (lf 1071952929991475342) (lf 1135026961187029020) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5436465225) (lf 9371981919621785370682) (lf 5436465225) (lf 5436465225)) (node (lf 17114718415) (lf 8117396131735627300876) (lf 17114718415) (lf 17114718415))) (node (node (lf 828750302635278484) (lf 918833285130780677) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1107986675685277862) (lf 8265105209906579554348) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1549291054346862616) (lf 9371972930014716657754) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 2089211) (lf 693635712381304852) (lf 2089211) (lf 2089211))) (node (node (lf 15100813457) (lf 1135020364721520718) (lf 15100813457) (lf 15100813457)) (node (lf 12617973936) (lf 8486484154289517969454) (lf 12617973936) (lf 12617973936)) (node (lf 17114587355) (lf 1130506870898262042) (lf 17114587355) (lf 17114587355)) (node (lf 3277089) (lf 8117414151631694954518) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1138699) (lf 3342687) (lf 990879885126467616) (lf 1138699)) (node (lf 12550758563) (lf 1135002771930857500) (lf 12550758563) (lf 12550758563)) (node (lf 44535388872717) (lf 8412679167994082541622) (lf 44535388872717) (lf 44535388872717)) (node (lf 614443) (lf 6493893502061884063756) (lf 614443) (lf 614443))) (node (node (lf 1812127763) (lf 113254932381701) (lf 999900278654746680) (lf 1812127763)) (node (lf 12148170915) (lf 7895990184446622285868) (lf 12148170915) (lf 12148170915)) (node (lf 1008921229187940496) (lf 8412724216084984234060) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958515) (lf 8191246158425383026700) (lf 958515) (lf 958515))) (node (node (lf 18143888236557) (lf 918834384642424837) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 9371972904725949218860) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956382669815962) (lf 1022399588180606988) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140204511772894) (lf 8117306064141126238228) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 88255274378863047984037892) (lf 1144031962022789206) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15369543875) (lf 8264961099116549947444) (lf 15369543875) (lf 15369543875)) (node (lf 53332555735073) (lf 1022408385884373028) (lf 53332555735073) (lf 53332555735073)) (node (lf 3522861) (lf 7231844337501482516506) (lf 3522861) (lf 3522861)))))))
set_option maxRecDepth 524288 in
private def p31306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc41a052978d9a19223d2c8c10f4a017a92ec05f24ba07f2939c15700f915760eb92730ab94a56934874ea52721943dec8c50f794a4644a8874a4d3057493448b9919a22e4386528f90ce1ee646387b8a51b0e9459e528b963e0e945a252898882157a943c7dd03b14a1607d812aa5074a0c2d685af0b623472941d2831a5a16e46a352838b7616f468a52819a3e16fc69c527f9a7e16cc6924d138b6a16dc68947ad9ae2355c2dd8d44820f041c3d6527d8862135a93dc3d11761499662d9265194149e617b82f91805206e461881aa4ef1c9445dc8c311761c32407c8cd101d21a64608868a4eb1f643d7c8c50f5d49ce43488c10fb9495693992551a7949ce2dd85bf1a4549c639486cd09a613442d5840b0ef24834324526f912a20ba936c3cb194149ae46387aca4d303c403e5267879a49961e78ba2a4c703cc03e526181e60f9292fc5b11a7549763f287a29033459440c525b8abe1e9e02f87a710d5496602482dea4af28f451f807ca4ab16f468d5253871a20cc2b5525187e20fb429351a78ebe469a419c833107221e2927c75f0e7a1b643be51ef8ec247ba8f6c75d23d948ce919877c90bf230c42f514b8a1e452a926c6c909ba1a0444e84b0a497220442e51a58eb605942c591a4a49320e44195247903a22564588894a48b17543c051f58d0247d441751f38eb60f348f95243a30e2322920c5030b5a158a42ac8d910a947e631091f8a47f1044324523d8612149c1fe802ca3031644359809b230148ee20384a0a4171d8c905468f86061a3a91cc4650931484e228807ca2a711a4287859d0af945463b191510736454c184830b24251f2646287c8a46f1f7c91ac7a700bd45463b1869b04fe0a048a8489d913a233442b486d90da209e43e88268f3f1e7c3fa52338e260e52465c5a30772232a450c8a10d01232e3b1877088d71d8c38e8309061611ac2bf47998f32232a3cdc3030f350e663b1827b073148c606484d2a45f101c24c522d8a1a1532915c71d0a5121be46c886ea4531d8c1818394a44f1d8c1818396a44b1444289802ca4471d8c3c1439d8ec60e722a8c76302ea481a2a5c5510e22152a8eac17d23a911b6238846d00591936310864ca44311948e4477b8e7e1dea90fc253049a18fa90ec6270c5608d290dc48923d62124383889b8f3e226c34052198b9e186290bc7690d02232446c889aa42b214444087fc90ef1d8c1cc479d8f3a21da438c8cd10e1484e23a846b88e600b2233c46b08ce00b2908c4dd091113ee27d8870a41f1984325520da3fa2372905c30307394826314862b0059481e28a85db0afd213e458884ea40b1a9c26e8459013612228e4c6bf2391480e31286b50c7d4806064827b05b520ae31286b923911e6e3a3813906c112b6310882b105e1e643cd880111222284167864d095a1a028ffc80323fb230c44951fb84c60b8c165515ba2b61a028fcc4110c99478e3bc91e3059547de340887523eb22c4450468f8d261a3c1ca517da2fa1de28f9c2f9071147c613582f9072147be2cf876ca3db168c3b651eb8ac612248f4c86f11b221228f3c6f50de243c28f2c86f11b22322402c8b11009478e40288b111bd478611986dd046d477e02682330dba46c28eec73b06e21d428edc037020a048a412c36900be20943d3c8a70f4d47661f6842ea3af00ec12681e90421029e01b82a7014d47560a380fd022e074c8e9c7b9020f231c3ed4105820e041438f51d185fa0e528e7c2fb06c145363a2914ca0ef1c4c38e8548a0eb41d483b843b20f141d621e844520e9473601c815b00f946fe329844d237d472e0f4820ea3931d8c13a869ca06f1b6c232869c892b08fc1229036815700dc1588495015546fe02691bea38f0134128807c86cf040c091424b84960d9a8e2c10302b6048a8e1c761236602a48e0c2710d7e11a434e51bf846e00ac21851bd809e113403e51bb806e46da8dcc2ad236546de0818339024546d68d980a90d7e0ada8d9c037014d1f9646387e4a35f01348d751b1849a01340f48236a35f08dc00a807ca35b1d7c39a91a6a35713c403e51a98eaa20a4418879f0f3a232443b85650ace1bf43398768a34f1b843be51a5871e1c2c2b451a38eba1ad43b751a187020e0c03e519f86e20f828cec45300f9466e8cd876911921e7c41488b7071219f4386519b8ce219d43868389233322ec461882ca32f05d48bf51958b2e18528b6c50f0b2e1d842e2916ca3271fe442691630cfe122a8b4c59f22d1464642886810f3a228a8b4c7610eda1a248b4518f81363c128c2c59f2309463637184d6a3171ce42a4518982de05cc016518791b220a28c2c5dd23071d84287857689f71e6446d44f589ea01d427d518189b61164244514fa29e15fa8bfc76304ea0edc1cc51638d66458a8bed1670719457e30f87250d5a457a8bdc76307721dbc3458394a2f30db439d874ea2ef1d7435e83c50edd45d617e83428c7b189431e51738f8223043d9517185fa45be1bd833ea2db11bc2bb516b8c4a101c32151698a1e15f28b3c8db22cb2334415516381360a528b0c2f70711457e0fd8636a2bb1a0446d915b919a22723c0c75f0f01456617c838ea2af0c0c184823691af236446b51558f3a23828a9c57d0e3a0e6a8a8c57d229f146c28e802ca29b189c36e82310cb9452e2cf8576a29316cc22c84110961) (ReplayFast.packedGroup 6 0x48ba98fc6bb0ed94c762cd876d0d12452a98cc72f2632237a98dc2eb05d201f298cc89525e622da98bc58308b6229298ac59d23054c4e2c192fa8dc31b843c053118d6e101c31e530fa59e0f7a986c4db22914c1e1359306a6170ee48d153098d6a47b2983c3ab0ed2490c1c6530590b621d2981c6bb0edd1dee36f877aa60313fc07980f507c94bfe35d85a70ed94bf6281858925f7116c2b152e18816192296fc5990aed485e3aa826b0756485a967c25d0cdd4b2e341877ca577117c2b152b585de0bb403e52b18b8614542bb52a38d521da294bc26b07214a1639a86df0f0549c642c885f0a7d49a61318886899f1a44267525387da10c2926c7350e9d49068ad8890a47f1b7c3be523d8e4a4aea919c75724e1486e185923c895b1b5c25651fb8eb2486a8f8c75b24a547ae22c924ca3c71d5c8f151db8eb247aa8cdc7552335470e31292de88e3006423851a588b646928dbc15923b5453e3b0914ea36b00dc8e15161806e46d28acc72f247d45563af9232a2931b3c8a448d98c424552466c75725c1231e388874e918b1d8496548c3832a4b3a460c193256122fe3ad9160917b010c94248b78c424a5a458c25b24d122be18192a2914f1d5c95a48a58eb24902451c6cb23f522861e591f0911f056c8db438d8eb60e32318c61f0c61045e01881168c93188432441ff806607fa100c033040107f601981fc87ef00d41fb409d805e027204fc02f013d04b6021812c8257010c095412f808604ba094c0430251046e018811a816b010405a40b7808202da05cc0410171088e0228222844b01141124221808a088208ec03102390fe601a83f8844f0114113411980620462442c75b22b110560238414882f011c20b4413808e104a325c6210c951fde46687f6909723344254881919a2212423c8d9108d210646c888e8f2b229c3ca47f1914e1fc23f3c8a70fcd202645388088f6b229c3da4839914e21023c9c8c10f251fbe46087ee8f8323043e0481f9072207a40bc839102d1ffe41c87fe8faf20e43eb48639102218a428c88110a11f5644087d4910f22c4450487f916222ba408c8c3102121f64618886906f20dc43f483f906e20fa422c837108920d643e8834901721f440547f390fa1fca3f4c87d0fd11e4646387909077231c41d478f918a1e3a3f5c8c50fd51c3645f870c913f22f43864847916e1c32340c8a50d011eae45186808f53227c3404463908e118a02fc7ab00bd1e8e3d4805e8f431e8c02f47978f42017a007c797001d1e563ca800e8f271e4c00747918f22003a8bec3cf0daa1d5c0b2826b22f9483e3628621241d0e263ad838887231d6c1c8438b8eb60e2a1c7c75b071d1da63aa87688ef31d5c3bc45678eb2159a2b5c7590ad5158e3ac85628acb1d642b245698eb215a2319c61f0c6518d630f86348c6f187c31b477b8ebe1dea8efc24d23bd478602691e0814f03b4053521f8c4a487a8ecc04f23b148063719200a40f1d8490351d18ec647428e5c24d2395471601c91c4a37f094c8df436780720d9a055c0ef015546ee0ad91baa5f3022c8dc4233809a08ca11ac04d046908de02682368477013411d4431809e10c221ac04f086910be027842e885b013c2164433809e10ca3bfc75f0efd1df63af877c8f071d7c3c14239809a08e2107c03b041d455e02691568af71d842bd45798ec215e22bfc7610afd15de3b085768afb1d842be514b8ec2452a3b8c75d0ee102b601b80ac815300dc05441f18c5607c21f9c62907e5048e01c812281970124065465d8c4e197209dc04b027502be01b80ae8c7f189431f46418c4a190232dc6270cb5196631386588caf189c32b420d8076083210ac03b0429084601d8210842700ec1094409807a10221cac76307290e5e3b1839687371d8c1cd46438c4a190a3b7c75d0edd1db63ae876ca5c71d5497151538ec2454a90ec04d2439227644e8680a5eb1a1c34192f4a5ef1d7c97ac7350ef91e3e3c7800ea5e7197c3a943f1886218a41f8871ea5e31a5c140827f0e3e145e28b851900594bbe97690630c064192976c6090c0e4472975c6970d2a025c90452e98052008423b51558d9a192a42ec7570da612cc3bc915510b94b9e387874a85b3012402682d8a5cb1ab40fd8290a5c71d643ab8d64a5c31b443948778a5bf18ac34b821105714b7630f86211ae54b6e22c84db09654b66394872b1a994b5e96b85b70b6a346a96bcd2b0b7e351296ac7390e9d49f636a86cd17dd11c6012847124f94b4e286852aa5a33bd47d3819120dd4b3e0be81911d5d4b3628f871ea597143c38f52c99d763db40cf906ea58f012c026836286eb1cec098c37502620d82962c37b06894afe31086d10e624afa961c73b25454b060f083e4a57f087c325482582922092414c039007a14ba3cfc79f10514af68ff82caa577187c441880d0c660c8c95cc65f06ca1d32849d0931f8a0d34842481390261fee45887faa56f06146eb516184d6458214cc2990d394ad628185bb0ac9216e458885aa5674ac475c81851ff54ac60be81911d4d4a7601c803b25394abe186871ea55b1d6c13583cb07114aae1918889911222c440952a9910e230c3fc52a7900a20ba8ccd1990e194a6601c803b05f64a62952c27b05bd4a8e1b8835ea5430dc41f2529f8e721d2a449c8931186216294ec37b06814a6e4588888a533)) (q (ReplayFast.packedGroup 6 0x20fc00751598c42456253fca7f14db29b454094838baa4d5aa40c6f10961488e36f85e7244529fe53c878b14fe29b48aa8a80a8ff2104464446b8afe11d42354a6d8f1229e4536878514fd51f628a8548a50f1e9494353ed8e764fb2a3dc08b10ed51e61dc9228a06f189c81b547787ea18c29f6c76327d9481e2349206a8eb170c96f47438e86195aa39c89b0fe94a16443889e8ba31744942547183be13baa37c851111551b62e38782a8d7096410a4a6d8b4a1d742d191ed0ee21a1434f86bd0d6a0e7c5298a7b28ce29ac0fd8a6d25eb149c29787110a2629de99c874e94db29ec53b83f528ca18dc294888d022a205c19482f305ea1c7c39d8a6c94ef29dc53c92f514f61c843928a7f14d651a62d1946787861dc2a32c7110a221d2ca31c45108114bd697a8a7f0d6a29dc8f68a78a8c319943a853d590b612c297ac72314d64ea43c28a8094ef29dc91fc78b14fd29de3c48a8125ea29dc9ea8a6a94ef1e24540873523de29dca30923f14e5518697f8a7108b61e2454087350e4a29ec9b18a7d0dfa136c2d786cf262621d442d9461096229d4205850d0bca1522a30c78915021cd43928a7b25fe4d8c538930d14f9517e1338388a8bb099c529545b8cbe4c42a2cc1e904654dd638e883d26ea0e6aa2bc46908e61022a2ac7130679514e38893a48417082c35c82b6a8a31adc24c84a10c7a03bc336866b00f909de15f82bb040609dc016544f8cc218c28e7c36f239d51360ba9152a743101c29648998d724e8240fd2bf043e226440f8356a89713d427f80e909ad51261648220821b04ec085c10d02161c7a9e5c22f27771b7416b44a3a77619ba24dc4a30d12126a41ec30904fe0e6a3f4c7e910790b4e16993ca8447191c11154478d7218faa22c7bd0251132e32784cb085d510e06b802f008603ec3d087b90f8d5106345869b093d50fe0ae80e500bd50f622984fe8f8f064408c44d5908a1f1a267c4cf09a950ee07a84fea87303bc27e54378252002c1105435889a10ca98ac469262950ce3888528a8631a0c348849ea7971afc9e54bc5978a16b42d98bc6978b2f4c2d78bc4a85f01ec03984fca85b0bec1af542b8e8a1b741188658a853052c07d85390259509e25e80caa84b225444f410f821e1c7aa11c33b07b9508608b80070139507e039866ea83b03f40c2811890f71ed443d541b8972151c2165419811602a2a0bc081016e027c93587b0a82b03fc0b5812b0f821f2aa09c46f0bba15faa08c2550421503e12b820e86bf1cec1af52138b12163455e405f807a484a006d23500be1f0c422812d001a104a6e3c0450086371aa06c0d301a24142a05c087016d3c7606f80d51e395026018803500663df273ace671c36191c73a45178a2e1532929c44924a507f60f381fca80f0a94107525f9a96497c6a054058e762312a01c27b241550061eb874ea7ff03ac05753fd8e6e1d3a9fdc0e3015d4fe636a8778864b204419253ef877a0bf43b7868b0735452626d918122922154424474186064fbc3a053f7872e21dc38986930ef94fd613d839ca7e7116c24553f18d7a0efe1df876e8e831d043be53ef8d260e729f6c3030e3d4fae0f983f50c85478e36a91e2a7d30ee418183950d161dba9f3c1fb0e4a18ca9f2c67f07214f8e3828778a7c30e9445f53df86da4ed29eec73b27914f6e1b683e0a7b30edc9bf53d78cbe18ca8aac3b922aa1dba9eac3c30edd4f4e3a093c8a7a30dc496a53cf8cea1da29e6c27105b54f2e138869ca7930dc43a753c78a1a1c7a9c9c3ab02ca4e4a9e2c3d111994f0e33d8562a73f1c8c358939ea783197c95f53bf811200b29dec3b50f021a4c8e853bb8e6e19729dcc73727494ede98d82daa76b0ed41f053b3876a4ec61bd83e0a75f0b9c1f153ad8e724e929aac72326a94eae1f083e3070609f495a53a98e6a4e929d3c6b107660a42993c6af264d4e961bd874ea7471a4c9b953a1841618fa923c731043e4afc9238352a73f0ebc3b4539d8c421cc445d52698dae49a29cdc65f0cb14e6613d9372a72f211c4645237a46e073a9cac2f907154e4e8d4838aa723094411c51558d061a2c8aa538f8a1a14a28f2d1e50acd4e361fe8526a71701c427f538985fa0cfa157c2af0d394e1e10593858d72190a9c1c26707194e06371869ca6ff09d41ca537d85fa1c7a9bdc6250e3d4de613a9372a6ef09fc9bac28124494b7e23492dea6c31cdc9b05373876a47429b8c66526214dbe8a5868923dd4db639e86d90f054dae011830ca6c319949b053698f3a15929b0c6570cb61a0c36e921fa43e4d8411953678a1e149a9b2c73726c719943a5536183d218fa98fc3ed085916962d2931e84fb199c3a540bd84fa02f416d535f8b461dc29aec25304654d6e97f84090a56056c9acc105065e048a9abc7350efd4d561d88768a6a7197c9a8c7350e954d3e35a876ca69b11343a5534b8cd61d2a201c6b7080618f29a4c59f0ee14d1e3ce870ca68b1ad431e521788b2485a9a1d33f0e9513be2778618a683078c8d0533f84be19ba99ec5a30a514cee16d82dd04f208da405c53f10be21ca3d1c80b0f454ce60ad8122a66f09ec1ca5335a64e159a999c6df25ed4cc6337874aa65f07ec91e532d8cbe1d2a995c10502454ca6105833ca64f47943b453258a1e1674991c4070a4d48be27484650d6e168491753218d6e) (ReplayFast.packedGroup 6 0x470a8eac03123a9566e17c959a825b055c096415580960552433c0d510cd54a606a9528882b110c20a4297828a0a5aa85c23d2a15041e0a08106a96b00dca5a47c7828e1f1aa0bc0cf282d50fe12f943e8447090c11154718ba651c2909c585242509f639b827cab270edc9d7552b84b2564aa82c4512a551fce23787f283fb08f40fe545982fe5412265c44d099550b61b7942ca2b31b3c8ac541b8896506aa03c255280d503606a940c9e3b038478e48d98e52236245ec13f117922de39488b6915f1cec45748a18eb62282447c039111d29be53f8a6e8ef702243bd424d849a5162739c0e31ce54c7e224931ea3bf07a48ef51d9889247628e5c03b2395567637180c905bd566e13383cd071156161809584ab3305942b354a38b7a159a8f8c50323e11fa6419838e8ab7159c2acc4fb0ef1155612a820c87f305141f585390ab501762aa805d0ab10d7607780ae83ff110c31780a9236611e414283f90fd207fa096c35d0e7204ea002c5350bde0014006d4a30aad001629a84a7082500060238539001a001400087c30259565e02181450f4907fe121862f03ce07faacac6e309a1564e31d8210ab2303b4ab3558f81de124ca0c558d8d061a4c15b401f803e1022404c8090fbd467612e919cab170254049869cab1303d412e82f0ab0f03cc27f558585fe00b2931c02b041d13de26080e909ed2066357845b0b1212120aac15524c50d5e17c835710320e229bec76326f9560e33f867910b6225425886f10c91560622c8484a72f4d5417a9396aaff1ce44638548aafb18a431387190e1e1524abdc44b085d45cea0580ff22e50b763d787bd016e001c09442d585ba1a4c16a55798c421b1444d55778cca50aaabac2fd076a45baab1d563093155ce18193d8aae308140f8556f87522abaab6d20907da1c7c184802caacb0c0cab2556b86064cdaa27c6a1289d55a61d1838aaacf022c8d9556586e20d8296bd2d71ae1558e35f91b309355586388874aaabf15f40d88576a11307ec844555d8bbe1dfaaadc0812ab545ae35b916aaab7033c04f429f853e1a72a91c1e70441219e0439522907717ac2af455b87ee20ec433855aa9f703bca7d42bf8106552a15ac2b50d160afa087c111021d55663a4871eaaaf04b4aaac4d5082d45ce8b98128aaa711342185551841a527c10854e5a9ca073aaa7c11723a6073aaa6c0eb2365552e06d847f013d5526041809eaa8f097c03e55458a1e15f2413c8270f89550e0409541819e02daa9fc08901c602a2a9ec50f0af154ee009801b00f900660f6830c8023004400c807ca84349aca10553987de1022a9bc8b911221932a9ac7390e6e10c2a99c6db0cb154c619b9338aa5f0444287817aaa5b0cdc8e2486d8abe21b41b5552b8c761022a94c4ab016d549e16480b4a9330934a4c55258fba073aa91c4a9016d54260189508882b0fac32384148ef7038c8d945e18bc21dea3f9c5dd0aed0a5e29c812a851f0a3c33a8296844b1fcc1124005907248d40028412a9870374a615521a68e15a208cc1d123a604628cec0f52339547e04380b49183230474381811d21547615b82bd01da02a2a8dc6332a33220444854f781224822a5ad4f72969545e1b794baaa2b03446d755138e320fd42955511827e03ec094550f8e1e1c6c0d98362aa1b21fc43a550b863a07f2a84d2350f760462a83c03b006e0af2a82c0d72a07020c04e550181c2034c6d754ff8b4e1022a7ec1b705bd53ee24980a8a4bb00d40198e049bbb079c92e4db99b72064c0c08db29b7336e40be8ddca9f3035c06f8d98a8431ee4a1054f78032018405454f5867252ea6d4c045008236a2739c089019537ee2f98df91bf617bc6fb45f39ce639ac2f98e6e9ce718142fb8e72a9e737cc0be8de0a9e3221c417838ea9df213c24454ed87160694a75c7d5106153a609592930aad539e1b38063296d041e0bf8106a9c7054ca71410781ae020c04e810703a15396a2287d8a9c7040409154bb8c4a18aca5d54e1a30e2032a6fc021015153763178df2a9b7050409554cd8e1e1c6431386290a9e153425c842ea997532ca6654d9871e19fc2b454d78c4a18ac12c8210a9ab533c6f954d38b5a53462818564a99f182472d54cd9bee180c6fc54cb8c0e182473554c9889e1022a63c34d1b8552de01c94b6a98b1c3c38d83608923113c077849109fd0196312862700ce019433754c38f4a5272a60c8ad0ded484622c9210a97f1c3c229874aa69b1c3c9a654bd8fd61e5aa5dc257042152e6392862f06454a063b99283250139a67348e730a723752a5bc103296b022c90454b38c4a189ca58c07900ee19baa57c87924920e2aa56c45f0acd52ae07a84fca95316ec2d88cbea94f32f42da8cc88f4f1e9c2ab54a58d061a2c16d54a3907221aaa50c1ef0619527e35c863ca93b1f740eb549b84a208da329c6530caa1d2aa4cc1e904193b3e07691b29d3b3b3c1a88e9ca3af08448eb82590cb1525e184827f072952560ac8122a6bb19749ae8656a927190c12c863ca923402c76381851ef1421635f82bc9f8b425c84283511f89523e07980f507c5426e776909b051243728a7c04b0092072a235c17508d605d48a7839c88d71c74235514f8d3609fc140914ea91b140c2b5548b88d215da9ebc1f327ad522629584970a51521e1de876ea64f4bf42c49326a90b))) (q (q (ReplayFast.packedGroup 6 0x1a24a3687110aed5aae3c086830edd5176135945cad5321cc43c88bb249219f41c754ef89b253bab53c6b52c455a963cf9162ad4703248c6562588b25892b50c4db2b0158ae1e58b96913b116444e473f8e7e58aa956c2f925595a7e1358388ad3b0fb420453e5a2ca21c49f24899913235a2a09c50f28252d3e3528b4ea3831d8431386dd238151de32f9476a9d30514a7444e389c612c2b49c5270a521004b49556982ca55a29f2d3e50ad55a6e10b82d4a7d74fac8b156998eb6099c3538886ad2f236c8b29660ad2b13842728ce689f75a0c2de84faad27048403e569181920b9c37193ccad1f47642a7568d83c256da33bd24911c620c43ce85030b761de433b856aad17476429556898b9254f2b43c16525a3162c96856858b761de2b41c6d30b7a1de2b40c6d30b7e1de2b3fc6d50da62f3ab3ec2e72a6d50963109425257d59ee44a92beacf3054c09d5677875a59d613182e32bb9521ea4388deace709ac1d3809b05c60e243cf95baace309ac92147438dba1d0ab37c2f9072159b619c83e6a4870e249218768acd7204419154318d0650c4250844f09f959a603882f0accf0f549005665809601240e05663807a00dc2504325864a233a105c2e7041559861d3959aab870b9cae1565f843e20b440d8352a78701cc05f933a83ab233c46488bb10de4f0a0e9c1d300ae0752adcc6cf2b714f3e8b28799279e0e22b2ec8a124de4afab2dc2d504a64ceab2cc26b2c89082e138820aacaf579c46755d78eb6099ca43c4592bad47461de91d10d16521ab2ac6ad0f55562eac5817aabbf0e9c13386a72bbd594e35082e327ce594695492e4ac9f0bdc194564d889613fab25c1fb27ce22264448328a9c30bdc13381fb071e53841944f7983f60eb47bc54eba9d606a2b24d1871105591e8ac8d6cac8b1b5c22c889aac1f117cb075643a3320e3ab20c0c9039158fe135838ea77709c417393baac7b1a8444355bdab7a588c03e55ab8c4256aab1dc24f05e158e668184dd1a5558deb1b8c16860f1d1c28a81390bb61532182c305060d0f1e35e83c70edd58de26e8c24811f02b4ad8808f0af915ee23785dd0af50cc6198871eac6b235c3fa40c381860b52b19c17527e958c626c923089f713ec95d4097818a025ab17cc35188616f461255f38c42117caf9562d8e7e17643bf562b8bca1dfab14c8bf17cd574e2ef81752ba5589e232849cabd3562caf44f4b833a3a82214c42926b93c1e78394171e9558968c89580ac4700f401d8642ac431cfc2a4561f8c421b3c22f8886ac3b205c46a561b8e1e0c0c9058171258e05b490456198d2a1c7aaefd5df071d41562e99054ac2f561438f5615830a3b02b09c17510ed415627490548caf1cdc32b56118e261d4290bc6af0dae485ab07c6d7110d5836026804f0cb91fc611087f10f85582e22d8488ac13087c4515607816e20de93a81d08fc320dc3f0560583520ca440887d0abcf1884af345c588de17142bd52af805200ac957560389ba5602b00c46f246157fe8fe92beabfb11d42399585005a080c19e55eb88d257aaafdc0bf01ed57e610b864aabef026c77555f58c421b3c44345c38b8651f2af9c6cf11350c1e183802cabe305841c7481590a22052af7c6e308de1a72af6c08b02f55366437918729b157ae27485c50dc61332af4c10f02f520d686d8ff71dd51f1641a87c4ab8b21bc2b455c384e25714ae191df056d579e39788baa3ff0b2c8ff864aa5c3225497055ad85fe56b239ec6d90e7a1962ad6c2732b595796344869b0579578e01d803705695786232849eabbf1c2444355dd81361acc14955db88b2122aaeccf9d1dd6064483355d78d66221a23bc19d033e419a1f7c3ef08ed0eee13a82fd07760e6aaeac45f0ad5574e1ce86930d361e0c388857ea5a3116c2b452c9908e220a82ac46524613fde07680ae9f1b1a0c34884989eab3e347aa81951fed405633287370cb13fde7aa81891fed3d9e96892c9032a06647494f559eaa060c7b34f8da0aa3e340be90148853013c214802caba31a442bf55cf81de559aae6c6611af1572e42088a8a77708c49dd55c98dba08bc0f8946b0cb1571e04a808b093d571615d953f05a9570e15d953f279957060258049039156fe6b18d4f0b7234d2aded5b500f61144106863eab771a9c14955b98e66188420894a90e1a0d444318540ab6f174c06481c6ab6b190ca49820ca4631b8c918468188b61a04443924910ea4692ad9c79d0acd56c604580ac903b087c1a982cb100a20722bcc0c1099d14762bc857b0a3a11d4016451b8a3611cc2bb55af8d7e1282ad6c20303e146ae27991aaa57b087c95e959eab5709ac36894f18eb653c2ad4c26325c9569e355861f03f6098c1d6889b0fea458a8a6d14d2856113421654758a2a51d2a08c6bf210a504415d533588b6162499a55a58eae1b5413583cf110e20bc43a83910e1615a2a39c2e304c651cc149547b804609cca8e4ec781360eb4763408d815a0234a3d551b8d421984a8d959eab474b94ad0c7ff11a9567e33092beaa6f07841f1545f85ee0e84a2f54a98c4254da436c15110d948ce3109232a4371c7490d51fb88b647ea000c43d000104660a38118a5e31d8c97843f1809e0fc28f5c6a523d5476e22d91da87f310f41fc54a7a952529aa21c1412885207e398881ea72716349c951c38d0a) (ReplayFast.packedGroup 6 0x390464a86251ad6197c1b2871b0d0a0dec1ea82e718861dbc1ca8b7905ea1c946b8928b25555d2631286272db9390631386251c815d1e31397230c56097c11b862506f6535cba38e41adba3902ba3d7230e3618943138d6f1ad62fa464a8c43043e384c6ff83cb03f6335c9ec8b789c830deca6b86970e36189434294cb07ae0f6c3b78395056e3904b998e090c06382a720ce410c0638faba2d74519c20ecc55a574587520e9c5795649a7ce5924a2f5743802246ca95bd2b71b6706440bf8db2ae4f18943159726ae8338246c2847f1c095cce945973318994a2e945973f875e0ea4608573d9b1a38dc23f8e3eae7751fc8ac5739989a2a4c2c68c3a862b37946f583151bd94ade95b8db6a9bb53746f257378e5e5b1aae6d5cd1aed5cd6b998b850742380ab99cd7703f62e12b98c72f0c955cbe06384d2ae5b1b143648d34ae57160466145339c7e39043aa85eb0c3637b42c080df029e1da43d388cf0a66579ab94c6250c4e507e03a941eadd7189c31496ea8547189431582a32e4f0954107572585ee1c9413381fb25ca204c19154f7821253dab91c3712e431c3c3a7571f8e1e1d32b8ec6250c4e507ab29c2632ca54506b8e86090c0e4502b8ed07f0c0641ea99ec50d26795c6e06b81470322073ab8cc28102e2482a400c7f710011e6e1b8879aae2f24541d689708197032c0e04325864a1da2afdd30d11264562aa7c1dd2bf5522e28a948a90c748c4b0c96a28a3b146c8c4851c90474c5c3c48cce86d71ac4aa742018a06224444b887110c65b0c2fd853e823705241b588230f721f9408d800b040151ee35c820528f55c56025804f0aa55c4e2cb953caba70b9c15c521fa02a1ae4332921eaba305d4ae987130e3a5742b03c1910102581ab31c69b0d16598ab88c0ed01ea5102669c2fd19a55c3e17b9568a7070e9c9c1529188be229494891f8a54f1b44953461789d2168430b570d8d620ecc3b445cd8b9a1dfab85c45f2d864c1425b53e583f63f12771c1911dc519de2dd85030cee4f941c888db2e1319e43bc5707919221bc96855d58a065752b82d26f2b3d53aea75838eacab1b244289654ac33112c21851f98e5e47e2b0bc7610d2a11d4b0b457f8ec258642bf57038e521de2b2fc7312cbd5c06a2f96ffa2ce5a02b1ec61f2c79466e383856a891b1c1c37d87010e12466a243c48d0ce6121ab05c6af0b12582a165c6cb257e087c37982caadfb0ea435882671062234c2c681650ed21bfc1c756558c3e1d6c1339654a54f0f2c956821f254e0b2ab7dc259041d09fe184827f073908c6118959ca3f31b3c8fc56f988e60fcaa51c45f29455bde2ca86af26a95bd6045802cade71b3c20886210f52456c8fe8857290352048ac56f1838a02440e4527fa50649fab77c5ad0b6631c2ae8d5d10f05227630f86ab113a4b6ab76c3ab0ed15bae226842eadcb187cb7256598eb65962b74c69b09315b9e2c096c2adcb1ab493456e189b2186ab6ac57f0c1a15f2aa7c26322b5131634d84c505bd551e135960ea7c71d5c3698459110e20bc46f93e30711491642787d2a3331d5c17c919923e5485e3309158a3b7165490b4cdf81fa051caa74cdd85e20f92669c3b5072d15662dd8559114d332e2ea877e99870fd42934cb788a6551a656c58b23b52d0623796a295635b846698cdd23da5b946658cdd0d7632b45a0858b15612d0666f96e51996337435d8cad08b61af45a096d51986140cb708cd30ac621d442792450ba632dc9028ab0a48b5b846698cdd0b46078430a4cdf8d065b9466596e119a65b5466185bb248a337ab72d6e119a6337498ec5c926395b8666e96e52dc247bc66551db8d66026c8ed56e58d061e2497b8cdeadc33374b7092ff19595b8666e96d519864c5c43a884f0f12337c9999177196e2d048c08ab0a30b11bc8c24cdd99ba5b843c58cd2adc71634b6156e18f0a520c66f56db8b42185296fc50f0b924b7ab6ad6db2dc25b5466956e18e7e1e2466f55ef84f257bab6fc1f324055b562e796d4adbb114c99f56db8e7e337c3c28cdcadb3008c013817aadaf032426856d58a1a168c39c934f25aa184c3a5854908964cfa6eec23d1bb950de3e087ef286d5b4e04080b4ada31c7c087857102f55b3e1539590ad1305d4b4456cd82b20d9a7aac0ad015e56c47fb93ff004201c40918f54812f09ec04b519381361acc8c95241a4824afab65c0212d9301c409156c78eb24c5c2819346ad8b0eb49554005887a0012b35d39f075e07ecb3588cea70309ec9c056c38a0616e495d56c182c24fd2b5fc5972d115af622d81650b225af4424885310de1f5c2b385f9034d5af622d81650b225af42b388790fae49240d388850c1219d4b5856bd82ca16442fc85f5034e5ac43e78675230e2212b5dc82f1062213c3ce87d50bed1fce28787f28bef16440b2845b2d62159c2fb81a6ad730594a56c5870b5e52b29f9c58b27e5542607d9508ad6f116c44356b5a406526432c55f38eb257ca23bc19108ed57be3b095ee84170f0410556818e565a02b0dc6972c3558062ee9600a7cf1ab49f3543f809250fab59d1bd00fa0124267535b8e264d6a9d5c3b727554e5e3919396aadb013cab656b188b6160c24452ab8d5a4f9c0fd92aaad5f2f645f78411179d5aae2ef96aaad5b0e8c1d38b1eacbf0be4b2f92aca8db166c3b685c70d06)) (q (ReplayFast.packedGroup 6 0x1efc12497491cc5503e0e880ef006e3974223941b087a398c0ab8e5904be46f291bc0452ea6175c70a47b5aea21ed43f6c0fd04461ee40c38117061e0c74a5d8e048f7f378407e82230f7237cca798147022e0c3ca5d8e05063a38dc3df87e587aa388a3dfc0311be6051c06e94f3246d07460e887b18f62388a3dac3d71c6d1e96312862b050a0a24a078e0483a30744ba742438c1a5d720e8c7bf1b5a51246ca808104461f941218e150f6a01143f68e5b24d600c40a3973503223814aad823d0f4a1f743d980b709b60742a24c3d50c561894a038e050486385411187e50f7238dc18e950b050a3b3c0458de101fa061c08b81472e9d1efe11187e5048638543da87b900920cd470283db1be6051c3df80370112482407c80a71c6e0c740c981168f7f090c70a82230fca1ed419a8e051b2a1efca14c3d51c6d0cd6024825b044649ac312862b007652ec1079407066a0c3c1428d951c6e0674a109503027e3784a7b8dcc8f7f0a34a8547b59cb6189431580e101aa036c7118dad1b2a029ca03973f1c6e3814142950a84871fb472d8251243a090c07080d51c460b446d642438486175c1ad8dcd027e5d4c01892350f865d5c37a8e228487094490e82c10c4a18ac12187c30f6a1efc71182d11b5a5b4c05c8d95094a12a4a038e591c0a5bac1248e628f7f175c12295171c09088e3df822304875d542eb42238062385402282231b9a04fc12194490f4250a4a6a8e5aa853088c6e680fb28521efc2258e5d052e3962a6ac0e101be5d3c71154299c2a088c6e687bf0e1e1c6c38a86271cba53341f88e5928520d4472554498fda506e21b870f0e361c543138e5d087a5334b9947ed8fda396a111c2231c951fb62228e5c8447512411194df1b5a089c10d8777037e3982113c70f0d1a1df2111c2271c46088c3d8c6f51cb5088e70a82271c461a34a24870f0c4a189c3be821b0eee398411196dd1cc5088e3f687b10c52506c0df8e591b5a088c06980092c55089e387868d044e1df410d42279c2a1fb43ed86970e36189c31487771cc20f6c1ea8df31c6e0e540a3819304865354ba4941b044e398aa6ace5b01be5352113ce590c8e089c1e68ab0a8933854387868d2eb6392ca249722aebb3984725870f0d1a59aaa24d4492ea3052c72e54498486392c1a387ed2a2e38140f39449037e36b2121c6250c56016411e823f048638147118e630546501cba497511b295d6e387871b06c55d6629b8e5caeaf096c313862b046e5d561ad83472a223732ba9c045008638541ad8dccaea338dc0ce87db29aa5d3e1ed8df2a9ab0734a6a81d8ae9b06cc72594df1b595d2e1b29720ae8f1fac4108368ae7f022476740a78112029ab9ac2a32e4e38dc14281970139550604086270c5254a4aa08e5b094a12bcabd8e58ae670fc472c488f84820d3411047ef8d1a1a5c3f782df1c6a0b6a3f7cdad1c96537c04080cf2c561ecc3f7800b0c4e18ac11d8e152e66373407f80fb06a237846de8221048208f4718888f1c095cce07c809900965ccc6f092eb01fa00e46de57339c961c3c34681bb2e473984b35c7830eee086aa6fc6270c560b0416494deac57189c31580b52a4e0b04a6fc23b1c29537606880dd1b55535e1b885d6a51701bc94554c78092013416f54b38202054c96a813aa4b31e2c64a4e358c4e18ac12782369c03380402692589bd738d46f552598d1a1a5c92c8e018e3638029a6c0390c5618a4048810300594a2e312862700da19ba921c267248549768c3923c9c83094c11b41cf8fb2073a71dce3b07620e8c6704e3b95e60e9455a4e35a98e379a030d4b700c2559a10dc70f04361d3a70fc6270c4a4b3a70bd74514d1086e10d92e69c27181c72e4e0f8cc235aa703cdf51bce191c6fe44478886111c72e45d78c4e18aca4d44318c4e18a421885d7085d380629993f49bff266c524821f12b53776a6e8dfc8a6705b40b892088437086c313825f0a66189499f84531c820f5c30d837b00de0194b9494b300be1c646ee91c30a564ce42d094de9bbb14cc032972904be52cc02f837b0e321a5c38d8ddd07920e74a96852a9bbb390434291ec8a67086c1bd94d70c4a189c99f845300ca5ca412f94b300be1a5c342876f056e14cc6ee8e1f0dea38fa6eec6252e66382437a8e008a670dec38c86970e360e6c1b3852a84370194b94825f2966017c1bd94d724ba1894313933f269a114c21b8e410bd65c8c31582370cbe0d9434b871b0d0a0f6c1ea83950ede086c70d8e191c2e37fc7098de71c1e011c0a780df2e660b9c2998e031bba2fcc1e58ce09c0758ac6084ddd874a0ec466d81f9250d14ce6508c05074a317210dc6850ede1c6c34b83952e46189431380450436326c64f8ca1180a3174350872105ee0e947018e3b047a14ca10dc6850ede18943138e071aea35dc623821b0d461c8c6ee4e078d0a1dbc70387250e423132703c6a10c361604342876f1c0e086c6ee4e078e361a5c1ca86271af2312c55882f52cd60e945c18e3505ce0f2c5f84ddd808a186c2c086850ede1c6c34b83950bd61b1410f87312e6a4a2c3248e651cce381c6fa8e3b1122053c06f973f0f324a1c9aa8ddcae6b18945f98c4d19c20b9cb9a528b843e1c6c34b83952e8e4a2c1738bb3074a2e5aba3c0451c6a0d3c2994e418d1a5d1c34b86272e4618ac12f823705ae) (ReplayFast.packedGroup 6 0xf3410d45b7894a16dc94047ed827e5422113c35b0bad019611380648fcb1f9468f858d1a551f962c985871a45089e973870f0c4a189c22882268f971f2c675858d19c51f2e2c585951a451f061e7821a88ab344c94044319cd210c429a85371b9d10c6733853d1ba50cd6025810903a1090e38783db0e9d05563c1821a80cb06cc0328155048637ca14bc24110d9089e99f874e82ab0cd4032975d0c16396c72e844501be055441d806482ab01942f588692939020602493be80cb0554313862900ca15843e081b30ade37840408df3044e17740db81b5086a36b46e68e59010e03fc0b582970f95089e0aa85db00c902060aa80650bb602046de82271b9a538c080815322f204ea113ce5d029e055403281b30ade37843e085610bb6089c2188e590a722b4ca0a860500fe020c72d94fb1b29089ea5f84371cba055403281b30ade378431386291cb6181411385dd086a11523e0c0650d2a1c643e08e5f0afa1f94aaf8df28fcb02046de819b033238dc6ca80610782539a3e0c06502aa02046de870f0ade37843e087e51be6060471b95310e9d1f9638793a529291f060aa80650ade37843e0870f0c4a189c01094fb1b2a05fc0c58df31c6e0f5ca5f874d0bba50bc33747c180ca055431386291cb61f946f981b30ade37840da85dd036e176c6e684351b5a03fc72c88670f660a5e3e082971cb91f9603280811b7a1a5438c86850fca397c2be84990332040ca5a8d948fcb396c03281550ade37840c08e37299e39740408dbd0e1e11143a792e7066e089ca718dcc844f053c07f82270aae4a4ca6d42278c4e18a429885392aa63962032c22700c91efe08092088957484c3df84aa8bff17fc0cc8abc8f7f161c2c58d028957484c57385831581019603292e7010236f438787190c4a189c72e93a50e9e538c99f8dcd08a6113472d8e590a9e180c29c8ad280cb1c3c3a580651cb90b660a1834d2e8e223a032c06505b205540408dbd0e1e1894313874f267e114c2268e5b0c0612ac6d6934d1bc205943df93a529c51efe72c870f0e321a5c38d8dcd0a9e14e41ce8cbe89571c3c34686950e3202c426885e9274a538c2a742d985b21c3c346877d0956086c3d8c7851aad12ae387868d0efa1e2410d42d98d0a12ac3b7917707860b62255c4ab1cbe1ec47098df322ee1efc6ca81550e1e06c46f0818b280238da3d8d1770956397c5b487b11b2a026c2d38cf88f7f169c9ff47b1a2ee12ac72f85a706ba3fdc3d847b595be163c55d47a58b22164c67d44ab8b0206ca16cca5f0c4a2b6c3158a8b042607ec70242239a722b442c98d3c82ab05540d9c7190a4d05560aa8e610be239720aace610366397416c80811b7a1c3c38c871b02aa15842bf958f1b2a111c1118dac888f01249a642d98a6214d41248e58844739843138629044655f468a8435095e3962111ce61094a550443d85c082ab39740d98e61010236f401c870f0e32189431582230a621534b8a957d0a92054c08084bd083e48246d6804105b245dc2d3835d1b2a00bc06784ab02aa083c0088df31c0a03d4b8e814f1c46398c12284470f4d12ae03984fe85b31c643878e610366088c2a4957d097a36b4b8a80811b7a00e42a68101241201fc25285311cba16a42498d95019e0b643d980b685b321a402e42239cba16040408dbd0e1e092472c853515a6088c6a285a909260b645af84ab29ea1d3a255c6251a821aa439086970d0a0af41cf876911a24a6c318865f25cd0b663128d410d521c840408dbd0e1e0eccb868e3711a24a6c31b863103f6197c61783370ea1088e56991770b4e0d741118d948493189c314961884472d7c04d8cf0836706cc72d8e610bde39720d9c0811b7a0b646f981591cb61c3c38c81b31bc2040c1b38e5d088a088c0d68dcd0a9a53a44f781d1269a473c3f78d94836702046de8e5b1cc200e40b08e5d0956092443287af0f7a1e946e6804b020206cc904808900fe54a46d647a581fe5d6409541b38072012c08081b325d512ae0408dbd0d2e1a140a281511b9a38c4a7194f5066e381471b84ab1b2a0af40c5828d14c112ae0408dbd020200e4025920929c6396c730868d0d2a189c0448dad09a60f6c1b6837709564cecba68bc885b30b6419ac14f1cb90b6672d80df03ae1f744348e5d0493396c73080811b7a11142ab9759044604046e642239cc202046de80390d1a1a5431386290a625d6429a8dcd1cb2012c21a972f241107463158629006e5bd204ec24f05a24872040c0812e9638c2040c22324d6074419a8e23049237cc3da80dd0102027419a8e630de6388a04ec68d0d2e189c229928b06e24684a6b82d9122223dc70a821f11e5020607780e91b2a36b43d2808101390926124870f0d1a392c0d89722866b0cd4ba787b5849207440c881951b2a563c72f43358492088c3dc86250c560cd46ca80370116501cb678e051c6e0c741ed8df3028e045c07c80fb2412012c6e64335844649ac3df83351b5a020404e82852e4e1f9470243358f7e1ed411183351c0a0f6c6f9814728421f9614694288f7f035cba747b5861e52ec702831d285109263da8df3044649ac6f082491b2a06143df83db1c451efe06c87a52a051ed66f082491b2a088c935814728b21fb43d287e51c6d09266f080fd246e074411187b90f6a37cca798147022e0c3ca5d8e05281e)))) (q (q (q (ReplayFast.packedGroup 6 0x37dc06a80e11b4e37a40248089013a00343bd9407014e379c08982851bca37b41cd80591bf2031412d91cd03fe37f42268df106c637d42a7838706a214e462940c59bda531418a8deb17ea0eac541406780ae019c005802129f606ca033c0c50015015e005805100ca0fd431286270c56015c6fb806703a20034026804f1b4e034c6f49407157637747038a3280cf0194028800b00ae37dcac7810307ea344a02bc00b00a2015c312862b022d016e005805100ae1894315805b00ce37dc08bc0d501c2369c6f4800d088e501c3db40678016033402d956722ee01941fa87192b1e019c081852c80cf014431381d1001a019c026804f1486369c70380d31c3e37a202dc00b00b6031600681c080b71c64005805b004253ec040ccc300c9016e0288dd700161c3c34b871b1bee03540708da71bd202743bd80a71bce45dc6f6839b1be20d8c1a8838718b501660288de5013a379c18781fd0fc636b46f8400d806e18ac31480808017031406c800d04860554124800b1c4a372406c8e290a7201941f580cf1b5601446f4870f0d1a1c6438d80c7088e376407f81b70826045c716400b80a204ac00583471c6a0f6c6e18de706a237c2005c12b018a033c028800b013a0f6c6d3400b8256090c55d81550492014402b805b00b2019420a83db1bf2379c7038df507d614e420b95571086002c1124415825601441ed8dc2825704ac12141558e1e1c640aa854e8487031406c80db00a237dc1218e2685470f6c3a6412b95765c7a006c0c501b6014403283f50e1e1c64006854f0a9a172c671812b1bed003606280d9019e014403283f50e320a8c20a84d5086200342578dc2886301943138df91b6238a43078611157602742188e711cea120c67944d580ca0fd434a8685094218446a08de8801b17ac06c80cf00a2015c02d8065097a369c6f48df5157602741f585391c0e003420b44bd80ca0fd438c84af8c22149a20ac2a3018a036406780db00a237dc6e88e651b5e389c735809d0a72386434a87190d2e1c6c0d7950f1c9e0e746f196d506a2314c54d816518f50a8e2f580c5019e036c02d806507ea1c643138629049210d46e88daf1cd6132473782a31bc6111c29542a38a6e219a095c60d0a4d03160628d9700a2360c09581b71af603546cc824902ab112ca66412b9b421c3c346966b1b25045e3c1857f0b6e086a062c0c5018f544c03240c59afe031c03283eb1afe03146cc80d51af6111c6c080ff022e36842538412822f03546bd8051036e360a062c0511b0601941f58d7f00ae016c0628d7b01a6362c55d8da3022e36840d88d8101fe04ac3e18839082e191c6c38e3507b6531208bcabb1b4635ec205870f0d1a1a5438c86250c4e16ac257855309ae345c3308d18818b01446c1806507d6102c6bf870f0d1a1c6438d84471b0203fc20981b71b42154c2bf81b30c2216dc0aa405180b6019406b80d111ee045ca7c8d7b157602746d18d87097a365c1f5864700a235fc0628d8101fe0a8c20b84d529b50a8e25e8d97018f14e46cd40c580ca12f46cb83eb088e06f46be8da10a7a555445e405181ae045c47b94f91576368c0688d7b013a361c25e8d970c8e031402494f700a1031603286250c4e00ec0628a3080a3045c06b88f701a235ec04e8d8729f22aec6d184bd1b2e191c34b871b0c4e36040288d8d07362ac41c38d92818b18bc6c2405180a200e43df811701ae23dc0688d7b013a361ca7c8abb1b4612f46cb864700ca0a8c6c2862f0e1e1a3434b871b0c4a189c6c9839d156206fc06287830f822faa028c0d7022e360447b80d11af602746c394f91576368c25e8d970c8e0124032870f0d1a1a5c38d86250c4e031c1518d850c5e014451892091b260e7455881bf026a1e0c3f78c9680a3045c06b88f701a235ec04e8d871b0a079c03294f91576368c6be80fd02fa12f46cb864707d6014402d803500fe003c3ca88450f9a06fc20a841702d616e46d040c79b0235f40be809d1b0e2aec6d186970e3636341cd85f31b26189c1c38ab10c8e031c6718d968be702746c38abb1b4601243138d93070e23ec55892090c8e04dc1248d96822f23dc06f86250c5600dca038d9510f6029c70480490112027471f8e19022e1f9c6f187bb0f7e370418e91d5037e17ca3f3c62b0c4a501c70494b71b82542c14295908f77037c6ca8dd111ee21ec04e8e19014e38fc38786970e36378c1cd81811c9e0d8c1a883871529045e06f8d950c5623dc31294071c1221ec04e8e19009200dc044920901f2029c02b87e30fce1eec08b8dd11b5a393a08bce3f006e0cd43df8db91b820c7408b4dad80ae0d44a224d9591ee350655d92e68827015c02d8412897b12f46714d138e3214b2677c72d05f219da671c6270c5255ea55dc4531c3d104e209812a8fe31fc409444138f8620e420948f781ba037ca6e88f71c4e022455d94fb1c552aee2c081b380ca0fd40d94ab981fa0462545c43b2469297e3d0926b02fe55224f7c25f00bd155e29c85568f7f012c3df49118e4a592a404c80905c923de06e80d71b1523ce0a781411ba5223e41b951e90f7037ca8a486d957233d42c68cee90cf03fca7447b79be2379404e8de701f236dc38787190d2e1c6c6e1811306c60d44b6794451bda0d0c1ca87b70fc60c74a858117074e2fd2432c25f239920ee3c28c928fdf) (ReplayFast.packedGroup 6 0x4f620fec78500d2004c036811705e2005c51b861f0d4207f44e5834512e2161429686c7122a09ac30f87850eae0e8c2db41fd80d2004c03682f10b0a14b43c28037007600f42bb86bf136607f4af284a1093a16042cc84e9122a283c4ef816508be56920fec039006e0f6448a85a11ecd045e3c2852d0d8e1d5c01b803b007a11ec4e581fd146e187c3508117073e17cc49e8585078215dc35f897113660ae445f826b0d36598c417849d0b32221c2748a0f08be277a2f9c52d05c617ca08bc03700760ad449e82e30c1e045c4b897172111183e48a8039006e26cc1d38f871daa06440f0904c8be71e1448a8039006e0784950899307a23e2476b8191209d11ee3c2834512e21a9429686c70eae245423d893d002e1614af18a37073e0edc30f89b304d616de45f8681105e283c443845922da277a23dc785122a25c435286c70eae00dc01d803d05c65c5cb3b809b0ffe3b146c48ed928e622d40fd847b0dee28dc32f8640868b1e1401c803b2532045c94e837b132626cc1798915068a0f441e0967312790f162db84af0789172e17c96728b6f004c034806d22ee0bc21e2c7890b6e0f143c48431126516deb538069006e00ec01e806f05c610c450e896703f63b1484592ff09fe270423f908c878b0f14af145858f0a0f444c983cf2ae626ca2bfc6bf093915ce2b9817a8aef00dc01d8275076e42122a9d5a12ced14de1db82b4864700e401e94530a55045e01c803b076a45d2062c2f50931029e09d81c8802f00ec01e93848027005c3c280c5002e004c05384af0f12259a053c0c50a5a005a009c0c5002e004c0e8852c8027029c06280170a5a005c01e803925a6031429b93dd006e00ec97f81170c3e1c940fd8013130a26044c689890e563b1cb6383b905ee25f2009c0c5002e00f401c92d300260c8c281878914090c8e3c489ec80270bd400b872d018a00f401c92d3022e1ab40fd87250c3e4bfc29b83ad00d6004c9ee813b0ee61d5c034803b00da01bc24c8847105a21cc406923d2cc20c8c39b8365235e424c1dc89ab133e208c4d24117ad4e005c3c48a1c814f0314053803d00724b4c9ee8017127a24cc491892b2d4e4bfc0e884af0e5a24dc494892f1242187c39282f52d8d029e00b80a70a59031629b803d00724b4c9ee8017105214ac21880c50b421604280871d118e4a742a9899313ee25c450789cb05ea116c2dd856310ea21e442792490aee24f408b83b713660f34ab445778b02005cb3089b3240a4cdcb3389de8aa71e1400b4537802e14dc48384310f0a245229bc789002d14b63c287891445135639296c6895f00e401d84d48863168c414441780861fb2189c72d233108c628785970b9215da0ffd4b922bd07462878039007a105a00bc017007a00e40ff4017a35a01ac034806d00de28542188a29002e495cb53878b1499005e8d6852d139e28542188a2909ca1a94034806f09fe00f401c92d313fe4c5c43a929b10e612bc94c89770a061d6400b862d0e4a074431993e7128209c4189823122990c4e01c806d00de291c33795e706263ed2296d1ad142a10c497f8a4d097b1e2c51444afa35a28544cc84af139e46b401d916b147a187c01e803925a627fc3998431145216b4281875925fe29342c287210d52246c9cb8977253a4e6417989b903aa5bb2257d1ad142a00f401c92d313fe10c451493170f3a234c439847913321ccc28187590076246c2578977097a14b42d484d587864b1225ed1ad142a1d6401e803925a627fc28189990e6610c4514931710e61e74469891b095e25dc38e929c895f0bd4b7b8a4d2d4e28f424cc61f24ed11260fd8ec6886346b401e803925a627fc28188290a5616042d085a30e3a246c4e78a4d0d5e10c48d6968725a25b044dc44318f3a234c9aa929d12ed105e2cf852c882b3dcc75f81852009104e357933486c752bc2b243159eea585480342e5875a0594a7041d18cbe50ac0e842a39d223dac0bf8f5884931ac492142438e8a4f22112c61f11361fd497241ff8a1e14aa0fec6b72c4507463308a4682ab4f9c1d096508257026c48d411785ce578a089d2d313fd03162cb8828814f0f1413886bd2a0d027602680490d361a4416f408981ce58ea033c80903ad016e224969c80b305b418593f480af0b14172405182825392006c7312849002e028800d1b861c3c346800b00b236940db805680b3003406a80d31ba22aec6e4400b80a200346e1800b1ba203846e4870f0545002e02c8051001a370c005870f0e321c6c02d958f09264ffc8bb85a90afe177427a405b8e1e1d34028800d1b86002c03383db0ef637240698da480b301440068dc3001601941fa870f0d1a1a5434284bd1ba203546d2953f0932183402bcdd50f06086c3bb8dca801b002c00680590366003402b800b019a01941fa8719092602a4010852b00b605641e0812280b7002c0068493019a02a4010871b0e32016c02b806507ea1894315852b02b2048c19e940707bd016e02b806507ea1c6434b868500b60f5c1ed82b729ea14aa033c06507ea1c6434b868507ae0f6c15b94f50a59016e006800b00b301941fa871906ba124c293400d818e5c8402b800b00b200341ed95011b5603547134059a9ea015c00580cd0d2e00841eb83db22c1015e0058051019a019438787190d2e1c6c312862b00b6015c6eb80ff00ce)) (q (ReplayFast.packedGroup 6 0x276a1ddca23148200cc1de83bb05fa24e41cd826122c528ce51192ff148128c601780350062101c8b58ef91f560ab419d95b50046009cb6491b89027288c520802f006600d4018881303521f4c94d884f0c6e4fcc51789c72606169c203916b1df23eac814833b06ce01c497c4a29ac6a1de2409c16102ca204c5584a258e5613ea409ca23148200bc019803107720e5c669917f10ee0bcc4b6893904c20ca440982949447288c3c58a1e94471e14a418a44943b00bc01a95da904f00cc01a86bd8e4218da125c033008a52f435e412982860d2c0948827049528560968157278e04ea507c72f08221b3c2dc845f0a0649c42584a0589561e946ab401380263802299c0130a6527fe00996168a3b004c28e49f780265a4a4f6c0132d6510a6009842888d7004c235430580260c124f3c0132311277e009961a939f004cafe49cb802646aa4e0c0132b0926e6009956c9367004c8ce4277802609da4d5c01326ed26960099374933f004ca2845178026145a4ccc0132755264e009931a931b004c9a0498980264bc24c2c0132385260600992b492fb004c94a48b1802622c24bbc013243525c6009915088db004c23644678026119a4b3c0132449256600991c692a7004c8de402d802600b203ec01300f9253e36a855892831c4c3a7428b843e24ca143c28b050e39f249ec28b050e3b2a49bc721254524ce8fc920d2d0124be11c939104a61d4a495c61f0e4a0bd445c4129828604a2421c6cb10851fb602387ec8f770d443dd45ff82fa2ae202bc0d300ad014607f805085cb1c9417241fd84ce07f200ac2f700290b6612082d8890312042ff49298b725c2a1b5c75506d519de3958676924717ac93f45598e561562490c7592a8d246e39296c492231ab4488453789ba14da48ac763270105561338154920f0e84b9247a58b0e1e9247dc2eb2a9d025e0b88096898b1b8c26242d18796597a044c2d1011123de2ee8b40917b0344a8f48938b2e5a22447c0cf2da521ee0ad8752908b1d6caef48438d4e51ca41cc755272d20a6348943083ab1d640ea427984f25722411c6c52579138e36484e290131c9495548018eb2583a000c14500011fbe35296028fdb037c54547e784aa0f7a3f1c3b3075e2a4a3e6c013080e144c9128467014612823e2c78514491f0628687c08f871e2c52844d18d061a2426847a3847e1e8c02b47c1809e012c39c854e8f7f4c5c982930c8f770b0c11f943688ff01946c9847f1c9d1ede2f481bd22a51e0e00991a08e87004c65b4547805e297a113c0d1111d042e009835b04a2055c113804d038e1e0c119823723c21cdc085813b0a8e151438f8743061a199c13d93b68f07089c1ad8157004e07bc096813b0a8a1c7a35ec2450586548a21cc3eb08720fda1b9c37306bd0f4e09487c507a51a4e3b592ee8d03098c17188a310025772319c7450e8e1c4492985268c1f14348c545f38c92163e44984b08aff143cb8996cd0a5115de06486e32549154eabb93608a6f116436484b0825f09041a68369104e04ba25ec2c7058a432224dcf391e620b0c7a34483890635c42c88af28907163c2ca8ae888fb087c862434585ce4f3416a91df2b190d0e353826305c60a42191c025005205ea180c0e9284d07460a28143221904ae048817b037a4c5208bc3010685044e27284dd196901be32f86610e961cdc558406d8026012c939406ba7fe3fdc1f1403d8d061a4c15e4039a57e49bc95640138646004a01bc263074e57743cf92ac802b1c8c00a4017874a4f84218882f0de659ea00ac3a52ce1004e009924f006e004c00b8015007a1cd496595b4806f004c036806f0cde4d42009c1d1022e293425e81170026279c01b88c910de00e2034c65f0ded00ee17195a88073045c01c803d105216042cb8a152d86044a01bc5f30076074408b8a4d0d464d5448d40138be6074408b9333149a00dc4a08013273e00ee2c088288027045c99985f30026256401b894105c601a44dc826b03a229341d2803b11a21fec97295bb147a45ac0954037822e4ccc0e88a4d097a4ccc08b891b0026256403489b904d6074452685f3074a00dc4e7806b119221bc8c391a522da2852035c1d1022e2934b7b891a806f00dc01e84e908ca15fa034c11726660744526806b00d212f2035c1170026256417082e30a6e2502034c1d1022e4ccc526801312b217cc0358069006e00f4036806f068a273c27484650aee126c24e89410b021adc1d78263273e568c92b4345a66617cc1a281d1022e29340098959076e250448d85532ded0d1608b933303a2293435187550026256436585f3006e00f41a2853712820ebc1318e1d21ae3b5423e8483113623249cf4345802601a4036834505e114de01b803b0a6d173639a85cc8be7045c4bb81d112e21cd43c58ccb12cd16de28185688b33517c0fd925c825704ac4e744af8e6a12ba2c2c5850c06181c7b845859f6218247b944afa5961dba218c26b254d07460e887352d4e01b4037924f2661074608b81d1095e25da0e8c11703a2285497f89cf086228a401e803925a627fc98b88750ff65a9c51e801312b245dc48d894104c607ec1d691628a5b087c8fc447b8eb21a021e2c6ad044907f61d381fb2d4a517a08bc78500261e2408b89530862253a08bc3c50f0a045c034801300da0bc40fe89b3068b00e401e852b0e3a) (ReplayFast.packedGroup 6 0x78401780350ba6185430c858109b213a44e484870d4a21442e1432791da0d941bd837107061e0c4b7899105ea23b4019803128e227748ac8053112225444078993064d14ee4768739275a4a7c3a7896f0cd619b41b2837107061e0c4c6899105ea23b401980350062173ca3886150c3227742c089cb136627243f7884d10220c9e190839f2a6d0a2e00183bb006a1e140f09483147623bc193866d0a7627f439c93ad0b9e1d3c4ba828b0c2a18649ee838313ca16044cb89cb05ea27342a588150fdd14ee193865f29060784362872f0a76279420891591122225c438924b0b8a16ac2e485371426273422f85a12dc217ca2e2d1950c2a5b9c509453ba9060c9c351865f0cd623bc0f086c50ba614eca38861910a21e0c26c85c391661bdc17092c0864f520c31091dd132e1cc494f89fd0ea6520c0f08755006600c41b2837b12ea1c8c17a8327101a211c2818a130b4b17248ca454b806600c41b2837b12ea1c8c193453ba2da48bc509834f139913be39182f529510da6276878285171ce43a5874f0cd619b41c18369009e0a2c4a943698a9651c4036428b931a13ba110c3650ea5014e1e8828a8007000c35584790c5a0eec0298721104e222c4468851102e4f741a7822106d245b42cb936700b614ec4e98a1d0b2a240229dc7390b850da6019803113d6261c9d692d512c60d9449342218d56209c44188410776485c355882711160eec1108851069e00bc01a836913aa08c422b848b0b2a23fa1b4c6ab104e222c428834f22da1e14509434f805e00d422d85890915088635588271106210439080330ba246b402a89832a36252a02ad35322b1014e17280530e521cbc52585cd13e9014e35582e5006600d49ee899100a61c944b7837b275a4ea43a989f51496197c36686351106223446b8841102e4564b9892bf13ba25448b680552d0a2832029c6ab006a00cc31b888d102e014c441884111ae1d4c32f92bf12a246b452592d50d9a22dc46c89f500aa10443bc89dd0b7645b45064053806600c41b2837b124e25ba001c3bb05ca16944e485c5058246b452587290d42243c441888d1082205c90780530442000c4c842218b8a46b452586610d42243c4418841116e102c394920f111a205c46b929b0d9a1d5c31080550ef208844b793ad13ea16ec2088a0d2bd62772110c40b006600c439282f5113e0c9c29d83652afe27d202ac03300620d3c1e6834913624e644b78725064d014e17285c50d42243c441884120aa173c4ee921713e9000e10b800300a601540198031068e0dc4a16822106be25bc3f582f30e4a20841b483268b8b25442e285ab0baa292c39486a1121e220c46b8841119a567c90783cf1322085c45789b08b8b17149ab8a4a8b8b254401985c513ea4eb44b7872527a2546c4c845c592a24b7c50685bb0b8a237c44a959f27ba26422e2c03500ca00bc01888cd079e0f440f089b113221d8c9ef873b060655cc1ba92a12e324cac7678e9a8b4b16942e2803500ca1aa439088271106168438b888d102e2104316888911ce24643a787350f0a255a38bc0790802149c29787170e224e949954889a7ba00cc01888890ea60d941bd891911d223ac493c2f5064d24661c18381131a272c30d48898776197c99f92bf0e9e1cd43c289968b8b1694354882710fa233c4418841077625242e2858111fa4f749aa897f12be4afc1bd92f28b8b16944a486a9104e220c46b83bb03c2520c4e693dd0c2a25fc2d593c48b4b16948d68785139916961dd8661235a1aa4413888310821e1436285a50b8a284ca3a89fd0e5e485c32489e5081657aa2d2c5a512311716354882710fa233c49b858d123116961d883ab12ea4e644db459b806600c41d2964e85cb166c17285a5261228222d2c2e50b4a45dc31085a323da4d7c465934f0d3e0e7c4d78935121a099c362847a8b4b169498489c485cb45dc2d282e50d561ab449342e58b3645dc017803505ca1714478892d27e6213443e890e8b8b0b942cd803126be0e7c1e183b90b8a22244b18939134d222601980350b16464c43e83bf0c6e0ef44ae45c58c5a25b2172c59b22ee169447e89bd124e4d7c01883c30772257c172899c8b3745dc2d280310b3651b49a794670eda1dc4344869f073e0ee495887cf0b8a26744af893913891f3e0198031123e24d4492872505ee22241df45c5806225b44b085c50f9e25d449c8a3a92c300c44d189f1127225824b6c03111f223d448689398cc20bdc48845c58d9a1d5c31080330f9e099c8b187f90fea21f48c3889b08b2243c4b589d905ee57c42e2490f806600d433086348f9f25744d783bf0cc2220c420916d22b226821ddca2314820eec50587cf263a287a3e7c7cf0f1229123e7c3bb141615a639a955c878f139424343bb944629041dd890f0b164bfc4e343bb8776243a1dfc033006a1c9431b43bb944629041dd839f077e2ac48aa935f148a1e2450f43bf944629041d383a312720f1c4b643bb805e00c41dd86750ce60efc558816503521f3c43791870ad2204e385838e877f0eec1df893914462904356930b145d0efe1dd869f14460efc52043bd8dfe1bf4017803102ca06a4a6c87ce8777204c37e8a23148200bc01a8a33138e116c245884910a621bc3ff85690ac65a1c0b08ab1077625b43928a2f0d6a47b450f93170b6216bc4f98a450bc2))) (q (q (ReplayFast.packedGroup 6 0x14f4326480f9eae3da40bf8e8e901b01e49c547fd84b2097c1a047f183e60d023f5d3871ad500561e580148fa30bdc24c47cf879a33523e6c5b50b76355a3ddcd5725f6340a25cc4b90bd11e1e13995708e2f0cdca71470d9c060f341e88b8880a3035c0bf805085ff002419e82ff04651c2e3dd95248aaf051421e85568dff48b4307812508160d5495c86488d7b161cacc46bb8c4210448f5467581fe05aa328c2672d3220bc1c6464786062624a3c42fb85f615a461b42fb8dbe309c22f86c3290630fc3c58c4922ee2c6c54796b902ca21d443c92491089002617d833c800f08fca1b87b3016a001c00487f08c83033c41b888e8c7f0f3c9fc463788b6162c2b1463587be095419e45cd8e6e1d341f086690cce25f41ef45c78e6e51821c8c2f902ca0e42212c165084917160b293828b870bac3c1874e8b371dbc35d91a30eba1c7c9ad8025015a523c47d442591c220c41c5870b084915fe0ee83e289231cb464e44878d9a5c0a212c363071a1c14b8443c7818207740e443bd8f1645dc6a84361899a114ca25435f8ca246c21a7c09b109e1fec9f5848686574c5c0b287e8865307740ed807c864345dc5b3826725fe47b48f78cf71a8e34fc359809b02ca5aec1c742a78eb25ada145c04901c621920d5c123004e0832055c96707e500ce9d192f6805f4fb44d5922880070eec001828b073e02ac1db83b5005e288449d86a7006606ac4c840338ec600d4032803300620dc439d8303115e52641b094e31efe4b347be41ab927600cc3c48a4b235a4bdc4a886df0686098c10f89dd0ff21fd4af991fd141a47e4b1689f4805f1a8c3c5802f006600c44b28931120a1c8c9cf88d1119e234c3fd88110faa0a5419481a904c20bcc0b0839c81570eec145839f006600c405581ab0d7e0f04153832111f2257439186a326aa2344467929b112a20442bf8329065626bc179870505ea0d94988897b0cbe0d7c36295f886430eec14580ab03561afc1e082a7073e0c8447a8723084a204446783bc86430eec14580ab03561afc1e082a7073e0c840b08165069e109440888cf077f1a8c9aa434fa2a6258a190c02f006206a43e887d7102223542128965069e0c8437f83bd8d461da21a7c26b128a1e1c8d68974854f0e7c01780330062244c4d8896f05ee0a9c0d483210fa61f4433a929b10220efc1948a35077a28342ce8a30854f0584153816513ea481c50642a785ee188439782a722a62832190c02f006253aa153c75b005e00c40b283bd0a0606a43ea870c83570a2c1cf83c906f60a9c5108913136224ec133802f006600c436286a70f120a5452587fd0ffe46b439a87d5116a25443a681ab05c6197c30486f6854f0f1c153826704c626a44a391ad0f0e26da153c6b106f600bc01982950ff21fd43fd91fd230e23443b486f90dfe0d3c1c482a7235a1cd43be874d0d86197c3258217285a1e2c4a683cb13150a9e3c2878b144d02ae1dd828b073e02ac1e085c3054e0c841e3c78b12610c861a786af005e00cc19085c4869f1e2c4d443218d5e00bc01a87f50ffa1fec8c3885111a20d3c50e848b0ed219fc37f878b1352280c4eb838f02c2504a153c02f006628844d8893b04ce1a941e39215052902ae1dd828b073e170c15380ab0b521e2c48989b112de0bdc1e3802f006600c4426884910a6204442a87d7064206a41b2816125aa27d4a09930d13b91096391859a854f28844b289a90b8e2412055c3bb0516170c1e482a701561732153c3bb006a019401780310d720a9c248863d0c7e47748d882ad1da6367c74c8f0d0c8e21ec77e932b24a6107c212953489231ae40198637055a190c24890a70c0642aa153c3bb005e00cc27a86350c6e0ab485382a70dea423a31bc02f006600d4766863b1df118d635c863d0c7e47748ec91b1055a3bf476986471e19173648689af146a25ac2e3c7232dee58742cd45c3937e1e2c4e4428b873e00bc019803122ee0f0c1dc92ff05161db49a786890d3e1f3c4b685c704ce0a543fc87fd10fa1f5442881a9035605840b285cd0b8655144de45cd806a25948af8a1a8b8700d401785c28b8f26744d480ab135d0a2e3ae839f006a019401780330062167c14589a7133a23e44ae89251352116c8c986b310224fcc424886f114a268c39c850d25aa1c7c1b282f306410a2e01780350062171c145896312be247c0b286b3035249149f945c7805e00cc01a890311fa23c422d86b304ce0a5490a848a85170bdc01780330062171c145892c8b8f00bc01980350062171c3e89193035205944de45c784ce0bdc019803110220ca41de8a03137a458c3fe8851078d17161338294815702aca3783c7805e00d41e345c38c12121a2bfc033006a1aa435e453b840a1f342934327889e13e2172c5970b8e15fc8ca428b82ca0ef4b0240ab8d42243a001c3bb05ca0a2c00194831495000e1dd82e50516000c51a83270ea60e0c1c0837b23ba264429d89f511da07841b489dd0822014c4a880ab0f06264c05f94a505aa46c431f40ab946a00d420189c90156186430d85c90b0228342a5d6c309d321d442787ee815700bc01a844f0896190477b863d2aa2008c055436983c2174ca3883690c310c9e29d89f50d9a00bc019865f0cd60c9c3a7873b1322078427489dd22b2014c44889510fee4b0417082e707c224ec1cf828e89d3) (ReplayFast.packedGroup 6 0x2744398836507aa1e0c16883531786085c06146ff8c8e15449998d048c8f154448f91770c8e0bdc1d0945f105e20b48c3889510361e2435386c71276340431084872d32115c37f873919e216ec8c28cf88dff16ac36382f7229616ac3948cf90b7633c49e886ff18c924ee18787370db64cbc39e8cfe926b1ab4997473d8e6e24ea323c789123e0c3c8bb8ca90772468c67f81fb22f60c2455e8213075a425a2a8c91f0e7a33944e189352d0233c439c894719520ee4323876f18ca1a2439696830aa233e24a3c73d19ca247c49a968119e21ce435382f70742517c41891870f3a4cbc67f86b5269e160455e893923de33e249cc165294524d635384a31a0a32a439a82f70742517c41891870f3a4cbc67f934f0e7e55742c08cf12d8633e239ec91f126a0bdc1d0826728be20bc8c387fb0e7a1a9c3c48ced235a1cd45da932f05c60d0c67381f32406199467492a727ba317a39ec91f126a1e24a2f88310f3a461c1d082f70d4e24e439c932f0e7a342c9a78ac32d72167c67e473da8be138436488310f3a46b49e8873d14e258b4b5c8bb89273138436486a728be20bc43f8895230e0e8417b89390e764774997865f0dee0b8c4a391ad176e493c8ac8bbe928f197c67b8d0b22b2199468749398d4e517c41787fb230e099c1d082f70eb645dc49c8cf7128e343c39b8945265e2f0c68583430cca5b7a4a3c895242e57d4685845f0d6a47bc67e4945861e1b7439b932f1a1624ee33296b492731384364945f105e22548d687350e7a2edc49c924f177d24e699691588e7b1a9ca2f882f10fe225440287fb04ce0e8417188a3068600ec37b821703e6197c39e92031a0e0b2c6334935926a1e242518cb1235a1cd45d3873f194a4f4c2d98c4f2aba493c6538201156124d64968ca2923f45dc5a5891f12632cd4496c7890945247e8bb82f7123e0e8c52d492596a246b457d491fa2ee247c5a38925124f1e245a84925a2ee46b439a8afb2d3e20c43ce89252aba2d22492d1772d72296a48fc78926662d4242ec5f90be241b2408c0b110b9088632f822083ff0bdcb24945f0cbe20bc4168753253620441b281fe8fab2a246128c23184216b40b2845b23e117de3ce87d50bed115694184549227243c3038609225d243e836860320d5243686386072089150e2a1842f2dd64aba482c02900560c32481c5b10b7a2d4a480cb6d16020b4459448ff8e5a45f247ec14902a23eda22ac455124635622fbc09b0d6617da47cc2670d6611ea47ac45b0ac6140c59c8cc118122aacad38baa91e3313c17a8c0691df302c17a8c5491db317417a8c1091d7428486590ff1fce079e0f382d891d30bd459048e796660f2c58548cd879e0f3457b48b585ee0caa459d3e72552458a457c4990bcd222634588769027459443881650d7a159433f88128bcf4f742f348839dc63e6243ece730381214e239847500591ea61cb8877050225da2f3c5e716fe1e245b981e10bce2dfc3c28b7d0f122dcc42987a90b5621ee2d186148f53298c2f38b7f11962cfc8f687a90d1208c45b548538bce2dfc3c28b7d0f122dcc59683cd11962cfa426c1e10b49179e2f391ad1609179e9e98b2d26ae16ac2ea85e50bbe179c5b98b6116d62d5442682018e66087c208820123f121369278b7a871b09ac1e7838c8f53059497f8b4d08b6162c2b3879d0f1210945b9839f26bd170e23989fe8103020438f45839ad6197c251917719ae2de413382f707421ab40fd93e71222220c44691870ffe0e3c14a818515d114f62518cd707420bdc13386c50c421a9c29e8ae910fa11ec6ac859f269e35ac2bec66127cd14f63ad882d0f520e3c22b845b02c23564287859f0af9128e8e8853d22aa128c602897904360ee4017453d91960ee48aa84a323a214f49818c1e8a7b45548e884a3188614f461d85830772468c62386ab08b611e43ac834709ca45dc58f876f0d0645eca4b88410e261c74549874f013615fc99c8489172e170c42482632af2312a420c30b02da0e5a251c3b92346128a41bd1211f660c7485445cd901a26cca1d84052689166e7b681971d25128e2cd915522ee0ee43b7868b28f2128c59981fb260631b4187949704262a940468ec68947166c1dc876f0d1651e4341930322ee0c3c8aa935f0946250c5a88b7909ca525c1ca88770afe1c4c38e830b161620843a7933902e200b42e6878303ba523c1f185c317064b3c10f866121a1170e40a935c89470ee43b7868b28f2525c1ca8713061e15fc410830b0e3a1dc425180250e9e170ca7f84510e9520864108232894745dc18783b9292e084c2cd81fb22aa128c025891d075a3f12251c3b90ede1a2c1ca830b0e3a1c4ca4b8683260600b43a7830f07024ce42e685c300b6128c3a545c3861e4ce4295457f87721dbc345839506161c743898877292e1a0c0b8857f05ae0b7c024802d0e9e170c99c85cd87f614aa2bfc3b90ede1a2c1ca8713009a15fc41091568aff0ee43b7868b072a1c4c13e85cd0b8615fc3c1482784fa08da40bc73725364f9c9cd881710430944129874c902f525c119459b87724c0c8aa8d0b22ee2dfc51f853d1abe1dbc34f830f04364d7c6b58aed09ca026cb58884910a621bc3ff93172cee352c5f687390a1a4b5494f83990706471429584510b3627ba40ac05b0a551936ab995c28a7b0ee49a4435786ae)) (q (ReplayFast.packedGroup 6 0x1b9c49e8ec703f6323c1e88be4927b2a7c3cfc3d114dd1b9e59583d116050556008935f26061bfa008c7710b3e4d7c00893dd05c21dbc34192f723464c0c8bb84a312de05541a98cb119fa31b46858ac302ca24f413392e50d271e7c4424155a2ee4c0c3b7868325ee00449ee935f0ee2167c251896f05c207b4035869f234605542f38b71168a2de4599894d1286187c39282f7044a2d9c96a929f07060f6c4d98692844b1cccb63415592ea259455a896315da1d6c0aa826708b61b9c1124975875a3b1c04d81fb1ad6336c6af96bd193525be6218c1f1526304461d8b1f180a5ab404d96bc92b3256426e8c6492db13745a9496b9dda3e7c0c8906892cb2ad449e8a6892c72b8455683cd15392536b568a68927b0e841d38a93079a2a0a41bcb0d07a22bd240bcbaf07a23162308c70d17e903ee03a807b05e100463b7868325ee1a2c8d193030ee245dc1ef83e306ca0dc400880fb291e1844a1e84f505b21d2c389839508521cf66088cdb168a23b455a806f12350f4e2cf8455070f1ce491640fb8ede1a0c1ef83e303ba0e041c18371070e06bca52873d102e07840d881ad06ce00441b281ed25ee468c8bb80fb0946304466d8b4511da2ad45588661123503ee3bb878901f60f4c5c983d117fd0f4e3bb88370dea437418e8f8e81f73cbc8488f81210e3f2c163835101f604fc1e94387802207b498191770ede468c345887707c601ac34192f703c20e1c49e8c111962336c2248ab4927b0f8c0f0868b10ee0f7c1b8868325ee1ddc21494a505b206dc089909b127a43b2214c789123d044e0898ca909c2328a1c3cb4505bf1e2459e4011a6be1dc42cf8010850f523c27f401187be0dc41c183e30ede1a1434191a30ee21d740088739253e1434995852b08a253fca1f933f004a00a401594a508510046981838507be0dc40f6917700d61dbc34192f70d12468c3ae8011050e0e1c49380c9119a247c16f894d0be242641448ee8929b17c486c492789a6135ca47964c850f0e141ef837107060e041f1868325ee06d40db81dd294a233448f873d05be0a1c79a8fd321620b241a88416850f0a1c16384171f8a0a2474e44178f122e9216fc8cd070a0b7a143c2871e4e0a247404387882e0b6606494a480230e141ef837107060e041f1806b0d064bdc345868509ea11542f481dd002209f416c841705ae529411b80b1035e249c0158435070d249e2f4845509ea255c4ae896109c21f9e37990ec882f0e14466909b05bf249c1d3870d150500461c183810f0654ec008817b229d0b6616c87e70e924cfc228932b086e14ac38e8513142a105c226911b214644fc7f48eff1f5e091407082de8fcf1bd48a244178e924cfc228932b0a561c742898a150dea3fbc8a19121106e14e449e8b1485bf067420b42d9a1da43c499f844d21de439c301895683db468c8bb81ed042a0e043f341eda34645dc8e5876f0d064bdc34586890ee21604981937306f650b41ef83e104aa03c410782f1003a009c0f281ed05820b7c3a7833f01621ce439b967902b206bc3a994690b3e01f432f8453089a5b5ca7e8455129a0e1c4ab895d12c213848848fef05b2433a4b0c95f18f22b3c6768b5b1a4a0be413383a70655257e1e68c7518be31c454c8b250c3e1b1c47cc3a711f125764ae8c6f079a34724aec95d0da61b3c6a7495d8eb6257c1e68d4b19ee25745b3495f8eb6318463f8b2712bb099c44e495792ae25642088c7d079a351a4accc73079a34b24abcc91079a35ba1c3d11b070e40aa4a6cab1129a332466b8cbf196a1b1c494c411125125364a68789196125364a689518f12331a4a6d5fb0f1232ea4a5cc5318a2315cafd8c4e928f1bfc65841e7a19e442485481e71fdd24c63458683298d249e1d088cc91cf2be41e88b20919b233447349259d661824765491f923e335c64a83cb17d1247e48f8bad07a2315a48fc3cf079a2e7a451c8a3224217e483148a38bea182483448178e6e583432e8659089a1e0a39ec23904fa256237fc6ff0c8f030c1e693dd0c8d1bfe06186ff07a2228c9f486468dff1bfc3c48bba8dff0c3c2bf873c86a745dc1a98b350dfe128c1e8857f15f50d4e8bb835327ba2c8a1a9c3cd07962492061d1770186236c8b2835328be2d2c17b881722ee4594a2f8a5b2e1e2d24b558926902f0e7cb4f8afb235a249a1a9c0c311be0d4c17982f50dfe205c451d3dd189d205e94d83b927d24cdc3b791a30d06319c40b857d18d11bfe8bb8b3527d22c8a1a9d17706a624c45a543538dfe4f241a988a31a0224b455848a38186237c94d857d1146128c1dc91a30f1233fa451c0c311be20146548c4f2c121e242a846ff8e6a1bfc658873d8f1232a237fc71322f50d4e9b2835319fe24b465543538e6e030c46e881b11be201494d88d7126a4f9c1cf865f0ede47743a6868306ca196410b88a30aa20d4c323c78918c90d4e39683528aa3128c65891ad174d030e48f85510c8e128c06186ff249e32c237fd177061e1b6c39e873705ee0e84a2f9187126a493c68540c38c8e154437f82f701851bfe25193331961030e323855101864ccc68740c3923e1bfc32385512666252435383a11a16251c67b873901864f4463649498cc259224a3c6b5269e160456191ef19fa059449dc5ad0a060d8a061d45f105a206c8c383a1265e342c8d1934b0e9e) (q (ReplayFast.packedGroup 6 0x156e026825300f912be064933a85bf264c1f2410b85aa042c0e0421385ea003208fc78916e1022600883c306a6030a008c7710b3e0042037c789183d004616f91a300221dbc341806f25ee357a037d1a305be00449af87891aa5004625785c503f61664044811f00221dbc34591a3260645dc2ad83ad03fa084c444806f0cfe22ca109c83d0736084c389830b14ee26422adc4af0b8a4d7c16f80110ede1a7c56c855b125a2ab22adc9490ab61cdc56e44af85be45dc257935f16d112be8bb82df0ede1a0c3c492f716e10b7e044876f0d1621dc16f4449acee1cb451442df8ede1a0c8d184af08920b7c97b8cda85bf112425782df0b32116c2e2808900221dbc34f86830ee216048d182f70742099ca2f882f109e1fec374809b02ca57742448ddb0dd653c2374d2f715d9112625782df0eb217142cc80110ede1a7c37482f728be07f4224882d0e4e1cd439c84991207140c56b46e9895e1dbc34186e925ee2ad2374c59908b60b7c44485c4895f0b7c25785c50b32468c9af86e911171e2466846e988b61ba4444c09b075a07ec3b7869f0ee2160403793e71116223442887ff09121bd414746e98f122aba257c5c50b3200443b7869f0ee216048d183a104ce517c417884f0ff64d7c257861f2c924b9437482a6895f099c22d842b0136577437a848888571e2457142df8ee2160400885c50b32116c25782df085610948bb935f0dcf1e24530442582ca0e8cad98424885716ec2d885ab22ee468c9af890316be183c21592d485bf12bc8bb935f05bd12be8bb876f0d0612bc97b8b44895f45dc044811f002212bc4a68a6902ca40722e2c11f0ede1a0c8bb85c50dce4bdc58f46e7823e45dc9af87748b8b047c2e2876f0d064d7c4c18c348b8b166408f80110ede1a7c34187710b02468c9af88890dce25ec2e292f715251716272845b0136122442491870b8a4bdc608497b88b61d6461e8c43151a303430f91ad01360e9c4218b928dcf1b1c3c48c3d151a1b9c6064889811222243b745998112047c00893030b324d7c0618c1712f6265c4968c06932f2a1c0b283a7203926461d681fb1ef2402ca48817d27fe40ea4c5c3810ea5166608f80112606166460a4989963e2a4c40a8c33130f140c65649838f124bdc61d497f8f1230ea2ccd35f0185156e17b84498742166210ac10f0e3e04be9b5817a811345dc3b893032b62058408f80110ede1a0c2c091a327ba04bc1b291c5011216ac9af82150892030c22d856710f249242ad8789094606c497b859b154a29a44bf873c8ab702242d582150ee216040b0801126be4c0c22480c308b6159c3ce88e12346047c8bb812f238a0d949ee95b10ede1a0c2ad81b125ee166c574455b8ab61b1c3bc455b8e0a1c9c396874b153e323c595865f1235112610a935f011216ac3b8811f27ba05840088581260611243c48c1717fe116c363872d0ab51126044811f025e47148bb93032b6200443b7868303624bdc2cd8a92842b4d7c08f8215130630d210ad35f2346047c8bb812f0702085498195b10022030c4c18b691aa6112456c49838112047c09791c522ee4c0cad880110ede1a0c0d892f70b361e24570497f84ce59ba4bec0c3182525ee08f8011260625d68bb80c31621259636586c90d8a2f32493c78916d11dd63c48b1888571ce4215841f268506760ce81971eed135e2dd8b5e81131dbc3ba84d70d0604bc981868906d2022449381af07c5135e34486830092013c26b4883910616c42da8c2c910730d42dd8c2e902b310c61d85ad186502263b7868307021a2c344930322ee249c07380892b3a0bc23bad35f0ee900de5f18cfd16e200dc646478198162c5c60a8bfd0b962e4201bc2e3006d16f62dd85bd1589166e2cd8ebb20be06747b6459b9106064c2cd47758ede1a0c3c091a3023e45dc0978381042a1dc48e2801126061dd440a81ad07a5205627a91330d9a25923bad30309ea468c08f9177025e0e0410a91c5002220543ba84d112cb13d44b24815a60613d43b786830f02468c08f9177025e4714008868b08aa1ce43a5865f12ea58bc2c1897b072a1c7440a907692f707fc48185bd1a4e592465a41ff96d2354c0ff8cc892eb17e448749659f52445c8509133063a58da0ffc3a103fd1dd627a8f77208241a483e9081063a180cb1b44d18c12181c8a1429789ba2f22097d1a30ea61d3c39b94b1118e047c1b3812f08a214aa097d1a30ea61d3c39b930e823f468c3b8917706f6167c9d2871328aa0cfc08f87532df6008c097917b02f504be1bd87710ede4e94389833f0ea61cdc8d1945504b219bc229843722ee4c0cb7d8023015a4b5401595530e76047cb3c91cb0e6a167ca34830f00221a2434193ef27620a5c1b08455025d0a5e2f481b709a104be1b08297228644fc7f790cf2212050c29c812e852f044c14b86cd02a90a5e3ba8603052e0e9c2f38b4b0c3e15fa14bd0f7052e430a3bad033224a062c78446cd8c0644e22bfc4dd1a52347c6968b5303db1b3447c4155957a1374564406b8f12357a008c1ed00220deca2a93a480234f749af801100d61e245ff83cd07a230342bf8b9280d700443ba87710b3e4d7c9ee91a322ee055403583cd12871e2449ecc87153e323c59586e78c3e23e2035c15500224d7c9ee81ed260645dc03591a30dce15fc3c48cd1155e112459e46e78f12) (ReplayFast.packedGroup 6 0xe3c41788310f3a10ec310870715ca18dc6aa443b84ce1accaeb82a71a3d046e3ae801107720f0c1fa80650d6a47bc9a793dd05be1d24966810f07ae0e0c01f85810cda4c2407c845125fe150c08d89ef084b072c0e080c10bd10b7e01f934f27ba14942c086b523de19b498492ff26ca03e48bb80110786150c1dc874f0e4e1cd408d813f04960e2c228812f00be077416f438b923e1b1c0a4424ba5fe4c2409f936500220f0c8bb8c4316f214f46b7414982922ba45bc8d6f1ab2335c0a8c62111f105263bc88df0ff605245578c0d167a59dc5d641498ef2236c8b2839f029225141c58bfe82930bdca2f86e6827f00441e183b9182e34143238ca8825f076c0af411b940e25a44e18a2d1216263c4d6845b079a1092066c4450abd00fe9a793dd00224bfc9b285810006150c92985250d6a47bc33693090c5a03e48bb83c3129a0fd4032845107721d742bf812f0e9e1cd42f484a5007e06c41f2943b09ed00fe01f83d90382057cb3280e700f900fe01f80cd015e13fc09f811b01be036c06a80e11d6a06dc73f411b81b2423408d90d281b3036406e80d31d7a06dc741413f827e3a5406c8f8a827f036c0708e8c807f0f949ff81db03ba06dc03e91af09fe00fc09f81491f26180c7ca414982923e947a78f171ebe050c125414982a2180c7d18f851eba3c547a6834922e504fe09f811b029210ec3018fc71e56403c125909c8877427c8088f2d1f92092e1a59172827f161488290d5212a3cfc7ec91011dba42ec21d813f049516160a5860320323cf487c90b91fae0d448b944f78fda161408d887b0c0e1824852424b85121e8a097d2530a4a25341fa806508a20e0c1ea83d70e924b3408781c12cca4fec27b89ef11f603349c881c109ee04bc2c2824b0c12051c7f5902d225e4334874817d0e15092e82986f520f104be30386030b0a41d4828890f10f6411c7e0814b048a0d44125410f821e04ba2bfc11907060f5c3a481cb021e5bc40bd4119823250f4079857f0b9a181c856811b1f6d17367bb811b208115fe887860720b9046607e88fd221e180c88440fda152180c85640f9a5fe150c00883c307721d7407c93dd12dd03e62bf81bf036a06ec00883c329c6012c8bb894d07ea019422892ff0a860ee41cf875d0c5a1ad49a79365261219b48f7858124a6000c9ee869f07ca1d3c2e68ff70e6a17a425280fd0276017c4c980f9019a24bc08c87ed123e405c7c885ff20ad046608c891f0ca2046c0a4880f1e52581c76446519f4a3dec7c18fa1087a0544123804524b504662c2811b124a21ecb8d91d30f8d03f62528071027a0bc4160959508ae19443ef80fd124a161408c887ba07a180c81f411981ae5c6c3ec87db0f5e1ee405c941d1e3103f640780fd1ea63a2c787817f0c8103f607e8ecb02323a8a407cff520ea3d9481f880f1d6519463f6865120b63fe483a8eb71ed2203e2af928f28391946328880f1d1e1904788465181fa3b6c752811981be17fa07ec19101ae2a7c08c8ae515d2298455780fd0c421b141e686508fdb1fb482d860320b11fb6304860722091f7e123811b0fda16143ef47ed8fda3a5406f8e888fdb036c06b8f708fbf1f7c7b990751ede011c92d47df83ae1f643ef87af01723c543f68f128aff45dc00883c3129a0fd403292ff0a860ee43ae936f10f64f7434f896f26121d3c39a845500220f0ca71857e92df518ca32802910ee04ec39b94b08aff150c98f936f25fe00441e183b922ee18b49a7936526121d3c2c084f50e6a000c4b788fd1c1a42a4851857f215923f647e824702363ebc7d98fb7008e10ec301925b019a036c0578e9a92df13d42a1801107860ee48bb9103221e4424719857f8c06044cb1b815512ae15fc061411b848e0c6408d494d8c7651aa4a4c4f5073e25144b78949180e044c8c78b0e92931b1c1c5878917fd0e2e17c83cd0e5a1de446d91652cc20e2c0b28b16928b2a4c3c48a8c925b00441e18a870dfe2b0a493c9271e163a6c0c48eb0924f249c81a819f1ec5249e0c2818d1f7121ee9ee92ff00220f0c1dc875d10f61cdc9b2946510ed21ee3ae854307ea019434f92ff22ee494c493807700e2076c43d880d099e032466e49278a8600441e1804b08a24bfc8bb813b0052009c08484090d6a19b4ade81dd0182071a373c6e7124e22ce22d81650cee2c545af85b108491a7e1c187490219150e00883c3077245dc3ae87390d3e11e43e093d10a1a4a7c96a838107060f541eb883d23de47b444492d308a2017c43b936526f60ffc2a18137061a008c056817b1166183c0e380c1085d22ce2f181bf09ea03da2a1c50d0e7248b42a785e30a852226286873929c64cac916854f0bc65baa43bc3f528c60194957483d8eba1a143b5932b0a511a7e97f869f00220f0c1dc839f22ee2a1c5538a5b253e4b5417b865f06ca202455f873f2612191c561469f8d3e176c9b7469f8d3e4bfc41e80c301121cfc39c801107860ee41cf91770eba1f049e8929f25aa0e0c1ea86ff1962341467e8c6d04360bdc13381650d4e22141e5932b1062461c5e192d30f3a25144f796b927861b8c676483d83c2173c43d46ebab1249820e5d14f03960714072807c8dd30084186469f8d3e00441e1873f25fe01ba34fd2ff0e7200441e1875d182e4b548f6933d07061a1499545c58f122bb22ccc2f518ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10dc0a48d5315b61e2401b406b8a8600441e183b9085601ac17c811911063012023c71d0dba09e4b068967017a1e0a006c025070600441e187490eba1c64995852f0b02143c280837101fa4bfc1dc9177001a46b402381ed83da091458682f9161d07b6384842b128a0e2c03582f917fa30040f68c0480d701ac606442b825e0bdc035c78911d9011e1b883650cbe150c00883c307720e7c8bb8047023e202421b814900d6354a0a4c2670a8600441e1839f08560524685859995da0cac6a5442b84ce00441cf8647085615960b287e92d0d10de445873c823f0e7c4a2811f181a1e24608411f84ce047c4bf8c34823f05941c788310f3a5a1c2b28883183d011e00883c322ee179c0238775163d011e30f854300220f0c1dc917701121c9408f8047167a2cec129c2251671047e5948b2b165e5cdc5934047808e2e0c5b68a65079a22ca023c75b0e624e744398047023e5b1cb438a5c808f2984b438b68801b143c280837106ca00441e1802501fa197c97f854307720e7c8bb80470bce187c12980890e4a0914355800d086e2cac5ba8b030a7a491a006cab115f22cec5908759001910de480845b086e295c57b8b2f02ca56aa21bc22516c60b4457f425395ea2c6c58682d1161d091617b88e8808f143c280874900220dc41e1802501fa197c97f854307720e7c023877325ee1dfc36186df0b560914129843705ee0bd44a58ab0886f0e2c2c182f90b310e2e5fb82f9180d094e1b883650a8600441e183b9073e0e2c129861f0d5a10dc5fb8c0718360b445c544378b0616641338437172211ec535459982262a146568c0a8b072fe460095fb17f510de16883cb2ce62a3a129c25318310e2e1b883650a8600441dc839f1012094c0618cab18ce0f2c5de425384a6348469d95fb1ab5094e989887510fe1accb4a8cad0dee0b8c53d424586e20d941228253025e2022129cc1712f630d2122cc8f1ace2f941688cd0825f0bdc2cc4047a2ee4bfc00883810cde01d40578453086e150c2889553004a0e0c1e187490eba1c64995852f0b020dc428783d707aa0d9407e865f07720a0c0238705025e247c087c149021e0e2a0a4c583188504be8bb801107720f0c2a1802501fa0d941b883d507ae143c3ae871907020e0c3a4932b0a22554c337843708a64bfc03a80af0cbe0a0c023852f0ed6046c08c87890e790466382839f05ee0be44a28b87180a45f45fe4047a8d6502432f8047023204bc04d8f010c123afa097c39f0291046648f811901363bca023d46b0cbe04bc48f811901363a4c7778ed71d763b240a38047048a530a097c39f025e026c0a4c94510121712097c6030c0e3af208cc39f128a202457140fd8b464bd2012d2ff00220f0c1dc875d007e518ca32802901fa00942d1874f0a521cdca58812281fb0dc43a48876804b4bfc01f84512a725194012859f2abe0f949fe92ce81f313944b64073983e301c1e78b8a804b4934008917725fe00fca318025015a00ac01484512a72519402d80f9078625341fa80650cbe0ee43ae812f27ba21dc39387370cde4b3ca58807304a6048c27f94330b02000c1f28149027e01bc1a9828305aa06dc064811901fa07ec4a4428380de00441e182830afa2f0c37f8b8a8afb0f2c1e78c6c850700441dc857d174d05261f280110ed645dc056865f0a860f0c1dc839f0eba05241b081e705061a74361843d0bfe10a45d945ff919a099c20b83cd05f22a045ed832b17c510f68bb857d07960f3c21e85cd8c42327a2bec01107860ee41cf91770c2215e42be965319b515f6b2988168af3239c5a2443d87960f3c4668aa511f232320f3c2c105aa02c40db80c903ce044c4ae84db12c10d8648f82c105aa06dc06481e71292044c2c183cd12b105261f280110ed616042a183c3077245dc3ae8321050607fc34e86c302910c8616082d5036e23aa0ffc0110ed616042a183c307720e7c8bb875d05061a7436181ff0f120c845408a692ca62bb2190c321006e333a190c32110ea21e494d92492e1e2d14558857d19b50c8622d87590d7a23d20ffc06f0a8600441e183b922ee25143c0878909ca2622037c0110786030c037813e825f16ac9ab85ab002245dc97f803f08a254e402d83c30cbe150c1dc84552d460d8434186db0eda16049ee811b027e247c08785831029043e44194a703fe0bdc2dd86e72c92497a01fc0f900220f0c1dc875d0d6a4d3c33691ef27ba00fc087812e82371e248f7854300220f0c1dc839f22ee20540e5811b15022a945788a6905bf0b8c21841cb998e16b4667411ba3de4bfc2a18011073e45dc17b80370b5a0c82087c5ab07ea01942288749259a043c08d412f807e16ac9a7854325fe4d9492985250cda4c2407c84510e9e1cd41e9812f03960f1ca1e41cb8af227b208dc383039500fe9a793dd0a864bfc9b292530a4a1ad48f7930901f245dc00883c3129a0fd403283b9073e1d7401f82df06ca0f5c3a492cd05e6043c08d91ad25ee4e4436186df03824fec21e847d1952044c5578b3d197e261c664447d8b0a059454f8a79079611f22c2cc871aaa0b445ee457f830a05fc7b6447d89ea055454f8a7908fa2b9221ec57f09ee40348128fbd1ffa3d6c7549013204608f421e94428aff13d46548113155e2cf404d8eaa89ef14f427b855f98ca0f2c5dd453d96560f2c58144f784ce) (ReplayFast.packedGroup 6 0xf0c1dc839f027e098c1238ab1155e315c6548253843e1a0208dd2ff02363412123c75b0a8600441e1873525ee1dfc92786830d8616ac3b68581048e305c6128c3f0d7630ba123c0c328be20bc418843b0f3a1884383867b0ac6355209fcbe9175a2e4c53c8bbb0e6a557497b933304ce517c0fe829717ba1a0c4178be50b160d3a097d2ff0a8600441e183b9073e45dc3b98247025e072c8c291690d8e56c4125813f17262f54b808bc8849713d45578ca90226026c778413f8ee604bc0e5916902c245dc008839f0772150c12392ff071a492447187790e0a1cb4395813f18c104be8bb8011073e0ee42a182470ee64bfc1e185ab26de01bc0f381ed1106529c0979672848f2cac5818b5f167a1b1c39692ad2492238c3bc85ab0b764dbc5b441ff89ae2da20f6cad30b762b620f3cbd50b762f720e5d2ff00de036408d801107860ee48bb81cb175a2abc6068c57167a1b2c22441cba5fe01bc06c811b00220f0c1cf9177023204fc5958a6116d223fc581413f80220e7c13383892492238c09f8a79153e1cb431f413f80220e7c1338389105e1fec1e1916303e600fc09f967303f62e4a01fc6b50c8600fc901413face62f9208dc01107860ee48bb824b1ad6310c66b8ae903fa2de206cd2ff017a150c00883c307720e7c8bb806f01b21e245a28b0b14d22dc45b3811901cb09ac19540d98f1201bc2a1801107860ee48bb803701b2331c55a84e5130d03661cf811904ce0e244178831109e1e742fb931715ad00de01b8cce817b4bfc2a1801107860ee41cf91770b564dbc03780890f1220540e5945f105e20c442780bd006f00dc57040bd8b5a17dc56b4089811216c42da8b5c81132dc42d68b668003003400883c3004a03f432f92ff22ee022400080d9050645dc00883c3004a003404480bd01b31ad4ada874f004e1c44a4a852a817b00048bb92ff002202249ff83d90786009407e8543296224b405e876d0d061a2ca5282d905ae06bc0db84551c82249c0138122817b009400680fb29624bfc00883c3004a03f4000806f06a645dc04493ff07b20ee432f81ed073e0454a718123004e390416a81b701920f4c4a486ff1222342a000c0bd002202241ec800d0786009407e92ff0a860ee48bb88c70a4e03ec3b5949529c6009c72095b528d6000416a80e5287a04fa000c00d00220f0c01280fd25fe45dc00086eb2879000632f917700220f0c97f802501fa02f400688c70a4e1dac07d8089292a009cada81e728d639042a180292aa60084a71874f0e1e4ffc1ec811b03fe4ba4252825309ca43e484e824721f2437c89790c51fc244a406c834d0001094e366913283cf150c008839f22ee1e2408785ff0d9610f209fc2d5019211540f38320821f00441e183b9073e45dc6088b4519b6594c5d940bd801a009405e80fb918e14aa05ed2ff00220f0c01280fd027e02240068543077245dca7181590246009c2898e41017a5c8407e891f0246144c013865f0eba4cac39385270b021dacada810e817b45dc97f801127fe0f6400683c3004a03f41dc82c10a4e1dacada946b03ba50f416a81b701920f4c1b088ea8113003400883c3004a03f42a183b922ee0f9412e874f0e2214ac29394e30ed6022432195b50356008c013807102f601ac1784089a9c6097433794b101f60d9c035c1c1038a03242f4400d80220f0c01280fd0cbe4bfc1dc91770eba0e041c1837107aa0f5c3a4800d0a5620f40d593392656190c00d80210d2e1a342eb9729015a4bdc16b874329960a0c48f847e801b1d2400883d706e20e0c1c083c3004a03f42a183b922ee1d7438e87190a26143c50a932b0a5e1dac006934b2b6a007401187832a5e01ac8d6842480d700441dc83c3004a0e0c3a4875d0e324cac297876b22ee0034ada80232a5e4bfc9b283710a261c7450a850f0a020f5c07e865f0a8601ac0f692f70efe1b0c36f85ab038202c404482f705f20e2c2c18bfe81132ac447888ef1296094c17a8c0c80d700441dc83c3004a0e0c3a4875d0e324cac297876b22ee0034ada80232a5e190ca4c871d0a864d2c97f936507e218b42c083710a262854287850107ae0d9407e865f00d64bdc3bf86c30dbe16ac0e080b101122ac4089894b017a2cf45578ca9195a332205ec0bd04a632944948ca284a74c4c43a885b112a4b6c95f8ba8817b329c65e95fb1965022697f8011078603f427a8543073e45dc3ad808908fa02f44808267029209e41298bdf17a61aec5e34279991231ec35d8c7084a70f2c168967315b9052600883c3182a2ee463183cb018502f60b280bd08be4aec43a885b023f138425940bd959629cc1688a98811302242c284f706c50226044902d0c124012044c6071ffe3eec1fc900080d700441dc83c3004a0e0c3a4875d0e324cac297876b22ee0034ada80232a5e4d2c00e878306e2144c1c0871d142a143c1eb80fd0a861092023c4e519590036012838300220f0c3a4875d0e324cac29785810a1e14041ea837101fa4bfc2a183b922ee003413e924f008e01ac05e85e7011225145888b17161e2c7c41b88b28113187c2a1801107860ee41cf917701121c9408f8b3d1676094c590411f8292233408f414996f22dc4599822516cd047e08f88b314ae5174189411f96022ca41358312817b197c1b8806b06ca150c00883c307720e7c8bb811f1012)) (q (ReplayFast.packedGroup 6 0xf5c08594a52bd1039606486e3230a46b4008800101b21d341c0933a80df003401b80e50b5646b48c2803f01921b8c97f8011078645dc39387370002036416d93c305aa1a6c057949900de4274778828921bd01be97f806f00220ee41cf9177021e046c08c86c7127a1de48b3959a82332ac43789232821f139403740e581921b8c2a18011099e48c434d84c505b646fc06cc3d50ea500de01b800d235a0b0497f854300220f0c1dc839f22ee13d405e80c3022617a4037845504ce395c3ea945f105e139469686c7087500de00691ad05824bfc2a18011073e45dc25284f5006e099c05e80c30bd201bc22a8e5709b61acc9f1811a81874bfc00883c322ee167c9b791ef0a1e45a40a4934f126256c40b781bd0e6e23ec0a894a50f064b3c3a940bda5fe02f42cf936f22d244c4ad881b1037606f4778906b1fc23d0c30081990282190201bd2ff094a13d48d6854300220f0c1dc9177022600dc5588737029202f62f48455226500de252811309ea00dc66b8cbf049624cc9fd8ff72d3500de4a88645094a10442d99129226610d421985e9005214442cf8150801b4bfc2a1801107720e7c8bb812f001a043c27a80d9006e044c5588e4d1ca2030c07280bd175629bc8a48ba881cb2cdc59c87890f7e2d142b48b3a817b039405e40c380220f0c1dc80c3180d039613186d10d661164b22915b1092215c8c0930d155502f66518aa904a6314201bc12f001a036497f810f09ea00441e18037017a03944be81191512172c5fc4119a8be20bc40281191596582454c411985ee59ca072c267073e2ed45398b8d0b2207f4a2f84e522622f2c417876b069d02f627a854300220f0c05e80e50232030c5c541198d9e1884133875b0d661164aeb87ab105e492ca2f930d171d039627a80bd04ce1d6c0728a7d0d66116426d918112ca39348c840d98e6e493c0a480d8817b099c3ad801107860e7c36b80bd01ca1acc22c84db1c9a221cb2c882f1092517c95691811505039600883c30186306c3c4924f183d02f62a1801107860e7c05e80c305be2fda05ec6210dae099c3ad86b308b2575c3d5882f2496517c956930d17f500de3ad92ff021e13d4006812f0a8600441e1839f22ee01cc01b80e5017a116408c826b117e20bc35295f48233136c5298aff0b221efc898859f160102f60879177017a2bf2087c00d025e4ccc8c280d8817b4bfc0068073006e1914097854300220e7c8bb86d104d602f45938b250d4a0a0c8c28b28817b00441cf800d22ee0f0c97f8073006e039445f924911c620bc44a812f05a21cc495f83650cbe1d3439a80bd01b218fc8c28b5a81cb18843ad8af514aa2c3436592ad04d6087c352873108f612b458b9185162501ce00883c312e900de97f8073094a13d43ad800d025e150c008839f22ee116426d80371c9a2bfc59386cb255a09ac35291f480e70034097917700e60364927933316ad01ce8bb918502921cdc5ab4037801a04bc97f801107860ee41cf9177094a16cc26d84f5226600dc0e5859f22d244c40d8860120d500de39a955d25ee493c17d8b0714ca2db412280e4801b04bc97f854300220f0c1dc9177006e0d4c039800d119901ce2bc8b390e6a5574927933316762ac43df8b36806f00441dc8073006e167c9b785df02924d3c39b810e806f01cc09792ff0a8600441e183b9006e329c5d38c07194a313c55389470b0e493c9998ab11946087c9484037806e003639a874f001a1d2a01bc07325fe00441e183b90c2200fc2148011077245dc01b8bb3156a336c3ac845b0d96569a087cab1085200441dc8cdb0cc2043a01fc54300220f0c1dc91770d6a4d9401f80010c7a10143a5875307020e0c1eb820d003a008c013878302f604b42124073825e4bfc2a1801107860ee41cf917704ce0464999918500e617fc1e783cb006e301455288b5190901ce00883c3077201ca08cc12f25fe150c00883c3077204649b791ef0bbe45a42d586830d0a05bc09f82790afa2e641e68bc284f3099c3ad8279082e0f345f88bdb0d762f4213cc75b079e0f2c64f8c850d7631e20a8c079024614a20a4c59f26ce00943a5413f8e6e09f44628905061a10b40f7865c8233099c2a1801107720e7c8bb813f023205249278037079e17fa0a4c75b02920f2c63d96ef04f105265e98bc5178e1aec5ef41198d66099c2a18011073e04640a4815105f20a5c5eb8a750c421b1447c429788b61d6c98b832b10ea29f4afa8a7282a32e6c5d087bf173905263598267079e0f2c0a492f70d860a0c640815115350a0e98b8875054e1884384832b1541052664f8c850f7e31e208cc54300220f0c1cf9177249e115408c85ff079e0f2c552832b190904fe00883c307720e7c0a4813f249e01ce2be80730dfe2f0a09fc267027e2efc5c58bb514e2188417b845f02ca1a9c36294f0827f0f2c62f8c69152e2fdc22f81650d4e0bdcad5412fa5fe150c00883b9073e45dc097891f0e6a557497b877f249e4ccc34186c30b561db42c0813f048e0a5c16b82830abd0b5e63e83cb17a90a5e5ee83cb190d0a0e133845b0a06158c43a843b0c421c242b28ae4848f2abc6648cbf1952044c4c3413f8a7a2cf2097d2ff0a8600441dc9177025e046c39a955d0efe493c99985ab027e2da45ba8b5316962c0c5af8b3d0eb209ac35d413fa666493c39a955d0022) (ReplayFast.packedGroup 6 0x2de41718be881bf037c3e18a2c89af479c3f39144899f0a0c190c78b0f122bca141cae901131e14573400d801a02245bc41a1a0d2420c0d08f7683db07b42de8ac70b7e2b420f6cad715c216e4567419ba9c60db4080418f9a0a33e42dd8cf0830f164c2c38be083030604574832115ad06060f68321050505360a681812012066c81a41818302063c841414da0d240840c19126828705340c381431eea06047b041438286063c7a84187829a135c0c98186829b05347b581431f39053626b906702fa407a0a0c14d02823f6a01bc4cf006e40240c48f76806f00dc0ca8f62899f40d47dc817d210512f606880d71d01068e25e84cf034513564299544854717a48a984f4833f0a8c26a853d1d42067c7a8453d831a06247444535809a07bc12943d393820f2413f83d284130824a23403180622092288c10302f513fe1bd83e6840b081432144f799aa0e8c62044db8d461a9456044c59a66117c6b0449f893e05fc0be8e8e886b10d47ae84c5200510d621a84c502fe3a5221ac4351ee105260a4869c861305c4184802c89af06840a181891ff5135646182a30306066474344d18d7e0aea196c2730571038619680e0895b0dec19e44ab887a11240d1cebd0346418a21ec449087a419a253c4a70955126e25382a288ef1c8c99343158b8e46c2151c2a3062910de21b849b095a438a0a1c1950336060c7ac40078286001a224c44908ee3bac0bf901e889306040cd8448899f066c0cc8ee6898b05f40c88eaa84a7119c12980aa897b41ec88f81971e0512ae25587b515b112be0b98304895b0b2485944a78f4a28142ca858d19f1061e0c39006867f270419f4101820259e2154d4970059001e1a68006854f087c1ab429985520a62151c8c31ec205fc74c4297854e0a5c1518f4b1ea1127e75281911ead11fe1d183b118b511f695b8d831b6635f40be8d8088ef06640c18ea68893065c757443d9d82062c803443b951a2b9c1d28aae886f12f424d42bd88ca56ba052c0a3014a558a155c6850d2e0af214dc29b05561a72157c43b055e10dc74481a31ee910ee21d81970326066c74c443babb206540cc8e90886f068423b8ec0855f3ae423b8f6a82ab055427284e1156d0a7614e82ae886b061475e442b811654ba214c6bf093d109613394f0882f187c3108d7487f31b1cb9643f1a26a442c1a58ff087a70c2c01643c39926138463b43b984d6208a158cfd521e60d4485b429f85620a7a055c0ab00590e3635186a7169d0e2e1c590f91fc20d34862438b87163f5c1a48fce87170d2c1a890b886c70d2c1a890bc86c31a2cb7441cf810e073a1a7c629255d0cb606e834e81c30d3c070832c86b70134127807c86a717e426842d785ae153a06fc7890f89036e236918c81ab037c1a980db01aa39ea1a9cebd019e3c8206fc0d701be0344741434fa81a3c7479b405b88a20fb402d8665085d0cbe36e960c865b034c79040cd8c0a033209dc15706b604ea0e7c0b70f5e073a125c0e904950cae084813a825303fc09443218b6a16b457043139106205217dc3770c69010602280411e350b6682e824120950b5e0dd8548854f0a5c0cb88c08547061c0c58e88852f4acc1514007858a001a14acd29196a2f241688c72851314d42538d14850716c4568427980022aca129c3fd0059092e22784fe848f04ec0e04245865a2502112c17b2df200b2106c32f238907fe281880b2d8507f623391c883d7185430981cb82ba03cc3a1414983d6083209fc44510cd04be38e8526825b18ec93195048237013c2268864823303d422984f8821f1b7480a407780ee59a2085c4dd195903f637196d681f3059433b40e584ce0bdc35681fb126a24449f39187111a0e3c3ff81850529030e37184ae817b02fc4f7407b879659ca039cf5b1ffa0644754406fab065bca012c0230dd100460f78236800300441e192ff00024c242d180fd004a51943a9852907ae4ce430d8029299100fe8e28528806f060c0be8fb880034f74000400d8ee602240ff4001a5fe150c00883c307720e7c8bb800d058246b401b8073007e01bc03d800108aa02f406180e50f12091a072c3cd12be1b4c4a140c388aa030c38186f90e021c14072826701f234fc3998c8c81f315945748aa5044a2b5a072c113199e32b455a40c388aa17a40618113048e333c6088cc719b623b473684d48187036406189631a4a357c6ac918108b2595206cc2f705f23012061c26701b2039426e86c901862622072cd1d159e0cac69640d98b3235aa061c45b04ce1d6c359861f0e4a23e44819284817b150c00883c3017a33dc6768c6d0aa2307c6858cfd0a061b2435387330eb6099c17c861f0e4a117c94240bd80220f0c1dc86ff180e0f345fb407b80e600348d692ff002213d437180c901ca1cdc03d4073801a4bfc8c284f5018501be01b801107864bfc1a9800d235a150c1dc9177007e179c30f807316f22c7c5998b6700de2dc2039c0730c3e0f345958b27161a2ca4395824509a901ce30f8b3d161e2c8459c8b3b00df09143928224806f00348d682c125fe150c8bb803700e6000427a80f90179000600691ad0022461437180c901ca1cdc00080d913164cea01bc00d235a4bfc0088037230a1b8c06480e50e6e01bc03dc00101b24cec9e1807b09fd039606486e3230a00441e183b90eba0394313874f07aa))) (q (q (ReplayFast.packedGroup 6 0xbb63d583b107662c6211dc429025f04bc1d983ab167904be5bb83a719a9045e0de81bb033601ac0978161068a045c3b185fd292e4de442081710bd200b423684a5053e08ec1f182ed04660b748608fdf06a2073a16ec2dd07420f4433b8ae8874329e41d88b928477129489b906f1fca3d1c068814f03ae1f643ee87af10d2550c05c85571dea44ac2638427053608ec21b42dd953e0ec45ff429f9aae35146b88c9317ce04c61e8894e822f066c035812f068a247c89b906f1fca3d1c88a80d1029e04fc0eb87d90fba1ebc43485572256045c2f4931f26cd045e72a84a50bba130c2639543016e5b641918ef500fe00b42a8829f022d04be0dd93db2ae60d1c0b082dd0bd205bc09f912320ce3f7c7a0814f01a2075c3ec87dd0f7a21a4a8885571f3a4464091931f0c6604bc098413f887604fc27b42ddaae60d1c25285dd2d22073c09f83a917cd073e8919067029e419c7ef8f4101a20b740eb413f88760eac1d88c0c8113448c833814f20ce3d040688088822313042649131204e44dc7f2912b019714e409f4089a03e3d040e7906680d7066c08880cb094e02243d4811307420a0c0a1810100d6247c25643a1a7b60e84141814329c607043bd844908e912e61e78a788113044c2f4917f2d224f7448f8089095b1e14255cd571a8a3354649816519dd044e3238d70819704440cd80cb12e2454c3a4941305060a8c2558449022611d41d583a716ed11d675c818d1ff5032e088857b095a454c38281010972551423a869b0d120aec17382ef019512e6080953f038112b60888473aa8a11d423983052809081636d90151ad1057e35c8204822304442fe817102da12e4253411182be04440cd855507c64ec42564555a7621942256c4a72db215548b584e7055e14bc5738ae915a629845578a8d15b22b8c1fa85030e561c8c355442995ce55bc53042bd87c20db48e2870482bf044421484ad0bd206ec25382bd08020f8c4c083790242057a19fc103067d12b62ba8429022214a49b381210f0226041fd817313ce270410184ac8f0359b415a4429822219442f484a7057a11942148407097e4724b6c941101261e8ca978528875333546208d7105ee0f3c1d4411181161e042a884a70972044429447818f621e02241c4831a091ec6328857501160f8c07682ed13ee02a21d7ca8d075e29823d5cb7715ce0eb462047a58e76559233bc3b11885194638284e7a38a0f821d4cd570cee35121d0c3a907420ebc94643a9988230341d48b1887432ddc1d08cd483371dc432883e10336139c0a184ce8ca307442738651038217a4260837e89cf139c0dd81d08cbb040c04595cf0dfe05ec4bb93d889cf1974273425582420952291c2bd210a0bb4291840713ee08423d1c1030971197632e83e08aa3040c045817b0972040cad8941926f25b2225cc17b292e1a7c4bb825307fa0e5425c836089cf074432885e9037a12943d187a508f2139c157855089cf19442f487a506fe573c27584e70f06057a3d2c7a5055e133a3d2c6ff06fd1e8e32885e906fe129c37583e08f0356441f1469fa92e2104016415f87ba057c4c0415782ae0dc419545518aa2181c7834255936601f412a869e8eeb1dac3a5476d81ae0344742476b8e22149a3a6c3cf252d1d262879153011d1cf65598a910742299a328c7710ca11bae27584e70f0519761bd91c48ca317f41f0837b0ca106860d081931f711946375865d0ca11bae3c4878b0dd51c9e35186a714cd0dce07a958905e2584412783728e1711a423784f48e1338ec60883ab189911fe23f8bf48e0b143c29446ff81de506216ec2dd0fb11be676e8e9f069a3b42375ce3b18991ba69d2871322dd1b9e71d8a928d9b113c22583f28d7b0ecc58746b587520ebc54246b39dd6223c7a046ad8e561cb463e46ab8c3e1d6c17b92c922bd19d68918ee920ca120488e45fd82ea25c22f6c75b0fa10dfe2fe914083a317b433a4141828207447e1437d86fe0df234fd611067919d633a85f10bf241fa336c6010bf641b22fec5fd0c0217ec83c45ed8bda19b2340c15128f6102233ad1470c0e420a336c5fb0c02420232ec5fb0c024192328d1230c0e419a323cd590b1a2ba2322d4a719ad14ce34b871b0a660e72321cbf324da3382051c0a304a51906682858b1ab118f6682809b16f118b63168f771d860614804463ba1da433c16191328c6b3c147d98185206115f65e1857d196118b63168f6302fe3a6a316c19102fa3ac2198d62918810cb61868331065918461b282d08c1302fc9e6437d86fa01f2302d1670c7d124693c83cf2d3e49244718487092218fa2fbc0c10f0516f62fb85bd09c233b22ffc5ff0f161e2469b45ff9a5a1e1469545f789ca16f2198c331003117062fc81d70fc217022c1c5830f121e2c68840178796005a29ec1830a790c260b683088ae71d64b0f40cd829e033206cc0d911d9025604a857280af08fc02b412d84b204b2104c66d041117ce2ef95d08bcf1cdc4cc45d784e2574a2e5c6cf0be5151e06b8546864b1c8c19245c58ec626e22decd2d09ba34122dac7b11ab116c62d88789107516c692c8ca0803b267c00e95b48b3f0724ae08109005916662c28be70f0a2fa22c2c7890f162fca2c1cd030f0a34122bcc001099d159604386748abf0d2c1a48fd08aa33c8ca0b8ec08a9335b42c68d548a87) (ReplayFast.packedGroup 6 0x44cc37a90e481a316643c285b119ae35bc00b8c42819708a416a40ab88da02aa05cce0f1add02963c287cf0b61028e2ff92110b05027e72986f51c41024e6ac816519ad02469f68303011b26ac1ce40818e361c64040408780f201c427e406b80d60d4c006406b86a642042fa907880cf11442ad402f81ea50f2006c6030be241f2004c1b3000b1dc4004819b00d600bc048808700ce525c22a817102da1a7c236808d0126027c08096410392028c0b8869f02da525c002897704a60ff41ca830106c1001608081810f5a05840c78005001a04c4afb400587d206049bc8313238a0d9c1d88141101a4944891911f000a4462051c65d236650641fe80a481270024035802f00ce525c22a819b012205b423681810f5a021cab992292ad6024c006868b07663bac04d818f2bc20f8c3758372811b060404682ae813f01c419583c6812755cc347877b2b9e134a046c52f24560ff49bf808c812325c491381c5030204040a140678bfa01aa017c06b0012066c0178971029a4b8c574814d15a62b9c4b88ad9073229fc36a9227153e0f44395877911b621c497e8abd0a062694033808f82020712033d43327424df4571892b151900be0358009033605840439127005e019c047931526f204c4914809313564e3434f408f8206020c13a9315292e119c048808b0cba028c01683ed0149019e73c8e77224e05847dc81a122e22b9c5748ad3151a020c3958723062209d4b098ad90a064d1c453402fa24e058403385fd26f200bc0984067a106449c047836700e250640338f0a811f449c04195731f7206845738a8d062e0c7488890af04ae525c89d821105ba1ae4326408780d6021c0479497013e040c0b880b792ce4e34016409f8a5e4e248ba85290802101c1bb83791356259c107898101161342047c08700d6139c04740918d7e48eca08408f8a5e0ff40b8869e810f01ac00484a702f205dc28d82a881071eac17683ae80d700240cd806b010654f422a86450f5a06041d581c70192023c043901f02ca35641e79114803b101c35b801c8107066c0358009029a0a0a035c08300d6027c189819b0c8a06043d683ab08aa129419180872246419c0a7837b01220cfc0bd409180fe022c0488f410eda02dc93a81d6813f066c03580830c8a06043d683ab02c20bdc04f800d04ce1ac41c7924911aa4d543c28112813f066c03580830c8a0bdc0c087ad075611540b09691010e023c135838f249223541df408f83ce2fa2043c1810f5a16342da408380d600240cd8087061e023c11d9127224a41a404184a7029e074c23c87db24d61ee408e8f9f020605ec095807f011612f404f8eec811f021c0358009011e449c05c84a6811f021c03580090336023c05cc37b0d7e0c8cb6c80b9020605ec233808b2b8e128413b844f01ea095205cd22b22dd023e2538283210606840cb81032bda3c2a043c06b25c60584004819b027e449c7238113010e020c5738ad3155e298456c8a8d0a061cac13382f70e46590a041d069224e06540418f9f0113022c2884087827e449c2538e492db21afc044852f286614a404384072bd210ac1c082110079022635f96d902060d9c0bd958b00e2024c04588290a460aea043d6d90a5e50cc29487512bd210aca95803c8107449c83481991dd901ae0cd806b047600242879183262a1fcc047870b0cea020c9b38283263e068c1449061223206647724083a24e41a47768481224101ae0b980090a3a09cc035820323064c54344951c80d7002428e816f0a364c54287868126cd019e0cb828280131dc400440518bda21cc2b54009833601ac05c8051001225c41cc92270bd2129466980670ef606fc088843d15d229e41e88a9e80cf0704080814315ce0ebc04440098476407c8919067029e00243bd843d1dd62ba455780d7010607643ec87c900ce17a40df80c909720442033d01f0ac206fc0b580ff1fbd002611d90672246053c80f8f41010e03440eb87d90f5e502c45e84a5058217a40338227222a247ca93813506da002486081e909a9019e2b0901f20ce3d04068814f03ae1f643e48fdf0aca1d2421e4051817201ac0cd917f039e01442f481bf2d2213242608111123e4f6c09f901f22463f7c88c80cb223d014605c917f039e06fc0cd806b017245fc0e785dd0ec20a140288117027e407c89190671fbe44540a78107123e3bac16082e72a7e436c23482d301ba019c11f90c0822f066c03580b922fe073c2ee93af1ce610f408b4051868e4f6c09f901f20ce3f7c0288eeb275e39ca0e7c0b900d6066c0e78227061e08cc2f4969127b6040448f81431e8e41bc8138fa701a2337a119c19b00d602e40e782270bba08ca113d4e3027e050c7ce901f2246419c7a0911515d22abc0a583cf044d08ce0cd847302020d140a18116839f02e40e0411795d22b4c5648a9f14f2014c9dc8ae4817306f408b816100d6066c0dd82bd0bfa525c2f484a50f4a04c489190671fbe3d0488a81cf029e03441a8834b03ae430487a87d904a21ebc11982c1017104c61d082ed27320a7c1d98b6916be2de4595813116050e865738ae915a62b6454f83af273204c453c42bd837608ec89190671fbe3d0488a814f01a2075c3ec87dd0f5e21a42ab9119057a247c16080b90d661294ad895912b9e4c7c1b08f8d05b50af611d81bb068e073c25282bd0bd1)) (q (ReplayFast.packedGroup 6 0x140c62187232dee4c9c46888c908aa213c3fd886f02ee582cb3b92d1051e3d543788be902c207ec78694030aee09fc6b586651c8104466b885030d4a55cc1db9379192a310c39988390762391207fc4a302ea34146b88483282634b48cb8b79240a213c468939f006e310a05ec45f23ee5b0a05bc6211071025e39184128123101cada40138002004a041c30313be024439d92c6806f0bf49ec80368027003c0918013006f0bf41bd8753076a4e6419e93b507be09640ee82f0802704c40078123010602f49ee80ff04f61ab43ab80df0b6216d43c285bb0a0631045bb82f50d4e0444009959d042e52648b58d690c3e07ec392892b108e48f44488737241e35b2009cc410a06016400987630bd234ac22f81410ac615ac2c0816104fe4fd401b8467016e1c4c91591b7012d050643a8873112a12646b4931126e2197cb23411196ee31042da8083094e16a42c187bb195a026c43a88732c721bd441a87fb24023d541ea828f1b3a3b7c18d88ba81ff03fc36386ad0b3216d43c285bb16ee1de40a086a704c6237c2f48d2b1cae200205ec00f02ea454c28781230ec6060c2d593dd0222004c02c963307321c4c3a7874b07064ce41eb810d0a56599405e81c0830705d48a7846a8247003c9bc800f2ae6003c8bf83b702da4f6438e81830a52048c99c81db07c1060e00793d90e3a45fc0b083b7030609d42c085a90326063c09841938d7e0b9c1a282b7057606bca4491bb07b9063e36380ff0ab216d20c1d197001d05ae61f91591849053620885ca826b158c0c1856a825f07cc8b541078eb65aa206ec1652ba903462819686801f000400740b98ec2143c8a9859d271a12bc38f40a798fa2f5495f8d4281031c3c04040a397fe2e4c1688c3e813f1d14313940506b21d42049c3f50fdd003e00785ab0126351c66b8d710eb61a8c1d5809f1ade4f7464a80a318864e941bd80d10e221d4c32f80a70bd217fc20891591122225c052924b1ad614dc9928d04814f16ac2ee969102d5029639088810f3218c4b958768814735bc39786211ae216ac0c785dd0a1e17fc20880a3264a064c2c140a38e4635bc35180b91ad6456444888810f3218c4b959354813f024c39b824326c632549dc8c430e6e086c6a38d6b0c3e09f40c7874f0ec2143c1c1834f265614a4295859d0811024e007809f27ba05342d586c70f0a16c405281350ef2351466a8d6d09562ddc46f88db0bba22548b285ff22b210440499583027e47ca04fc00f277204fc9dc85ab0d8e1e146a28cd518821cac0a18be70dba090c052813509562ddc2ee91c105ce17fc2c19639279a116440840938cbe198444c400f813e4f7406e8d4719ae35c46b783ab001e0dec3a9865f01a2028c0498d2d2d22029c0b5409388224564448889710e2492c29b8d05262a16d404995d481471b143108cd7192a0be46b886a30756351c39980a32d22029c5bc809304ce10944428457105e4b84b5140a39ae21a8c6a385ff08aa456498a88910b06120c2de884b0f32116424280a3126e0fd43f5863c81a335bc64a891f020e2fa2007c09f01ba35bc3108d7119ae0eac3ad93dd192a351c3998c4301a204bc0c79315014e003c2c185ff12ae064eb7b91eb2b062342007cd47192a18840c780a7001d063e6b886a30e6616d408985031071003e3108d710d461d6c6a387331456289c2ff8455262a160c24185bd2dee116441c88d1119255e42828507109e2254137826d001e12148ac9217107e110c1fb412f9ae2310c39193dd01a2335c64a82f91ade351c0c785ff082204bc88b912d079210cc173844d0896135a097c455025e4c5432f86f10de613d43a990df07aa444a0c7cc9505f235c4b4880a716f2044c124412f9ae2351c2ff845522b24c544488483279d037604f93dd01ba0dec9d287130f0a33546498d6d014a063c1cf812f07be4ca417082e71ad20ee45f3418f813e4f7406e8785014a12ac0c78d6d19262f9c083c92f020e087c1e090be81bb1ab409f87851a8a335436380a5095603740c7c0a7262a4b5c27a9639226503766b68c9317ce0cc4135821f092220bc44a835681870e041b880c901860f6c06940a781924c54a0988f72c0205bc406844b2b0e029a04fc737013e0cbc9fe80dd01cf09f43c140dd83ba02fc06940c1a63e527a04fc2430e6e247c3a780df07061cdc9d2862704fa1d2c3c1866503ba034c06080e701d2037404f84552656143c98a88770a5504ae24f812a8303355c2dc8d2a82d705ac5bc41798e8a1b6c38f84cd084e0c120bbc2e12402150a0b5cd711ab2044c2818d5919ae024c9b496fc82af1e744698936829b1cac3948d42826b1e1466a80a50b625a5c09a4143879e181445f414182621b1c3ab872b0f0a355c6498be718822ddc28183d105ea098c171813523c6237410b821f093208146b641118d8e16640a1813502820f44088414391be1fec3c28d03188259dc5bb41418d8e03fc3bc41358ef21cb42d841318f0a3512039c0730afe3aec0be8e9282573da475b81851ff1045e7828fb3032241f2047c11712d500de22a808f006d047628e91830d3607c208bc19d1d86064c74d41118e5631f2083c5990b62041c66a8d6d05be2dda083c5990b621e1466b8d6f0a8610c207fc59907a216c2069c1c702ae0722046c71d0119001e069800681eb0b1c16490b481bb) (ReplayFast.packedGroup 6 0x4c00783f9007232ec55880bd02ae333a05ec4110e5e18843518755017900e61fc884d007204c40bb40bd8b1a02f2098c3ab0d464f740c0837b274a1d4c46387130cbe4564448887122ca1fdc05280dd1abe2864098866b255a2f8c960820b05c2264c5b8812104ce1fc4148418188221cbc31086a30eaa03640c0818518765ce405ec5b92dc602f4ac18874830b1cbc31083ab0d461d5439180e501262244440879911724d54b7b85010b0233f429383f5080e513c6af40938d46485c8ac8d5f0cbe4c443a5875319fa1c441b285952dee0c944688115109e024c2954181991a3014281858d0b721c8c0ea935482ef0eac35183f92b7e358c2c6816508be5b8c8d488750f3a4f7442288d3193e2e0c49b9355255a35d4625820b17e100e635183f91a6a349431083ab27ba31e40728c2b06f61d4c463865f02ee00e45e8417793d24b0417482e705d62d6c47c8ced0b4227da0abc5c90b2e4c548ca936702ae184a0b5c17f030a36d20abc1df064d04be3c28013001e04bc65c8ab1109a333422f84110b7e1cac3ab81e127ba316c0ab8c0f06f64ec41e08b430d4e1d4cb79865f2b06172c43a84d902ed055e17a845f0a0610442df872b0eae055cadc872519b205ac8ac85cb112213644388177adce186a0b5c45f0a06104432f86ed26225bcc657958310ea18da0abc503082226d4395968109f64c642c0858b07060e0430d89cb195d04be1fc884d03c204bc1cf83a302864ec461c8c0324f204fa0a1c1e1233d04be92a814302ae104409793dd1916117c06e887510b62254a4041578e56358406e917d0f3a2fbc47080512d020f3464e41438e56348c8be8bcf00a231dc17c813f879a03e2097c4110b7e1cac1e6968111be236cac1916523e50466426800e80a31cec0f0919f25420b9c9d283c88027003c00980150232331c69f8d510756163439b8051119224dc9b18d4a80a3347422f816510de159c2d5805103c25b6a08cc7851a7a495468d86d3198a4f7464183cd0e5a1de446d91652e1e4ee461840c18cca03049b040138026003a00ac737002a08c428786912c1a170a00ad6bf0b2e08c40b78705002a47142e340dd8b720372072c7330a0616340b281108067538c43e40158a1e165c0a8945726cd004e39b93a5002a00cc39983470e6e07843a7827d0b4a1d2c1b2838307024b8c32f866501ca036469b8ce11aee31346b2845f0b721c9471d850302ca004a072c73324aa03944da8cb919b2303c666807d05ea140c48d892b1686236c4c0810724f65a0a072c73305f20f3407c8c3907461cdc6ae8c39142203940a1807d16de2f844c08106802b1cdc9d280150065044e1f281190ea501460f086190e6e09f43a784f901d2034a00ac73703c21d3c13e85a50e960e0c32f86650f0a014437e87070a06044c61d8ccf1abe286469286a901ca1e0c5b88981020e2f8c8ed813f0029041e36e860880a30d1c06c8733020e304466d8051199d041e39983ab02ae16340b2812f0e46044408386730b6d04be6158c470b721c8409741579876357c50c85ed0c3e1aa446788392dee04fe2c0891919f9014630f86a90b1a20e2019c73700664e9439b81e127ba169462d8c771942300c3a58c8b0b7e1cac332850308be05940288c9880674ee4019413183c24f742d28785191900ce39b81e127ba1694019874b0cca1e146468c79193616340ab96e2825f075449b411387620eac6054033875611fa007c00f2666028c569800f02264554564924f15ca10443978ae70d9217cc56c85030be62b643ac91ad0066029c53c8a8d153e087c27741138002028c089800f15ca46b453c8aaf27ba49349d48a9f06ca04fc16840a38002028a091c6b70121029e9ab87a503761d02051c0a3001e4f740538c93022635b409180331881048e0078735244634ac6a286c90be6355c09782f51a56104422f87330eb2140c39a91ad25ee2f9c348874b043e197c8fc94a90b96224439284d92c7221c46b492bb0b024c82053d3dd014e028a089d24f001d029e3518755001e1cd491185f30ebe46b49ab92f7006616ac34686d9249a1d2c1c1865f2656029c2c087650b1a15242948c35190e14041098bdc814f044c0918c2f014e51fc9aa4123824621d43ce889511a64d540b541238a06158cb61867b184a050463941139a7230d468f8d552e764d5207fc6230a0a22ea051c00f2752044c00787350e961d3c32f836527ba003c09f8735234e4ccc07f9357249e16ac14a812301461c8c0988cbf175a315c6648ab10a06084a098c6a3026205942c6845f23ca4d52098cbdd190e005c6aa412f83023512051c0a31819048e66a8be71ada0b4464941138ad2003a07fc7550eb63352007c001001d004e083856a801f0a0c009800f0946003c01b80131ae2048c5bc86b101fe351c0078c43289a3564089850326aa232443796c31a5a04c409782610cfa482c64a81418e6620e2098c1131ab235c45bc86b126aa232443796c31a5a05842db867f025f35c45bc86b102264d5446887fb076605dc97293a7025e35aa091c013001e048c9bc8c428247003c0099197022645fc6a38d591ae2058428187230eaa55cc9ec8c9505e61ccc08886710ce65482088c72307621da441c88c90cf6571207fc013001e128c0078037001e004c6a380ff1ab219042d48d05022235c45bc83b30c7a)))) (q (q (q (ReplayFast.packedGroup 6 0x140c9cf88cf18564f7463c873305ea4e7424c8d351a62154c329810e81530784ac9403d8026003c0ce80690026003c3c2858d007a30cc1d887230d461da446887fb17b62804619821b0ac2007c5b39677068600ec67b81f322d6352a00fc1e1076e007c2f3949710821b940fe403d83c216343ac85610a0602a422f96e310ea1e7444a88d303422e5c351803d163e25e4ab985e7033630120d0c8d3077d02a661586a326aa234446787fb18561c8c4f480a927ba31e417a939d033234d2054cbd11856007c676967716b500f6b8686fb24d1007e0f083b722fe4f64a4b83e107c605c4389871d041a096c1c182ef015214ac3a5952b07de114402f803d1056007a034c013001e01a40d193990346224c6b28d3d1a464b8c5f082fd142207849b983b527b24f7c9da826105020bec1f18b6f19160de476783d1034233ec4e585a12881068604d81a08347224c6b28a1103c2068c9ee81b3038716840cc861b09e613c43c183e50ea6231c17493230cdd06ce92a8d3d03c2564c5b78cfb191601646918c3905ea1cac26e845918720eb40d98d610822172c29b865f10ae1d4c3a5884b267248142c0943283671cdc3a7874b06ca197c33288091ab9068e4498be11a46359469e93dd1916014c6b081a3142206620d1cd2319f62f8461c8d6514224f7464583d100a65a046b088df0ff6068cb3b8b6e834707842f341a18da65a046c8948680d301a4009800f033b07849d94093ae220bc2034c013001e1e144498d25033a078461d83b1143234fc2d093dd191a0bd436486a30332358c30d809309b213cc27891fd0f0622b4960875305c201a20cec1e1112634fc6928c3b19fa068467e96f711a2213c2ca81e117c6564c0ce41a198761654b7b88d10342323444a884f1a4a14b46b18a190bce06720d0c84f1a4a55cc0ced20516e1066e2968c4a83331cdc2d0827d12321d3a0cbc5a122d6101c29d4195989a0eb45c2419398520eb45ac418f868600ec0f9916b1aed06261d983b1162d061605680af0ef60084b8c8071048d055e61883ad16c9042636e82da817b1a9c17182630525004e000801280a359dc90a92048027003c00985d100a202f4009800f19c2055c82a8caf198a174c0f096912d1a2d0cb20810922da26d466696d90a0616ec23696311959055e02880bd001e004c6708bb10ba607840ab8617195d055e66280dd156245b466685bb0a0618dc3ce88e1090e0f449ee8c5a817b003c05e85d1002504fe0f08618817b003c0098051017904d69338642825f0e8c1d38b1c82331b6c21086670cad03e639b8669045654ca05ec0bd22da174c0f0812e817b02f42e980d183c2185a05ed16d0ba603749ee81e10c2a160405e82f9026a09ac1e58119072220bc4188805112a1e7406882cb1a99034607c80d11a2104661e5826b1aca28446b0811924fa0da410f80b10ea60b3c32f95ff100504d617c8bf317b204fc5f0411987960be40f085d31aca28446b083690ea6197c95f881f112204948b281c302c21d3205ecc8319422e8c64583cf02ca253a028c00f0026174402840a586fa1d3a028c78527ba003c00980bd1376331c00781e10d46174c8b68ccf0b1a140c0288bb301924154b48968d039232c45a281612db2042422d809b25a211b443a94ef246101460078c5d00a20e7c1d88c110d9626ec0f086a30ba6046427f837b0c321d4c8fe82e109b2197ca604051801e07842e986170d96331c007916d199e140c2c68c5d0e6626ec0f086a30ba632c422d80dd02320da430c88c70ea62ac444884d90cbe18844258819014a0dac41c83f519b601445a2411981ba0da43a993c11561039613386932bb902f60f086a30ba645b40728c85140234fc2c680bd17b6032482a96912d1a072467b8b6702125b6422d809b2dfa11b44288118817b45b469f81650b1a0eac351826b0d960f2c983848d0e4211ec05e8d4a81cb45b40f085d301ca04be064968d0392570408496d9064611b406e886281cb45b40f086a30ba604d40ab83cb17c60394386837b025e060630c875302ef56241f24157875607842e9861702ae05dc0b28503272a20ccb434177a2da2f8c13592ad01ba20bc6b18805112a0b2a0abc73305f245b41d58bc319fa09ac36592ad272603744178d0f112a0a9a09ad16d0756078435185d3174a323413586cb026a185c2be80dd0b9a11ea09ad16d191a16341d5848d08f6185c636413181921b8cb4681c9021211c40bd412f87824ec208cd6310911037639b86db0e9e58341b440bda45e33da019c45f0a061cacb4084fb11b621c42b5813502c206240c68f6d00663aea028d387182100e66b08c9d02ca037441988a08027003ca41800f002600e40288d51198e34746a783f90d460eac31081571a7e16340b2845f03c24f74642873105f256ac2128bdb16ce0b9cb3e83e507820d94619811126aa0c9428088d1022a213c295852907ea16843f78cf680a300e4009800f0f0a346c6a692d902ae495469e8cc5017a5a0c31f83cd17b2014464140bd9a7a117c0b288df11b64a6c43889390ad616042c585010dfa21b429383f5080e513c6a44039802604bc01c8d791a6e292c67080b50232359205ac4110d9e1cbc31085030b72117c06e887510e6216c44a885f096e12c427191590a7e150437784df0cc6565c49085730f6609bc05a4039825e) (ReplayFast.packedGroup 6 0x22ac8fe88710c9616dc6a640699ac233ec35288d9090a212c448403d807a01a2031cd511126359428185d3007a2e14353806924024154b46801f018604fc1708d1102c235e43a984d925a21b1432f950d0ded00ce9ee8785001e004c00e803d112607842e98033186634fc5b3858d273e234442796db0c3233dc26c809b2c1500ce01e85d300c6140c0198b1f00d24154b46813f183e058426c809b25a247a4b0540698ba60784ae08369030100ce281858d0d460374037806920aa5a340b08111006631b2037c72f0e66327a034c5030b1a1a8c0348ba5016e2fc2034c58d0d464d5446887fb076200f40f085d300d22cccb3a80d118d901a62c686a326aa23443fd88cf0e460ec4281875505ea044441c95e702c22e0c0e280bd29c605aa031c6a3007a224c3aa85d3094a285c61d8a13191a2dc40c487230e660bd406e8d630d8a01a44688063112a2f8c2bb80c3042e1d4c32f973080d35bdc0688cfc80c7098c362862111a2233c3fd888701fe579c1a180bd2cea0214231850703ea1e4a01ec5d303c257041db836907c100ceb8396f6803f174c0f095c100b203242bb95b7045e05c42cf842701b5007600794830026003c034803d003e00746a880331a6d01760628d76806716e428180a9170a042c68881e114a2070a00ec013003e4e6401e80690ac2495400f800f003a346c019858b00ba33d2019c0130582003c0f080a9006601760f089fb038500ce5b286a70da6117c4fa89f9002633d490284dd0136212465691fb10de2154284850b04ca09a4a5184b30f2a1e4c0b0886b0f66061402e88bd1d7d007601e80690026007c00780330152158492a81e10e56018c22f850300b21d649ee806f0122024c2b5801d10e5024e0f081612cca070a048c973038500760e1801d018a2652037c45f03c2162c2c085030eb2186c1ae8113267214f42b5887500de21ca031c1e113c6070c3e5403380d200f42b092550026007c00780a900661cac04893dd03c25b0c439887508be140c3ac8093021e045c353803b18921d64062801d83861684031809d003a28e208bc93f0385043e5988c9d0d4e00ea049c1e10dba1cdcb0681c281231cacb61887310ea216c427845f0a061d649ee806f0a6e48142058411163a2cc45c082f50aa622ba037cc1d03ae0e3417a84991a124d94686803b882201ba019c03303c2278c0e1403396b21a9c0c989dd13c230a439585030eb233ac22d809b195a18dc37a86f110ea21cc43c93dd2536213c3fd88950fae31dc9f3848b05260a3c17a8d2f0cfa099413488bb26ca0c7c69981a9116e058c1f594850871007e009800f033a00f40348013001e00cc69b8bf30dae35442dc845f0a0631343ac803b0b16344400f8195170a063c13182e30fea0f144378d770ad6048c0b0827e807734dc5f98d51189a5b0c43a87fb003e06545c28051031e344200fca510436007a019c03d00d2004c00780331a36117c5ec8c312cfe158492a87590076162c67a809102ae2d94353826305c60f146a4812322d609fc0f9816106861fd4437919b113502464fd810e8077346c22f8bd9186259fc2b092550eb200ec0ab8b650d4e098c17183c51a92014467a86b701260f4464181172946058413f8090822f21d42b98d4d06e2171a049c26308be1d6404987030e0e4574b41409388be1d6495d84fb10ea1c04934403b93f606ca00fc561003d00ce034803d0ac24954009800f007604ac0e7812b0ac249540f0803308be162c2c0872b022e0f44049839f03be050c598411792aa2f040cc861b17de5abc26c84f309e2172c3c192f28127158492a81e10066117c2c585032cfe1d641e881d7012615ac43a887310be4f7459881170249024e0f0858102c2063413f966501262cc4421819902464b72049c1e106064b0c950920b049e024a0e7c72b0ac21f2c5e78b5904c60b8c4f193dd033231dc69983d1043e478a095c12b0ac249540f081d3006504ae2c0856113c61d8c040801e80771cac0348503007a15843ac8013001e073c01d845f2d8613ec43a887303aa04ac0efc39f075a050c5ca83d1180504ae427925510be075490286a703c21cacb3f81e72cca077c092c6a7100a1fec395826307a20b8cb729269017a0d0cb7981d70132049464c9365193904960f096650a6609fc3b183030e760dd496183710f4a4a849958217049e08d42e3812b024a0b344e58c45063215042548dbe83cf213c92a81d5240a1a9c395967f022e25540efcbc103322fbcb57806e822f1a9c40287fb0e56495413183d105c65b9493480bd0686187404c81f303ae045c8b58c98822f07843b183030e760dd496187a525424b1c9958217049e04940dd82cd13961504254811683af4f7463541d596120f449ee8b308077073c01e806916b22f3c0c98c290e5659fc2b0925500761fd446b81d50ef100ee5e79677068600ec67581f322d634ba0eac3d127ba31da0e7c72b00d2140c01e85610026003c0e784fb03a74f64ab9871b003e25541e88994839f278c0d9c561021f14cc00f403d802600f49cc810e833708f492d410f802600f4034800f0f0a1634054810f033630cc5b3939f11a2213c0548b671402078490281c319ed066e2c696e310ea1e74427819a83474e7cb7b8b50833702a40f081a1163e25e490281c3183d043e054858d0eb230ac68e8b5b0e46)) (q (ReplayFast.packedGroup 6 0x50e401f83f0804b35e42d9875b0b224c34afd86a50d76215c32f95cd04ce212c5c296a107ea527a00cc009003a00cc0498d370a1e16cc52887610e12086c2f58737118a009498a91530b3a4dc43db816f037605446bb80b919420064186808503de197c01783c927ca2e12017c21b0e6e23148a9816f14a202e418681ef03ca328439993711aee1a8430f850f0b3a054498a81b102c234dc27086c919c20bdc3ad8a4f14960a148e08bf304d658fca78882f105a118422e887f005e04d406285070dee1e443008807208a015c78f4085869e0c3421681ef0cb500be2f58085005e52ac88f4085a542528421b40259a6e007427086c919c21d6c38485eb1a2213d42c884590d4a00941e48b851c7a099c8c89204804b086c39b88c50a1e34dc00e84e114a233843b0870901222fcc36e93bb05ce041c13882db069e00948da93cb13ce021401640918d4a34dc22c85910e6e138436482f70eb609ac0488d770c3e58f444e96592c4a20bc454923d0c5e5a7c04cc2c70ded024639b8665293e4c7c32d809f26c102160828635036e10d2019c009003a1e24019407b9ac235cc281805d27ba21cc0628c9c80bb161cb6140518f120072019c009003a01a40198009003a02140488d791a6e1cbc20886cf00a202740418d6480a3465c0ba8b8522a645246884033801200740348009012634dc00e80850d92138401992e3013a3594281845f2d8621d4439885b0962102c9ee8ca126c20172019cd37003a1384528873704361d8c2f59197030605d403d8b8504fe231413e82a322a60c2c0198d1109aa164404d80510ada3b9c2c283930dba23ec34e87830b8e1b02049c00901231e2c00e40858b56060c491408388be5b0c0ff88750c064f52004d333001101361d586bc808f54fc24d4033ab624ffc0c2402b801a04bc607400d875a0e8c1d88b42801300243c48032801300240008033001a00ac02380690002027402680a9010a30446268083163d021600080a900f602743c5806e81075bf40b2879d29a501be6708b8505ee099c0b2838f1066534a026c001015600040548841013a4b8c0268a5100de0e649008577266e05c4174830922ae109c29a404d83421e74a698161073201ba023c001006601a400083c908ca086c02392010aee24541ea86b7009a1d3c3a993dd0e6e46fca5889b301f9011e0198001015600cc00092e3013a0f24023806f80de140c000807b0f162fcc0c787f90fea21bca698161010609fc650812300bb1ccc02e406f8a0600045c28b1f0d4606843ce88a529a619ec0b0814101062cca023c001015200ca015c009000201ec019800d013a17ac2d4808500de011c67e802b09ca3bac1ae911e805700ac5b8406f80660024006800100de021604e8d51186634fc5b38cf70d46068c04d84e511a2213cb58407b832a1f8c1d88b1e80df003401985eb000200241cf80a9008f160c2d685030156011c5c2847716a10036004800c80d31e2c6a8400d801a23dc2ee80330bd600040c183c92c02112c98a8286801b4f742ee93150019005e3358402801b17740c180d9000200cc2f5878b0b0616142d88ce100f62e12004c00100660ef401980090e120034b4893dd0e1203643c5809d19c235940b28016805f0f543a7401799c2190c49d8d64801b4f7400485dd262a1fccb48800d002e504c0b9816f0bba1d8410d80330bd615c40348209005e51ec18689e707fe0894a4f84192ab20ca41f3943b00d501a62f5878b0b0a16c46708d791aee5c14956402f8ae205cc0b785dd08de1d84b488209047200bc389878713ce0ffc112938508320a7419484bb00d500be10485eb2da24d2c00c8329270a1d3c035824b01a50036a0981730bba11bc3b0821b006617ac36d81190e6e5834006850f005e0dc49808178805f086c39b941302321b6cb06800d118a05bc2ee80330bd6006418681ef01f219641948069114600bc37f82b480d3046439b86db2c1a504c0b7821b118a0c3407c83290ec211bc2ee82990e6e1b6cb06811907ca17dc0694017937629444bc895b1336005c524400d8d7e05cc0b785dd08de1d8436d903704e614744f38571084e089424784cc80134fc401991970012024404e806922fe0584a69887310be21d444a8275073e48a4b4893d9292e024c037871310421c741798171108216b428192e30bd6021406f934b061211b41ff83f31056527c20584c709761b0c32f853f0132180c303800d17e21d3c458863a810b105c45d8767010a3132055c78b1899026603786492e62102c0554009a32e5a448bf93d92ae60edca4b80930e2620840b88161108200cc04e85eb01520ef42d680992182449c6ff81b1001102669ec87132ae60edca4b8821013a09d410d85eb0b52488435f85ad29a621e43eb80992822101cb1384bf0976430c055cdff0155026604c849325da069a054c78b1ac902762c985871ac9024e38986db2c1a4d742138308812335441d88c32810b0ec43928d7680d335941d88c3a80c702b4b6580ae807b008c0914033801e00cc46580128067007c00785d10039007e0078013033a007a015c09b19f9007e007801d002600cc9ee8063112607842e9803d00b248042bb90552d225a3400f82e92c820b8410b823702c2186430a94e3027600ac26c858110c6115c46387530a56197c1fa806925b21b1c1c686f7115a) (ReplayFast.packedGroup 6 0x940028021238a0e1c09b809500960e0c35f8027091e4b4a013c49d01ee27bc94f4017804a00140618021003647141c3804b070600a40b0873f06ca166c1f1808f007e0b843bb80010e1201442f88c951886247c66b82e713262de448380e51ad6005c6824025800a008406180250092009c30c80e9038a04cc3a1929e804f006c0128049000a1cfc01080c30e7202ac1c183710c5a02dc2868387253e4b4c3078073026e27bc05d80bf0b8a247a00dc0210036186430a958f092654fc0e3401b803654fc00280270195006e00280270036009406595b0804b00840e3401b8042030c0028739070600ac01281c70116563c37f948b00d2006caf6402b830645fc13a83b7005e570404883e305ae106c4c04025800a0084012809b0109009601080c30706001439c80290e7e009c2c081c7070e012c09b833500de02543b0947d0056024c15982ad2d9e038439c947d0ac201ac39f8531253e4b4c06588c50c9e013c02d94a1000657bc252891f004a01340a780470b8244ca026d1391f4a051c2e04047888a015a012c0e100823db4835906d013e052c012402b87c6026414d40298f3602a4183804c804f008406194e3238a0712010c005004e008406191c5007d009e0028739004206c406191c5004e176c1b88001079200341f195910056143406382148043001406180290ec6011c01080270b9e176c02a87630e720e0c00083d707aa59940cf847d25a616a494f848f259a0ff44f780f701760f4a02ac005018600a43b180470e72008414b815d036a0e5c1c081dd0e3a01543a5404782b6222494f4029808e008401380050bc6030c00083c9052e06d40ee8028808f001439c8021004e030ca71933902b6143400d929f0a9e097c444844d0eba0f24006832900b9008602380eb018600140da80210bc600a2023c001000a0084013877b0b9e176c0e085450a52032c2d44021804e1dec06194e326720084aa681c0807f05b401f92d2804f009c0de81b10186471400285cf0bb60e041c180010f82011a013c02706e2030a013c0050bc6030c01381b503ba01ec014c7c101ce00a203dc0c3000a07740da850d0e724a7c08d854e804f45dc0028027037e538c099804b0b9e176c0618381008f4a7c9c792d30b521004247849700be260407b40298e721434b4792d2804f0014061917f004e0e0c1c085db0b9e070402396650b9e1794286929f271e4b4ca44848f00be01ec0398435017e180c48f40278382599400285e301864ce40ad850d0052009c39c929f0a9e2224226811b085e132c34386990516260405f921f0161011e2d48046815f02bc1588fdd069a42fa04cc2e701322602068c4070a55032e286948881874b54002407b80f6105205ecfe31e8a43ec863800721c102e60c88f08816f17e42f884148163475c15c4063a5fe018a057c2b106960d247e640ad86c6157c7ed40aba9c60e1a019c0331f2d02a609c81c0809f013c1f689e6814f3bec0c88fac813f1254821823d2071026e39c85db0a2a1534a7187048133107c21186e481270a84159869c81230c249ec402f8e3a1464017404dab8204e43a3804c810b07240e381372bd901ee03d8e9702fe3d7a03dc19102fa3ab2026d6f100d100ae6c78def032236ea006c02b001a0132037c08b00d10146028906480d35b6428b813702f501766ef8def02fe363a02bc14f0ab901564a9854e80a33e6c0c88ee8807f143439c82d702e2171201cc50d2d165882019d05d03223b82017c08b072a05ea012c4450f4d0076a4b96d8803351ac12c86b7029100262fa8603221d00160008009003a0064002878b1861001600c8005001200740498c29249e31242b48c3900ba21d444a805480330014004801d003200940499357235a177c5ec8d3d005e331417b83a302ca5ae4419963e805f493c6a693570bbe34f422f84e125ee1a3436191ad17b216ac39a875f014e320c926874b0706197c08692bf1122225c438924b295a12cc0b080b127ee0f5c0e04025803a1e2c68d4019800a002400c809325ee1a3436191ad0e6a0074012805d10ea216c3fd845f0eb2158492785b30ebe138425984b10162102c20896af14864f74926874b193a00e41c083830e662ac4086807b0cd60ca40e0817102da00bc8b5840704a607cca4b815f17020e7c1a1402f8bd616a427a837e804b007492785b30e6a46b497b955d17c21b0c6b084e10e5e10449ee924d0e96322c1b2865f05ea14b42e59247112e47f4339924b115a026425a4019800a0024049924f1a66006465c83a3235a4f745e78c770c22493200cc5f31a46140c3ac801d0bd61f944f18533249e34cc3af8735235a029c97b8bcf18ee1a0c348924d0e960e041c1865f021a084c95f8725112234bc438934b262e534c194878319d605840e080e3080e03a424e400580120014049805118990016002800900a10016004801d00d200cc3848009003a17ac0028455013a024c6708a4b1a6e359417b806f02ca117cb5c881310f2215c924963f071e2fcc130867905ce006405a8d78803334dc08480b1023d001600480931a6e29440198ce1043600742f584e10a1e00640128d11262a454c2ce87b702de05cc0dd81b102a210cc01783c9000900be52882530a1e16740a8915308d21d8410d86bf04e61a7437282e705aa032c11691b1194245ac2eb95cd0cde))) (q (q (ReplayFast.packedGroup 6 0x26600989e6812f004c4e7409580262702049c0131365017e009805e8123004c4c6408b8026260203ec01323990166009807c803f1e0c009c0010116001402c87c10122004c9de801e812301642f5935701bd016602c800101be022c9d4800480b3022c010c00500b2474401040598baa0162047d08101723eda046c6210076227a045c08b0002245a045c08b0f0a2472045d4830f16242a044c5f920b501ee2d6807a810b183400c4039a6da178401c40818a5214bcab089ef118d01fe06b80cf1e4901ee0b2858729a101be398806e80a72a8c5798ad5159a014c577406f8da2087c8ff40299fde44241a690ce801b0034014406980321852021c24f008501960378a7680c7179400740558e724e9400285cf0bca2ba2024c00114da48fc53c4043849a0bfa014c0550e7900662d180430c164d5c00c802900c6010c2f5801f000a012427984f100d101262f58049003d018e2cb8ade80bb1cbc0a6404d95ae2a94567852d15e100a62d080290093010c3058048805300a400c85970f0a2b82016c0a720e500662d08019005a2bcc021860b09b2160402486c709b62b0422d875915aa140c2dd872b25f64f7443a88730f3a2a8c42788e1090a1de41fa83cd00c22acc9cc8a91018a2bac9b28aef00762b341b49641020203ea016c5a10086182c0168049a75a0132016c0490032010c30587851586116c35787590ac24f7402e81ed005901769ee8aa5156a13b41b4874f0ea61cdc32f8af10d8a01740988a8080bb1884135924080930064021860b0b020124031804da5aa4a7c0558369003501263c28ad70a061d642b0805d03da4f740268369154a2a4c3a789410e460bd439b93d915e2595c024405da7ba013402e40198bd60192005c00b003101ce005932a80df002c082406d80161c7a034c7390149019602b801e80c70bf41da939926f20f8ca47805b85f60bc202bd3ad000901361bd87532aea0ed427f81211365010e2d08042809329a49cf8a928087520c90c805b008614942cb804d0b02012402b8ac115be2b5455985bb0a064bec3ce88e10c32165c56f806327ba2a8a031c72b079a5a0c2e98acc80af010c026805b00ad01861e6879e80af165c2928785009318642d580570091016e30c800b0086147c9f6805b0b2e01341fa85810b9e174c669806115822b7c56a854b159901862d585cf0f0a01769718ad715e62b0c5708aa515261ccc28192fd0e460bd443995e709322bc49b28aec80b71864021851f0b2e01342c085ab0ba6173c00583f502c24fb4016878515822b342748adf29462b3202cc5eb0b9e007a02bc37b0ea64e941bd86e90e260f04096834080ab1ad452c83a514a9013690c803e8087013402b92190a4201542cb85810c3216ac2e984db25c64f74016878515be2b0456a8aa3159a140c22d872b2d86010c43a83d1079a00ec5378ab315de01649cc873714ed00b626d92e315ae2a945798ac315c22b3c399845b25fa140c43a887300762bc49dc9365005a2a4a02bc04d0a4201542f59219003d01563af873526a24934027c00b02b64d64aac404d809a175430c404da5a600fc29587110a02165c2c0874f0c321d2c2d585d3009e06f49ee93a5009a058432f83650e3a26ac1ca93d9073e0f54ad880f70f0619ac02a878515862b8404b8a9280ab2a8c5488a6715d60bd4404404f8e2216ac28092d327ba4e94046804d80921e140218ab3079a2a8a024caf315862b5c57086e708ee2a4a021c78515be2b545128acc807f17aca41801e806b469c53f402d818a2bb2015c6bf032d009e1c28134804b16cc100400b80161c3c01286850ede00fc34680548017078400540258e1e1d3c1eb800bae4200ac063800b088e189c315815b06ce0dbca4d8da9020654b4a7a8025007e009c06a94cb055601941fa86950d0a1274012803f0c4a18ac3148abd15c6242c53097412e7a00b40fb828d00fe360c6cd814f009d009ea5b80491bf6242a005c03f004a010ca65800b0d2e1c6c1cd86850ede031ca7a82ab00ca0fd434a8685093a2af411d973c8017532c03283f50d2a1a14021849d009a031ca7a8025007e189419b8717151a2af457189090016009cba081f90069010e06380250e1e00fc346804300ab1df426740258e1e1d3c012802b8e1e1894313802b0e95009638780250e9d00d603280350f424a1c9358df71bae0afc6c140518b9e0402027c04d007e019401a87a124b649ac735954b1b350096063804d0bd60deca7a8065006a189c31594e30016009c9ee949b004a013c6fc8de50336379a027c03f00ca00d40ec92870fba21a49448e0b047a386a013c8f3004d0136032843f088239aa025c37b0009012638a94e700c202042b793790111011e932813524f5010e342917700c60cdc3b7403f8e1e00be9d28004805752fc99f40298bd6007a013cdf9028a370a012c04500863712010c5eb0b9e004a00bc96701a1001600280210186005c0ee8381070e4a7c307844d00d9005e0028021002e1864061838307020e1c0258369139600948e2801b253e001200dd2d300b6183a00bc025000a008400b81b9070d005e0618025238a00149c780c3004a4714002803f0186005c1ea80050042006c01291c5070e04dc1c080010e7200a41e48985004e16a43b08515118a4a7c96988770c720cb2013c0c3002e0f5400d80010792) (ReplayFast.packedGroup 6 0x34aa06ac00117cd032e0008d32818f00045e740c380022fca05fc0011a9902c60008d50815f000469b40ad80023442054c0011709029e0008d64814b00041e440a180022dda04fc00115d5026e42e90710c0e44e204cc74f0ea651dc3b5409780022bca04ac8a110665232048c4e1011b1cbc01485fb141d022e2e7806880e7117c281808c80b3114c079805880c301cc0304035806a16a202bc73f03c2015c2bc408386f60072040c00500f30004190407381ea3ccc1618f3a806b169c2ce803501022b7a01ac08100e601e42d0801b0b4e2bcc533873525ee00d492786c30dbe1c9c13182e315de2b343a595f309c2197c45486f680e701e42d3808115e601cc0688ab314ce099c2c09333159a5b0c43a845f0eb21c9c364963d0ae62bac9b88aee80e71cfc03940818b421e2c00d40798ee601ce2d0801b0b4e0c8202dc05b00022a4202dc05b0f0a2a4a02dc75f2666004c543800115221e2c00d87350b421d3c1c1809f00e6016a03ac4110b1e14b2036c0131581018e1b8801c80c3432c87282c51e91011e023864280b701d404040438baa018a00ec01d07bd00a62d78082803b0f84004c3db249a00240f08011800202fa004d179001207841ed8001249a16c2004c02900c2078403c8159000a0f641ed834705ce010c00880091282024c19e82a5296602bc1c592d5003a003a014c01100c2078403c8005068e0f641ed80910002250419e803d005252cc0574029805208ea01ec3152395007630186f90316406c7df834b2049004603080f1000a0f649cc937905fa016a004c0790206056403081e1035a00141a383d907b60074287806d001e0044173808b012e002402185f52b5a0e2c3668098802303c403081b1000a0f64008877f0dc21c4c02d401187b201e4030801d2692040c0d68005068e0f6c050803d01620044057406d87b64b5200ec3db25aa007201ec1e1007a08ea00ec3d9003a03c403c8159068e01b41ed924d03c206b41ec83db015e003c04a8009000200f603080298f1200f2004c07902b201840d881ad000a0d1c1ec83db05ce010c04980290c0600247f9834b227102560f0807902b2003c2fa81ad07b60254049838a812b03c403c815907b200741a3806d849e209c1ad40118ec205cc287806d0e26004404a809b07f610741f9406d867a01b48e581e92362195420280a681430f641ed894105f5024e049875281230f6c926407980c201e4002406187b6493400081e1099d0146024806100a1021603e8d6f0f0a35b203ec7890f1635e203cc3d90dd101c63c5878900cb0004670405187962ad200bc0ad002d00f6ba28b4507562e12011c3c10009005e86480ad1fca0d3487e400b8046005c03c8071080e02a400580fa8047008c2d3922f262200f48b540178046169c917931122d6005c01ec051017d005e20386b72622524c00b845309d6016200bd3110cd6101c35b962722d6081c005949300b2028400b400b8046169c2ce86b7080e524c988916b08f200f422984eb092601f402c813d0242054c0ac81232932002c3b18dc707925b640068e431bde38bc7088e391bbe363c12084410a8d002e8b5931108a61adc203949309d60164090815900fa119400586e302ed0146232875f0dbe002a01ec40722d61adca499627007a06ac988805101da03ac19c942280a319acba1403d80e2048401e91b280471adc203949326221194250923901de46cc2299743004656d4090852e809f123c00c943a8073097402f401b80020a0c39f800e8027006c061801b08f2004c30a861303c60392009c001002600e400d80e101be16ac57984590d921a942e485cf15c22b5c2c492fd10ea213c42d958109620fd4208852f0a4e2bc4ab088c70a26199499c80d515d900e600d80390077173c06740398002006c01c878515aa037c070884d15be140c395875708b21b24352847927ba2a8c0278aef082200ec258886111be21642a0968123fa0d4406d404fa7ba1cdc13e93b90e9e1d2c048801f0cca0064034861b018e014407491c5038100e607085bf0195006e2bc80138002038422c80df08f21d7c39a801b0e9e4ea400980d9070601cc01c955d0b5100e639a874b0e9e0e0c12f8479009e017c27a81dd06fd004e39a874b0e9e1d7c2f58013014a0214073401385ca2b7c39a874b0cbe1d7c009806526da00e45778ad50e5e16e40a6404f8a5e14ac28785a880371cd43af800108f21d3c3a580f70a1a0214027801b0b9e17642d440f7a6ae1e2c073c5d5001d039627c832708a61dd2071c6610299038606e80e30f0a0382071c7850f162b3c2ea8ac881bf11e40aa84dd01be2b3c2ea84dd01be03869ab8ace81bf1e1426e80dd80022b3206dcacd23f22bba06cc00115cd035e1bd874f27721684374875328aa1dac090941f04b2017a06ac72106f6140c354858925f64c9c43a839f25361d3c3a993d728a903460008ad501a2032ca418ad681a7000456a40d18f162b4a067c1e100d1032e000878515a9031e29494650a5d031600c861a8187078400c40bf800a133a05dc73704fa027c3a740858a1a4b54027938e8027004c042408180260202034c01300d1006600980188173004c0e540178026005a05bc013038502c600983288057004c01540ab80260472054c01306f9029e0098224814b004c0f5409f8026246204dc0130b85)) (q (ReplayFast.packedGroup 6 0x1d4c32f800700050046a17805880071604007801b000a000400e878b00521e2403e812119a6000c03295fb016a04742ce80a6800f001400e801b0026002c19b874f0e6e00243a993dd001e00040168cd3002a045c3c5878900fa001c008811f004e00d413382f90061005606480328027002c00e8005066e008a005c01f000a0dec0ee800b000a1d4c3fe81db00be14aa005c005048a0072003c00b16f21e2c0544001800a0dec00e8013003600b4000801527ba4eb44a083e5001e0d040d681db036206bc01e875305aa00643fe8059000e1e2c0234015803a004c00e952d000200942c080150ea6231c1f2815903ba06bc01c8526802b00bc012802b275200749ee80370e6e24bc051800100560cec199952d07ca06bc2c081b10156005201bd3a5005500be9d6802a804b00ac9d6802b27520074000952d022a00449dc875307ca05849ee8117010a197cb2e811f05f200a400e8001073e0734a7681a5079a1f4c00781af112a1e2cb2d91590dc602ba00ec04b0039002e3c2800a80270ed4002800d8076006c2bc93dd03c20034009806d016e00bc02940138036033c2bc400d803615e40f0804d0076003401b805b00364f743c28aa505ea2b5c2bc889315c21c8c351810b002607b45678ac3004a00bc578403b803600ec2bc4007800e17bc05e40079fc243147a190df000e43e2020d0eb2262441c7f68129205d00b61e083b700570014015800d011600b201ac0a905c6030a019c6e32cb500c60378221006900be2d080ba805b1cfc2bc401f8096008a008c011003d00a601480db0f1202c2014c7850f16351a011c0230039006e071801a804b1cbc039401b804a0e1439f87350efa1b7c36191a7249e520c2b4801b005a00a408280e702060384092810708220232016c0fb021a035407f80fd0122031a014c025070a520c39f87350ad2006c8d3924f0efa1b7c497802d0d864d5c2d58773079600a406d80f701b203943c6845f043e239403a90c7208a21a40664029804a0f2c1c2873f0e6a15a400d924f234e1df436f93a9021224bc01686c326ae16ac486866d1226011410f821d043213643a783bb01d2032c08980bf06ca0254b61873302ce05a443a88730052216c40d840d081e12cc1aa878f0166049c3cb402d8e6a00bc015401b80c645e400d800500564a82012d3570bbe4d5c021873f0e6a038c3be86df0d86469c927802d27ba00dc00280ed01ba012406980f3004a03ba016c0f5156203e407584110121005e49780168057015c006402380020f9200fc07119ad00463c4802a80171e24050400180021e2402840018002002c02a800e8017002c00d93b90021002e00d85790036008c3c5802d0152021436280010b560b841cf8005076a4eb403280b10eb6099c01880a70bba02bc27086bb015a002c09186f72b96007a018c07b02ca21e40529249110a045a016c3c10101008e35186a701520f040028096803f176c2ee80b122b202ba005d325001617a200dc3d5249900069ab80090002072400d8023003e0142000c01b004601441ea800900ba5b3c0dc81d100d6026c000800522f21d4c4a0874f2966114c1a0835f009e00b430385f9011d00b60208061006600b40478ec320963ddc16c8441069201fc01840618be202248248349022d000600081750019017600d802300a200240e3801f80ba01ac00f808680470edc011405d801201441ea809300d5008e011800c80a3006c007402b8f0a037a00fc0c900ed006e1ea92d480330b54030811a802b161c08c810f0b2602740888060801b034406b81e100ba005404b8019001a1a8c0268acf00262b0c062802b017613cc2788aed15e2007c39092172a32026200ac05d00f2006c0678014809b174c034401580ba01e400d93dd001a019c026805b0f0a1cac29880ef00da03741e6968111be237444a805101da030404f85ed0a0600540794051a42e00ac04f404d801a0f04041400da7ba019c006805d154a0be453482670256025c29880d700a20e244178831112a1e740f080f1003201a402485ab0b92174c570804d25fa02ec561405180ba2a9402880f183c202dc0348ac30ba6004a06bc05d0af1003602e8579019e1e1403380f101ba01b413393dd01de04b41cf800d06f616843a780d7080e1daa052c371003a45e4052412d879a5bfc8f940cf8ba6033a02ec05d01c74d5c3c5804280bb4ccc06e9483003616cc92780ed00da138439a955d01e6117c071805d28b6027a071c72f01c5014e029804880cf04b400d806729062ad2096c78b04f1019e3c28278807300e403382d481731d3c05c874a806b1b44398881c8003000401a40858002021203ec00100f904ae0008e1680db000403640538002014a006c001001900fe000803e824b00041e1409d80020272013c001004d048e00095cc808f00040234121800217fa08fc0010b3104760008582823700042c241198002061a08bc0010b61044e00084c4822300043e6410f8002088a086c0012d5d042e00092e28213000493c410780023272082c0011915040e0008c8281ff00045f040fd80022fba07dc00117b103e60008cb881ef00046ab40f580023312079c00115bd03c60008a6681df000455140ed80022bba075c001199903a60008d6081cf000464940e5800235b2070c00118ed037e0008cd481b700046a240d98002) (q (ReplayFast.packedGroup 2 0x405c8739007d00060029453000a4eb4002801d27ba003c00583370202004c0048003000e00042bd801b0e9e1cdc3a993dd022e1e2404e8015002d001e002801d00360cdc3a7873702b200243a993dd0202003c1878001286a0044014807d0242138420880410bf644f2001c005003a002c19b874f0e6e) (ReplayFast.packedGroup 0 0x34000800500060312002c1e10001000e000802100d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31306 : (runProg 6 (evenMask 217) (s31306,get4 s31306 0) p31306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4525 := (m.poolC true [38, 47] [1] 0 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6389 := (m.poolC false [17, 46] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6579 := (m.poolC false [30, 39] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 46] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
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
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  intro h56 h64 h78 h79 h95 h96 h106 h108 h120 h124
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31306 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3538,Z7300,(R u1 Z5 1)⟩,⟨Z888,Z4620,Z888,Z888⟩,⟨(R u106 Z1749 106),Z5322,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u64 Z2470 64),Z6354,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u1 Z176 1),Z3763,(R Z7480 u108 108),(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),(R Z4783 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1939,Z5476,Z1939,Z1939⟩,⟨(R u53 Z2736 53),Z6721,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4013 u78 78),(R Z7713 u108 108),(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5065,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z5688,Z2083,Z2083⟩,⟨(R u57 Z2920 57),(R Z6869 u108 108),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z655,Z4322,Z655,Z655⟩,⟨(R u124 (R u96 Z1438 96) 124),Z5185,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2348,Z5966,Z2348,Z2348⟩,⟨(R (R Z3261 u95 95) u128 128),Z7092,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3581,Z7359,(R u65 Z28 65)⟩,⟨Z938,Z4665,Z938,Z938⟩,⟨Z1797,Z5364,Z1797,Z1797⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6460 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z258,Z3806,(R Z7536 u95 95),Z258⟩,⟨Z1110,(R Z4808 u78 78),Z1110,Z1110⟩,⟨Z1975,Z5508,Z1975,Z1975⟩,⟨(R u56 (R u53 Z2754 53) 56),Z6764,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u106 Z482 106),Z4126,Z7756,(R u106 Z482 106)⟩,⟨Z1309,Z5088,Z1309,Z1309⟩,⟨(R u106 Z2169 106),Z5726,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z2951 57),Z6940,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z671,Z4377,Z671,Z671⟩,⟨Z1505,Z5217,Z1505,Z1505⟩,⟨(R u106 Z2385 106),Z6018,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3351,(R Z7138 u95 95),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3647,Z7408,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z978 4),Z4701,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z5401,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2610 u122 122),(R Z6550 u108 108),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u79 Z316 79),Z3854,Z7593,(R u79 Z316 79)⟩,⟨Z1129,(R Z4847 u78 78),Z1129,Z1129⟩,⟨Z2012,Z5553,Z2012,Z2012⟩,⟨(R Z2805 u120 120),Z6789,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R u4 Z551 4),Z4186,(R Z7833 u108 108),(R u4 Z551 4)⟩,⟨(R Z1338 u122 122),Z5110,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2215,Z5796,Z2215,Z2215⟩,⟨(R u121 Z3038 121),Z6997,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),Z4486,(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨(R u96 Z1537 96),Z5256,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2423 u15 15),Z6146,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3425,Z7196,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3721,Z7446,(R u68 Z160 68)⟩,⟨Z1023,(R Z4761 u78 78),Z1023,Z1023⟩,⟨(R u53 Z1887 53),Z5445,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u56 Z2667 56),Z6618,(R u56 Z2667 56),(R u56 Z2667 56)⟩⟩,⟨⟨(R u4 Z353 4),Z3885,(R (R Z7655 u95 95) u108 108),(R u4 Z353 4)⟩,⟨Z1182,(R Z4882 u78 78),Z1182,Z1182⟩,⟨(R u56 Z2038 56),Z5586,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u117 Z2847 117),Z6836,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z599,Z4277,Z599,Z599⟩,⟨(R Z1390 u95 95),Z5159,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2295,Z5830,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7064,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4547,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5290,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2444,Z6262,Z2444,Z2444⟩,⟨Z3475,(R Z7259 u95 95),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3548,Z7304,(R u1 Z13 1)⟩,⟨Z903,Z4625,Z903,Z903⟩,⟨Z1761,Z5331,Z1761,Z1761⟩,⟨(R u64 Z2474 64),Z6378,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u65 Z202 65),Z3780,Z7502,(R u65 Z202 65)⟩,⟨Z1088,(R Z4788 u78 78),Z1088,Z1088⟩,⟨Z1948,Z5483,Z1948,Z1948⟩,⟨(R u117 Z2740 117),Z6733,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4023 u78 78),Z7720,(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z5071,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2100 57),Z5696,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),(R Z6875 u108 108),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z659,Z4338,Z659,Z659⟩,⟨Z1469,Z5194,Z1469,Z1469⟩,⟨Z2356,Z5981,Z2356,Z2356⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z7109 u95 95),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z7373,(R u65 Z32 65)⟩,⟨Z944,Z4670,Z944,Z944⟩,⟨Z1805,Z5371,Z1805,Z1805⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6474 u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z276 u78 78),Z3826,Z7554,(R Z276 u78 78)⟩,⟨Z1117,(R Z4815 u78 78),Z1117,Z1117⟩,⟨Z1984,Z5525,Z1984,Z1984⟩,⟨(R u53 Z2758 53),(R Z6770 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z514 u15 15),Z4142,(R Z7776 u95 95),(R Z514 u15 15)⟩,⟨Z1313,Z5094,Z1313,Z1313⟩,⟨(R (R (R u106 Z2185 106) u108 108) u122 122),Z5733,(R (R (R u106 Z2185 106) u108 108) u122 122),(R (R (R u106 Z2185 106) u108 108) u122 122)⟩,⟨(R u57 Z3010 57),(R Z6950 u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z677,Z4393,Z677,Z677⟩,⟨Z1509,Z5224,Z1509,Z1509⟩,⟨(R Z2398 u78 78),Z6050,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨Z3357,(R Z7142 u95 95),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3671,(R Z7418 u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z986 4),Z4708,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z5410,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,Z6560,Z2634,Z2634⟩⟩,⟨⟨(R u79 Z327 79),Z3873,(R Z7601 u95 95),(R u79 Z327 79)⟩,⟨Z1146,(R Z4852 u78 78),Z1146,Z1146⟩,⟨Z2021,Z5559,Z2021,Z2021⟩,⟨(R u56 (R u53 Z2809 53) 56),(R Z6797 u95 95),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u4 Z560 4),Z4205,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1346,Z5130,Z1346,Z1346⟩,⟨(R Z2236 u108 108),Z5805,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3087 124),(R Z7006 u95 95),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),Z4505,(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R Z1551 u78 78),Z5261,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u79 Z2431 79),Z6186,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3441,(R Z7210 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3727,Z7450,(R u68 Z164 68)⟩,⟨(R u53 Z1033 53),(R Z4767 u78 78),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1905 117),Z5449,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u124 Z2701 124),Z6642,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z367 68),Z3910,(R Z7673 u108 108),(R u68 Z367 68)⟩,⟨(R u96 Z1213 96),(R Z4888 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2058,Z5658,Z2058,Z2058⟩,⟨(R u56 Z2866 56),(R Z6843 u108 108),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z619,Z4288,Z619,Z619⟩,⟨(R (R Z1419 u32 32) u60 60),Z5165,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2320,Z5841,Z2320,Z2320⟩,⟨Z3183,Z7071,Z3183,Z3183⟩⟩,⟨⟨(R u65 Z840 65),Z4552,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1659,Z5297,Z1659,Z1659⟩,⟨Z2448,Z6302,Z2448,Z2448⟩,⟨Z3495,Z7275,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R Z7315 u108 108),(R u65 Z20 65)⟩,⟨Z914,Z4644,Z914,Z914⟩,⟨Z1782,Z5339,Z1782,Z1782⟩,⟨Z2495,Z6412,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z212 65),Z3786,Z7509,(R u65 Z212 65)⟩,⟨Z1098,(R Z4797 u78 78),Z1098,Z1098⟩,⟨Z1963,Z5489,Z1963,Z1963⟩,⟨(R u117 Z2744 117),Z6738,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4032 u78 78),Z7727,(R u65 Z431 65)⟩,⟨Z1294,Z5076,Z1294,Z1294⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5707,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2937 121),Z6890,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z663,Z4361,Z663,Z663⟩,⟨Z1473,Z5200,Z1473,Z1473⟩,⟨Z2363,(R Z5993 u95 95),Z2363,Z2363⟩,⟨Z3319,(R Z7119 u95 95),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3595,Z7385,(R u4 (R u1 Z37 1) 4)⟩,⟨Z961,Z4674,Z961,Z961⟩,⟨Z1815,Z5388,Z1815,Z1815⟩,⟨Z2581,Z6502,Z2581,Z2581⟩⟩,⟨⟨Z281,Z3830,Z7568,Z281⟩,⟨Z1121,(R Z4821 u78 78),Z1121,Z1121⟩,⟨Z1998,Z5531,Z1998,Z1998⟩,⟨(R u53 Z2762 53),Z6776,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u79 Z525 79),Z4161,(R Z7783 u95 95),(R u79 Z525 79)⟩,⟨Z1319,Z5100,Z1319,Z1319⟩,⟨Z2189,Z5742,Z2189,Z2189⟩,⟨(R u57 Z3014 57),Z6967,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z735 79),Z4413,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1519,Z5233,Z1519,Z1519⟩,⟨Z2404,(R Z6082 u108 108),Z2404,Z2404⟩,⟨Z3384,(R Z7158 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3677,Z7428,(R u4 Z144 4)⟩,⟨(R u68 Z1004 68),Z4732,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1860 68),Z5420,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2648,(R Z6579 u95 95),Z2648,Z2648⟩⟩,⟨⟨(R u4 Z339 4),Z3877,Z7621,(R u4 Z339 4)⟩,⟨Z1161,(R Z4868 u78 78),Z1161,Z1161⟩,⟨Z2026,Z5566,Z2026,Z2026⟩,⟨(R u53 Z2819 53),(R Z6813 u108 108),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z566 4),Z4245,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1358,Z5137,Z1358,Z1358⟩,⟨(R Z2240 u108 108),Z5816,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 (R (R Z3102 u108 108) u122 122) 124),Z7053,(R u124 (R (R Z3102 u108 108) u122 122) 124),(R u124 (R (R Z3102 u108 108) u122 122) 124)⟩⟩,⟨⟨(R Z780 u15 15),Z4512,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1571,Z5267,Z1571,Z1571⟩,⟨Z2435,Z6210,Z2435,Z2435⟩,⟨Z3454,Z7223,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3735,(R Z7458 u95 95),(R u68 Z168 68)⟩,⟨(R u117 Z1053 117),(R Z4772 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1913 117),Z5456,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2722 53),(R Z6674 u108 108),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3977 u78 78),Z7685,(R u68 Z377 68)⟩,⟨(R Z1231 u120 120),(R Z4897 u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z2067,Z5673,Z2067,Z2067⟩,⟨(R u64 (R u56 Z2876 56) 64),(R Z6850 u95 95),(R u64 (R u56 Z2876 56) 64),(R u64 (R u56 Z2876 56) 64)⟩⟩,⟨⟨(R u79 Z639 79),Z4306,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z5171,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨Z2328,Z5852,Z2328,Z2328⟩,⟨(R (R Z3207 u122 122) u128 128),Z7076,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨Z859,Z4597,Z859,Z859⟩,⟨(R u65 Z1700 65),Z5306,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u64 Z2460 64),(R Z6314 u95 95),(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3503,Z7281,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3574,Z7347,(R u65 Z24 65)⟩,⟨Z922,Z4648,Z922,Z922⟩,⟨Z1792,Z5357,Z1792,Z1792⟩,⟨(R (R Z2505 u108 108) u128 128),Z6426,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩⟩,⟨⟨Z228,Z3792,(R Z7526 u108 108),Z228⟩,⟨Z1104,(R Z4802 u78 78),Z1104,Z1104⟩,⟨Z1971,Z5497,Z1971,Z1971⟩,⟨(R u117 Z2750 117),Z6744,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4045 u78 78),Z7750,(R Z462 u42 42)⟩,⟨Z1302,Z5081,Z1302,Z1302⟩,⟨(R u121 Z2125 121),Z5720,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2942 121),Z6918,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z667,Z4366,Z667,Z667⟩,⟨(R Z1497 u95 95),Z5210,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2376,Z6006,Z2376,Z2376⟩,⟨Z3331,(R Z7128 u95 95),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3620,Z7399,(R u68 (R u65 Z63 65) 68)⟩,⟨Z968,Z4688,Z968,Z968⟩,⟨(R u4 Z1822 4),Z5395,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2598,Z6540,Z2598,Z2598⟩⟩,⟨⟨(R Z306 u15 15),Z3835,Z7582,(R Z306 u15 15)⟩,⟨Z1125,(R Z4840 u78 78),Z1125,Z1125⟩,⟨Z2008,Z5540,Z2008,Z2008⟩,⟨(R u117 Z2786 117),Z6783,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u79 Z538 79),Z4169,(R (R Z7788 u95 95) u108 108),(R u79 Z538 79)⟩,⟨Z1328,Z5106,Z1328,Z1328⟩,⟨Z2198,Z5789,Z2198,Z2198⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6978,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u79 Z742 79),Z4418,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u96 Z1530 96),Z5250,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2412,Z6130,Z2412,Z2412⟩,⟨Z3413,Z7167,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3683,Z7438,(R u4 Z153 4)⟩,⟨(R u68 Z1012 68),(R Z4754 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),Z5425,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2661,Z6602,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z346 4),Z3881,(R Z7647 u108 108),(R u4 Z346 4)⟩,⟨Z1178,(R Z4876 u78 78),Z1178,Z1178⟩,⟨Z2030,Z5575,Z2030,Z2030⟩,⟨(R u117 Z2843 117),Z6821,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4250,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1369,Z5146,Z1369,Z1369⟩,⟨(R (R Z2265 u42 42) u60 60),Z5822,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7058,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z784 u32 32),Z4529,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1646 96),Z5283,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2439,Z6246,Z2439,Z2439⟩,⟨Z3469,(R Z7243 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3741,(R Z7474 u108 108),(R u68 Z172 68)⟩,⟨(R u117 Z1062 117),(R Z4777 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1924,Z5463,Z1924,Z1924⟩,⟨(R u53 Z2729 53),Z6691,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z387,(R Z3993 u78 78),(R Z7699 u95 95),Z387⟩,⟨(R u57 Z1248 57),Z5059,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2079 u120 120),Z5680,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z2914 57),Z6859,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z645,Z4312,Z645,Z645⟩,⟨(R u96 Z1432 96),Z5177,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2344,Z5868,Z2344,Z2344⟩,⟨Z3237,Z7085,Z3237,Z3237⟩⟩,⟨⟨Z879,Z4615,Z879,Z879⟩,⟨(R Z1738 u42 42),Z5316,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u64 Z2464 64),(R Z6330 u108 108),(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3530,Z7296,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3539,Z7301,(R u1 Z6 1)⟩,⟨Z895,Z4621,Z895,Z895⟩,⟨Z1750,Z5325,Z1750,Z1750⟩,⟨(R u64 Z2471 64),Z6362,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3775,Z7483,(R u1 Z180 1)⟩,⟨Z1070,(R Z4784 u78 78),Z1070,Z1070⟩,⟨Z1942,Z5479,Z1942,Z1942⟩,⟨(R u117 Z2737 117),Z6725,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4017 u78 78),Z7715,(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z5066,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2095 57),Z5691,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2921 57),Z6870,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z656,Z4325,Z656,Z656⟩,⟨(R u124 (R u96 Z1439 96) 124),Z5186,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2350,Z5970,Z2350,Z2350⟩,⟨(R Z3263 u95 95),(R Z7098 u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3582,(R Z7363 u95 95),(R u65 Z29 65)⟩,⟨Z940,Z4666,Z940,Z940⟩,⟨Z1799,Z5365,Z1799,Z1799⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6462,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z264,Z3808,Z7549,Z264⟩,⟨Z1113,(R Z4811 u78 78),Z1113,Z1113⟩,⟨Z1976,Z5521,Z1976,Z1976⟩,⟨(R u56 (R u53 Z2755 53) 56),Z6765,(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R Z487 u78 78),Z4130,(R Z7759 u108 108),(R Z487 u78 78)⟩,⟨Z1310,Z5090,Z1310,Z1310⟩,⟨(R u106 Z2171 106),Z5730,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2953 57),Z6942,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z672,Z4385,Z672,Z672⟩,⟨Z1506,Z5220,Z1506,Z1506⟩,⟨(R u106 Z2386 106),Z6022,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3352,(R Z7139 u95 95),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3649,Z7411,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z980 4),Z4704,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z5402,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2611 u122 122),(R Z6552 u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z317,Z3861,Z7594,Z317⟩,⟨Z1134,(R Z4848 u78 78),Z1134,Z1134⟩,⟨Z2014,Z5554,Z2014,Z2014⟩,⟨Z2806,Z6790,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z554 4),Z4188,(R Z7834 u108 108),(R u4 Z554 4)⟩,⟨(R Z1339 u122 122),Z5113,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2226,Z5797,Z2226,Z2226⟩,⟨(R u121 Z3039 121),(R Z7003 u95 95),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u79 Z753 79),Z4488,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u96 Z1539 96),Z5257,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2428,Z6174,Z2428,Z2428⟩,⟨Z3427,Z7198,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3722,Z7447,(R u68 Z161 68)⟩,⟨(R u53 Z1027 53),(R Z4762 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1893,Z5446,Z1893,Z1893⟩,⟨(R u56 Z2673 56),Z6622,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u68 Z361 68),Z3886,(R Z7656 u95 95),(R u68 Z361 68)⟩,⟨(R u56 Z1186 56),(R Z4883 u78 78),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u56 Z2040 56),Z5655,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u117 Z2848 117),(R Z6839 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z606,Z4281,Z606,Z606⟩,⟨(R Z1393 u95 95),Z5160,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2316,Z5831,Z2316,Z2316⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7065,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4548,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5291,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u79 Z2445 79),Z6270,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3488,(R (R Z7260 u95 95) u108 108),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,Z7310,(R u1 Z15 1)⟩,⟨Z908,Z4629,Z908,Z908⟩,⟨Z1765,Z5332,Z1765,Z1765⟩,⟨Z2482,(R Z6382 u108 108),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z206 65),Z3782,Z7504,(R u65 Z206 65)⟩,⟨Z1090,(R Z4791 u78 78),Z1090,Z1090⟩,⟨Z1949,Z5486,Z1949,Z1949⟩,⟨(R u117 Z2741 117),Z6734,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4024 u78 78),Z7721,(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5072,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2102 57),Z5697,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),Z6878,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z660,Z4341,Z660,Z660⟩,⟨Z1470,Z5196,Z1470,Z1470⟩,⟨Z2357,Z5982,Z2357,Z2357⟩,⟨(R u64 (R u56 Z3278 56) 64),Z7112,(R u64 (R u56 Z3278 56) 64),(R u64 (R u56 Z3278 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3591,Z7380,(R u65 Z33 65)⟩,⟨Z947,Z4671,Z947,Z947⟩,⟨Z1808,Z5372,Z1808,Z1808⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6478,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z277,Z3827,(R Z7557 u108 108),Z277⟩,⟨Z1118,(R Z4817 u78 78),Z1118,Z1118⟩,⟨Z1986,Z5526,Z1986,Z1986⟩,⟨(R u53 Z2759 53),Z6773,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z515 u15 15),Z4154,(R Z7778 u95 95),(R Z515 u15 15)⟩,⟨Z1314,Z5095,Z1314,Z1314⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),Z5736,(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨(R u57 Z3011 57),Z6953,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z678,Z4394,Z678,Z678⟩,⟨Z1510,Z5226,Z1510,Z1510⟩,⟨Z2401,Z6054,Z2401,Z2401⟩,⟨Z3359,Z7148,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3672,Z7420,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z987 4),Z4729,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z5411,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2635,(R Z6570 u95 95),Z2635,Z2635⟩⟩,⟨⟨Z330,Z3874,(R Z7602 u95 95),Z330⟩,⟨Z1151,(R Z4854 u78 78),Z1151,Z1151⟩,⟨Z2022,Z5561,Z2022,Z2022⟩,⟨(R u56 (R u53 Z2810 53) 56),Z6800,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨(R u4 Z561 4),Z4209,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1347,Z5131,Z1347,Z1347⟩,⟨(R Z2237 u108 108),Z5806,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128),(R Z7027 u108 108),(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3099 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z4506,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1564,Z5262,Z1564,Z1564⟩,⟨Z2432,(R Z6198 u95 95),Z2432,Z2432⟩,⟨Z3445,Z7212,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3729,(R Z7455 u95 95),(R u68 Z165 68)⟩,⟨(R u53 Z1038 53),(R Z4768 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1907 117),Z5452,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 Z2706 124),(R Z6654 u108 108),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3914,Z7674,(R u68 Z371 68)⟩,⟨(R u96 Z1216 96),(R Z4892 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2060,Z5661,Z2060,Z2060⟩,⟨(R u56 Z2869 56),Z6844,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨(R Z621 u15 15),Z4289,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5166,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2321,Z5842,Z2321,Z2321⟩,⟨Z3204,Z7072,Z3204,Z3204⟩⟩,⟨⟨(R u65 Z843 65),Z4589,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),Z5298,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,Z6306,Z2454,Z2454⟩,⟨Z3498,(R Z7278 u108 108),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R Z7323 u95 95),(R u65 Z21 65)⟩,⟨Z915,Z4645,Z915,Z915⟩,⟨Z1787,Z5352,Z1787,Z1787⟩,⟨(R (R Z2501 u108 108) u128 128),(R Z6414 u95 95),(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z218 65),Z3787,Z7512,(R u65 Z218 65)⟩,⟨Z1100,(R Z4798 u78 78),Z1100,Z1100⟩,⟨Z1965,Z5492,Z1965,Z1965⟩,⟨(R u117 Z2745 117),(R Z6739 u95 95),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z436,(R Z4041 u78 78),(R Z7735 u95 95),Z436⟩,⟨Z1296,Z5077,Z1296,Z1296⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5717,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2938 121),Z6894,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z664,Z4362,Z664,Z664⟩,⟨Z1478,Z5201,Z1478,Z1478⟩,⟨Z2364,(R Z5994 u95 95),Z2364,Z2364⟩,⟨Z3321,Z7122,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3596,(R Z7389 u108 108),(R u4 (R u1 Z38 1) 4)⟩,⟨Z964,Z4676,Z964,Z964⟩,⟨Z1816,Z5389,Z1816,Z1816⟩,⟨Z2582,Z6521,Z2582,Z2582⟩⟩,⟨⟨Z291,Z3831,Z7574,Z291⟩,⟨Z1122,(R Z4824 u78 78),Z1122,Z1122⟩,⟨Z2001,Z5534,Z2001,Z2001⟩,⟨(R u53 Z2763 53),Z6779,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u79 Z526 79),Z4162,(R Z7784 u95 95),(R u79 Z526 79)⟩,⟨Z1320,Z5101,Z1320,Z1320⟩,⟨Z2191,Z5745,Z2191,Z2191⟩,⟨(R u57 Z3015 57),Z6968,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z736 79),Z4414,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1520,Z5234,Z1520,Z1520⟩,⟨Z2406,Z6106,Z2406,Z2406⟩,⟨Z3385,Z7160,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3679,(R Z7429 u108 108),(R u4 Z149 4)⟩,⟨(R u68 Z1006 68),(R Z4751 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1863 68),Z5422,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2649,(R Z6580 u95 95),Z2649,Z2649⟩⟩,⟨⟨(R u4 Z340 4),Z3878,Z7637,(R u4 Z340 4)⟩,⟨Z1174,(R Z4869 u78 78),Z1174,Z1174⟩,⟨Z2027,Z5567,Z2027,Z2027⟩,⟨(R u53 Z2820 53),Z6814,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z574 68),Z4246,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1363,Z5141,Z1363,Z1363⟩,⟨Z2241,Z5817,Z2241,Z2241⟩,⟨(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128),Z7054,(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3104 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),Z4517,(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨(R (R Z1574 u15 15) u32 32),Z5277,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u79 Z2436 79),(R Z6214 u108 108),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3455,Z7228,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3737,Z7465,(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),(R Z4773 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1914 117),Z5457,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2724 53),(R Z6678 u108 108),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3984 u78 78),(R Z7688 u95 95),(R u68 Z378 68)⟩,⟨Z1235,(R Z4903 u78 78),Z1235,Z1235⟩,⟨Z2071,Z5675,Z2071,Z2071⟩,⟨(R u64 (R u56 Z2877 56) 64),(R (R Z6851 u95 95) u108 108),(R u64 (R u56 Z2877 56) 64),(R u64 (R u56 Z2877 56) 64)⟩⟩,⟨⟨(R u79 Z640 79),Z4308,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u124 Z1429 124),Z5172,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2330,Z5855,Z2330,Z2330⟩,⟨Z3211,(R Z7077 u108 108),Z3211,Z3211⟩⟩,⟨⟨Z864,Z4601,Z864,Z864⟩,⟨Z1706,Z5312,Z1706,Z1706⟩,⟨Z2461,Z6318,Z2461,Z2461⟩,⟨Z3505,(R Z7284 u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,(R Z7348 u108 108),(R u65 Z25 65)⟩,⟨Z926,Z4649,Z926,Z926⟩,⟨Z1793,Z5358,Z1793,Z1793⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z6430 u108 108),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩⟩,⟨⟨Z248,Z3801,Z7528,Z248⟩,⟨Z1105,(R Z4804 u78 78),Z1105,Z1105⟩,⟨Z1972,Z5498,Z1972,Z1972⟩,⟨(R u117 Z2751 117),Z6745,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4046 u78 78),Z7751,(R Z464 u42 42)⟩,⟨Z1303,Z5083,Z1303,Z1303⟩,⟨(R u121 Z2126 121),Z5723,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2943 121),Z6933,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z668,Z4368,Z668,Z668⟩,⟨Z1498,Z5211,Z1498,Z1498⟩,⟨Z2377,(R Z6010 u108 108),Z2377,Z2377⟩,⟨Z3335,(R Z7132 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3633,Z7401,(R u68 (R u65 Z64 65) 68)⟩,⟨Z969,Z4689,Z969,Z969⟩,⟨(R u4 Z1825 4),Z5396,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2602,Z6542,Z2602,Z2602⟩⟩,⟨⟨(R u79 Z309 79),Z3837,(R Z7583 u108 108),(R u79 Z309 79)⟩,⟨Z1126,(R Z4841 u78 78),Z1126,Z1126⟩,⟨Z2009,Z5541,Z2009,Z2009⟩,⟨(R u117 Z2787 117),(R Z6784 u95 95),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z543,Z4181,(R Z7791 u95 95),Z543⟩,⟨Z1331,Z5107,Z1331,Z1331⟩,⟨Z2200,Z5790,Z2200,Z2200⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6979,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u79 Z744 79),Z4420,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1531,Z5251,Z1531,Z1531⟩,⟨Z2413,Z6132,Z2413,Z2413⟩,⟨Z3417,Z7173,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3684,(R Z7439 u108 108),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R Z4756 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),Z5429,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2663,Z6606,Z2663,Z2663⟩⟩,⟨⟨(R u4 Z347 4),Z3882,Z7648,(R u4 Z347 4)⟩,⟨(R Z1179 u95 95),(R Z4877 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2032,Z5576,Z2032,Z2032⟩,⟨(R u117 Z2844 117),Z6833,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4252,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1375,Z5147,Z1375,Z1375⟩,⟨(R (R Z2266 u42 42) u60 60),Z5823,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7059 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4533,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u96 Z1649 96),Z5284,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u79 Z2440 79),Z6253,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3470,Z7244,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3754,Z7475,(R u68 Z173 68)⟩,⟨(R u117 Z1064 117),(R Z4778 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1925,Z5473,Z1925,Z1925⟩,⟨(R u53 Z2731 53),Z6716,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z3994 u78 78),(R (R Z7700 u95 95) u108 108),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),Z5061,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2080 u120 120),Z5685,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z2916 57),Z6860,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4313,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z5178,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2345,Z5954,Z2345,Z2345⟩,⟨(R Z3258 u128 128),(R Z7086 u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z882,Z4616,Z882,Z882⟩,⟨(R u106 Z1740 106),Z5318,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u64 Z2466 64),Z6338,(R u64 Z2466 64),(R u64 Z2466 64)⟩,⟨Z3531,Z7297,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3540,(R Z7302 u108 108),(R u1 Z7 1)⟩,⟨Z897,Z4622,Z897,Z897⟩,⟨(R u106 Z1752 106),Z5326,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2472,Z6370,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z182 1),Z3776,Z7491,(R u1 Z182 1)⟩,⟨Z1076,(R Z4785 u78 78),Z1076,Z1076⟩,⟨Z1945,Z5480,Z1945,Z1945⟩,⟨(R u117 Z2738 117),Z6727,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4021 u78 78),(R Z7718 u108 108),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5067,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2097 57),Z5692,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2922 57),Z6871,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z657,Z4334,Z657,Z657⟩,⟨Z1447,Z5192,Z1447,Z1447⟩,⟨Z2351,Z5974,Z2351,Z2351⟩,⟨(R u64 (R u56 Z3266 56) 64),Z7101,(R u64 (R u56 Z3266 56) 64),(R u64 (R u56 Z3266 56) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,(R (R Z7365 u95 95) u108 108),(R u65 Z30 65)⟩,⟨Z941,Z4668,Z941,Z941⟩,⟨Z1802,Z5366,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6466,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z270,Z3809,(R Z7552 u108 108),Z270⟩,⟨Z1114,(R Z4812 u78 78),Z1114,Z1114⟩,⟨Z1977,Z5523,Z1977,Z1977⟩,⟨(R u56 (R u53 Z2756 53) 56),Z6768,(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨Z493,Z4133,(R Z7760 u108 108),Z493⟩,⟨Z1311,Z5091,Z1311,Z1311⟩,⟨(R u106 Z2180 106),Z5731,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2955 57),Z6943,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z675,Z4386,Z675,Z675⟩,⟨Z1507,Z5221,Z1507,Z1507⟩,⟨Z2388,Z6034,Z2388,Z2388⟩,⟨Z3353,(R (R Z7140 u95 95) u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3651,(R Z7414 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z982 4),Z4705,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1836 4),Z5406,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2613,Z6553,Z2613,Z2613⟩⟩,⟨⟨(R u79 Z321 79),Z3866,(R Z7599 u95 95),(R u79 Z321 79)⟩,⟨Z1135,(R Z4850 u78 78),Z1135,Z1135⟩,⟨Z2016,Z5557,Z2016,Z2016⟩,⟨(R u56 (R u53 Z2807 53) 56),Z6794,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u4 Z555 4),Z4189,Z7840,(R u4 Z555 4)⟩,⟨(R Z1340 u122 122),Z5114,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2228,Z5800,Z2228,Z2228⟩,⟨(R u121 Z3040 121),(R (R Z7004 u95 95) u108 108),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),Z4489,(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨(R u96 Z1541 96),Z5259,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2429,Z6182,Z2429,Z2429⟩,⟨Z3428,Z7205,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,(R Z7448 u108 108),(R u68 Z162 68)⟩,⟨(R u53 Z1030 53),(R Z4763 u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1900 117),Z5447,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u124 Z2694 124),Z6630,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3889,(R Z7657 u95 95),(R u68 Z365 68)⟩,⟨(R Z1203 u32 32),(R Z4884 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u56 Z2044 56),Z5656,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2857 u120 120),Z6841,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z609,Z4285,Z609,Z609⟩,⟨Z1394,Z5163,Z1394,Z1394⟩,⟨Z2318,Z5837,Z2318,Z2318⟩,⟨(R u64 Z3170 64),Z7068,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z811,Z4549,Z811,Z811⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5292,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u79 Z2446 79),Z6294,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3489,(R Z7261 u95 95),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R Z7311 u95 95),(R u1 Z16 1)⟩,⟨Z911,Z4641,Z911,Z911⟩,⟨Z1770,Z5333,Z1770,Z1770⟩,⟨Z2484,Z6389,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z207 65),Z3783,Z7506,(R u65 Z207 65)⟩,⟨Z1093,(R Z4792 u78 78),Z1093,Z1093⟩,⟨Z1950,Z5487,Z1950,Z1950⟩,⟨(R u117 Z2742 117),Z6736,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4025 u78 78),(R Z7723 u108 108),(R u65 Z428 65)⟩,⟨Z1282,Z5073,Z1282,Z1282⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5700,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2929 57),Z6879,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z661,Z4342,Z661,Z661⟩,⟨Z1471,Z5197,Z1471,Z1471⟩,⟨Z2358,Z5990,Z2358,Z2358⟩,⟨(R u64 (R (R Z3287 u32 32) u60 60) 64),Z7114,(R u64 (R (R Z3287 u32 32) u60 60) 64),(R u64 (R (R Z3287 u32 32) u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3593,(R Z7383 u108 108),(R u65 Z34 65)⟩,⟨Z954,Z4672,Z954,Z954⟩,⟨Z1813,Z5382,Z1813,Z1813⟩,⟨Z2560,Z6482,Z2560,Z2560⟩⟩,⟨⟨(R Z279 u78 78),Z3828,(R Z7558 u108 108),(R Z279 u78 78)⟩,⟨Z1119,(R Z4818 u78 78),Z1119,Z1119⟩,⟨Z1990,Z5527,Z1990,Z1990⟩,⟨(R u53 Z2760 53),(R Z6774 u108 108),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z517,Z4157,(R Z7779 u95 95),Z517⟩,⟨Z1315,Z5096,Z1315,Z1315⟩,⟨(R (R u106 Z2187 106) u122 122),Z5737,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 Z3012 57),(R Z6954 u108 108),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z732 79),Z4396,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1517,Z5228,Z1517,Z1517⟩,⟨Z2402,Z6070,Z2402,Z2402⟩,⟨Z3373,Z7149,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3674,Z7424,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z999 68),Z4730,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1854 68),Z5417,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,(R Z6577 u95 95),Z2639,Z2639⟩⟩,⟨⟨Z334,Z3875,(R Z7618 u108 108),Z334⟩,⟨Z1152,(R Z4857 u78 78),Z1152,Z1152⟩,⟨Z2024,Z5564,Z2024,Z2024⟩,⟨(R u53 Z2817 53),Z6802,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z563 4),Z4225,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1349,Z5132,Z1349,Z1349⟩,⟨(R Z2238 u108 108),Z5809,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),Z7047,(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩,⟨⟨Z758,Z4509,Z758,Z758⟩,⟨Z1566,Z5263,Z1566,Z1566⟩,⟨Z2433,Z6202,Z2433,Z2433⟩,⟨Z3446,Z7217,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3730,(R (R Z7456 u95 95) u108 108),(R u68 Z166 68)⟩,⟨(R u53 Z1041 53),(R Z4769 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1909 117),Z5453,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u124 Z2707 124),Z6661,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z372 68),Z3966,Z7675,(R u68 Z372 68)⟩,⟨(R u96 Z1219 96),(R Z4893 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2061,Z5662,Z2061,Z2061⟩,⟨(R u64 (R u56 Z2870 56) 64),Z6845,(R u64 (R u56 Z2870 56) 64),(R u64 (R u56 Z2870 56) 64)⟩⟩,⟨⟨(R u79 Z637 79),Z4293,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u96 Z1421 96),Z5167,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2323,Z5845,Z2323,Z2323⟩,⟨(R (R Z3205 u122 122) u128 128),(R Z7073 u95 95),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4594,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1689 65),Z5302,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u64 Z2457 64),Z6310,(R u64 Z2457 64),(R u64 Z2457 64)⟩,⟨Z3500,Z7279,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,Z7339,(R u65 Z22 65)⟩,⟨Z916,Z4646,Z916,Z916⟩,⟨Z1788,Z5355,Z1788,Z1788⟩,⟨(R (R Z2503 u108 108) u128 128),Z6418,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z3789,(R Z7517 u108 108),(R u65 Z219 65)⟩,⟨Z1101,(R Z4799 u78 78),Z1101,Z1101⟩,⟨Z1966,Z5493,Z1966,Z1966⟩,⟨(R u117 Z2747 117),Z6742,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z440,(R Z4042 u78 78),(R Z7737 u95 95),Z440⟩,⟨Z1299,Z5079,Z1299,Z1299⟩,⟨(R u121 Z2121 121),Z5718,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),Z6895,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z665,Z4364,Z665,Z665⟩,⟨(R Z1495 u95 95),Z5206,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2368,Z5998,Z2368,Z2368⟩,⟨Z3323,(R Z7123 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3611,Z7392,(R u4 (R u1 Z39 1) 4)⟩,⟨Z966,Z4685,Z966,Z966⟩,⟨Z1817,Z5390,Z1817,Z1817⟩,⟨Z2583,(R Z6534 u95 95),Z2583,Z2583⟩⟩,⟨⟨(R Z302 u15 15),Z3832,Z7575,(R Z302 u15 15)⟩,⟨Z1123,(R Z4825 u78 78),Z1123,Z1123⟩,⟨Z2002,Z5535,Z2002,Z2002⟩,⟨(R u117 Z2784 117),Z6781,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u79 Z531 79),Z4165,(R Z7785 u95 95),(R u79 Z531 79)⟩,⟨Z1325,Z5103,Z1325,Z1325⟩,⟨Z2194,Z5746,Z2194,Z2194⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6972,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u79 Z738 79),Z4416,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u96 Z1527 96),Z5247,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2407,Z6109,Z2407,Z2407⟩,⟨Z3386,Z7161,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3680,Z7430,(R u4 Z150 4)⟩,⟨(R u68 Z1008 68),(R Z4752 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1865 u108 108),Z5423,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2659,(R Z6588 u95 95),Z2659,Z2659⟩⟩,⟨⟨(R u4 Z341 4),Z3879,(R Z7638 u108 108),(R u4 Z341 4)⟩,⟨(R Z1176 u95 95),(R Z4874 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2028,Z5570,Z2028,Z2028⟩,⟨(R u53 Z2821 53),Z6819,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z577 68),Z4248,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1364,Z5142,Z1364,Z1364⟩,⟨(R (R Z2263 u42 42) u60 60),Z5818,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7056,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z4521,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨(R u96 Z1643 96),Z5278,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u79 Z2437 79),Z6222,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3456,Z7238,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3738,Z7468,(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),(R Z4775 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1917 117),Z5458,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2725 53),(R Z6682 u108 108),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3985 u78 78),Z7693,(R u68 Z379 68)⟩,⟨(R u57 Z1239 57),Z5057,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2077 u120 120),Z5678,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u64 (R u56 Z2879 56) 64),(R Z6852 u95 95),(R u64 (R u56 Z2879 56) 64),(R u64 (R u56 Z2879 56) 64)⟩⟩,⟨⟨(R u79 Z641 79),Z4309,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u124 Z1430 124),Z5173,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2334,Z5856,Z2334,Z2334⟩,⟨(R u64 Z3220 64),Z7078,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z869,Z4613,Z869,Z869⟩,⟨Z1712,Z5313,Z1712,Z1712⟩,⟨(R u64 Z2462 64),Z6322,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3527,Z7293,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3577,(R Z7353 u95 95),(R u65 Z26 65)⟩,⟨Z928,Z4650,Z928,Z928⟩,⟨Z1794,Z5361,Z1794,Z1794⟩,⟨Z2507,Z6453,Z2507,Z2507⟩⟩,⟨⟨Z249,Z3803,(R Z7533 u95 95),Z249⟩,⟨Z1107,(R Z4805 u78 78),Z1107,Z1107⟩,⟨Z1973,Z5501,Z1973,Z1973⟩,⟨(R u117 Z2752 117),Z6754,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z466 u42 42),(R Z4048 u78 78),(R Z7754 u108 108),(R Z466 u42 42)⟩,⟨Z1305,Z5086,Z1305,Z1305⟩,⟨(R u121 Z2128 121),Z5724,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2944 121),Z6934,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z669,Z4373,Z669,Z669⟩,⟨(R Z1499 u95 95),Z5213,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2379 106),Z6013,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3337,Z7133,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3639,Z7405,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z973 4),Z4690,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),Z5397,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2607 u122 122),Z6545,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨Z310,Z3839,Z7584,Z310⟩,⟨Z1127,(R Z4842 u78 78),Z1127,Z1127⟩,⟨Z2010,Z5551,Z2010,Z2010⟩,⟨(R u117 Z2788 117),Z6787,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z546,Z4182,(R Z7818 u108 108),Z546⟩,⟨(R Z1336 u122 122),Z5108,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2207,Z5794,Z2207,Z2207⟩,⟨(R u121 Z3036 121),Z6986,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 Z746 79),Z4481,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1533,Z5252,Z1533,Z1533⟩,⟨Z2415,Z6138,Z2415,Z2415⟩,⟨Z3422,(R Z7179 u95 95),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3686,Z7441,(R u4 Z156 4)⟩,⟨(R u68 Z1015 68),(R Z4759 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1883 53),Z5430,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2665,(R Z6610 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u4 Z351 4),Z3883,Z7649,(R u4 Z351 4)⟩,⟨(R Z1180 u95 95),(R Z4878 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u56 Z2033 56),Z5579,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u117 Z2845 117),(R Z6834 u108 108),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4257,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1377,Z5157,Z1377,Z1377⟩,⟨(R Z2267 u60 60),Z5826,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7062,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4545,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5285,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨(R u79 Z2442 79),Z6254,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3471,(R Z7248 u95 95),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3756,Z7476,(R u68 Z174 68)⟩,⟨(R u117 Z1065 117),(R Z4779 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1931,Z5474,Z1931,Z1931⟩,⟨(R u53 Z2732 53),Z6717,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4001 u78 78),(R Z7701 u95 95),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5062,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2081 u120 120),Z5686,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z2917 57),Z6865,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z653,Z4314,Z653,Z653⟩,⟨(R u124 Z1435 124),Z5181,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2346,Z5958,Z2346,Z2346⟩,⟨(R (R Z3259 u95 95) u128 128),Z7087,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z885,Z4617,Z885,Z885⟩,⟨(R u106 Z1743 106),Z5319,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u64 Z2468 64),Z6342,(R u64 Z2468 64),(R u64 Z2468 64)⟩,⟨Z3533,(R Z7298 u95 95),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3546,Z7303,(R u1 Z12 1)⟩,⟨Z899,Z4624,Z899,Z899⟩,⟨(R u106 Z1755 106),Z5328,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u64 Z2473 64),Z6374,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3778,Z7498,(R u1 Z186 1)⟩,⟨Z1087,(R Z4787 u78 78),Z1087,Z1087⟩,⟨Z1946,Z5481,Z1946,Z1946⟩,⟨(R u117 Z2739 117),Z6732,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4022 u78 78),Z7719,(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),Z5068,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2099 57),Z5693,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2926 57),(R Z6874 u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z658,Z4337,Z658,Z658⟩,⟨Z1450,Z5193,Z1450,Z1450⟩,⟨Z2352,Z5978,Z2352,Z2352⟩,⟨(R u64 Z3267 64),Z7108,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3586,(R Z7366 u95 95),(R u65 Z31 65)⟩,⟨Z942,Z4669,Z942,Z942⟩,⟨Z1803,Z5368,Z1803,Z1803⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6470,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z275 u78 78),Z3823,Z7553,(R Z275 u78 78)⟩,⟨Z1116,(R Z4814 u78 78),Z1116,Z1116⟩,⟨Z1982,Z5524,Z1982,Z1982⟩,⟨(R u56 (R u53 Z2757 53) 56),Z6769,(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨Z503,Z4141,Z7763,Z503⟩,⟨Z1312,Z5093,Z1312,Z1312⟩,⟨(R (R (R u106 Z2183 106) u108 108) u122 122),Z5732,(R (R (R u106 Z2183 106) u108 108) u122 122),(R (R (R u106 Z2183 106) u108 108) u122 122)⟩,⟨Z2999,Z6949,Z2999,Z2999⟩⟩,⟨⟨Z676,Z4389,Z676,Z676⟩,⟨Z1508,Z5223,Z1508,Z1508⟩,⟨(R u106 Z2391 106),Z6042,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3355,(R Z7141 u95 95),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3665,Z7417,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z984 4),Z4706,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z5407,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,Z6557,Z2623,Z2623⟩⟩,⟨⟨(R u79 Z322 79),Z3868,(R (R Z7600 u95 95) u108 108),(R u79 Z322 79)⟩,⟨Z1137,(R Z4851 u78 78),Z1137,Z1137⟩,⟨Z2020,Z5558,Z2020,Z2020⟩,⟨(R u56 (R u53 Z2808 53) 56),Z6796,(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u4 Z557 4),Z4197,(R Z7843 u108 108),(R u4 Z557 4)⟩,⟨Z1341,Z5127,Z1341,Z1341⟩,⟨Z2233,Z5801,Z2233,Z2233⟩,⟨(R u121 Z3041 121),(R Z7005 u95 95),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),Z4493,(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1544,Z5260,Z1544,Z1544⟩,⟨Z2430,Z6184,Z2430,Z2430⟩,⟨Z3430,Z7209,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3726,Z7449,(R u68 Z163 68)⟩,⟨(R u53 Z1032 53),(R Z4766 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1903 117),Z5448,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2700 124),(R Z6634 u108 108),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3906,Z7670,(R u68 Z366 68)⟩,⟨(R u96 Z1210 96),(R Z4887 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2057,Z5657,Z2057,Z2057⟩,⟨(R u64 (R u56 Z2864 56) 64),Z6842,(R u64 (R u56 Z2864 56) 64),(R u64 (R u56 Z2864 56) 64)⟩⟩,⟨⟨Z618,Z4286,Z618,Z618⟩,⟨(R Z1415 u32 32),Z5164,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2319,Z5838,Z2319,Z2319⟩,⟨(R u64 Z3171 64),Z7070,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4550,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5296,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u79 Z2447 79),Z6298,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3493,(R Z7262 u95 95),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,Z7314,(R u1 Z18 1)⟩,⟨Z913,Z4642,Z913,Z913⟩,⟨Z1776,Z5338,Z1776,Z1776⟩,⟨Z2489,Z6410,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z208 65),Z3784,Z7508,(R u65 Z208 65)⟩,⟨Z1097,(R Z4794 u78 78),Z1097,Z1097⟩,⟨Z1961,Z5488,Z1961,Z1961⟩,⟨(R u117 Z2743 117),Z6737,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4029 u78 78),(R Z7724 u108 108),(R u65 Z430 65)⟩,⟨Z1288,Z5074,Z1288,Z1288⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5701,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z2936 121),Z6887,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z662,Z4344,Z662,Z662⟩,⟨Z1472,Z5199,Z1472,Z1472⟩,⟨Z2362,Z5992,Z2362,Z2362⟩,⟨Z3317,Z7115,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3594,Z7384,(R u4 (R u1 Z36 1) 4)⟩,⟨Z956,Z4673,Z956,Z956⟩,⟨Z1814,Z5383,Z1814,Z1814⟩,⟨Z2576,Z6496,Z2576,Z2576⟩⟩,⟨⟨(R Z280 u78 78),Z3829,Z7561,(R Z280 u78 78)⟩,⟨Z1120,(R Z4819 u78 78),Z1120,Z1120⟩,⟨Z1995,Z5530,Z1995,Z1995⟩,⟨(R u53 Z2761 53),Z6775,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z518 u15 15),Z4158,(R (R Z7782 u95 95) u108 108),(R Z518 u15 15)⟩,⟨Z1317,Z5097,Z1317,Z1317⟩,⟨(R (R (R u106 Z2188 106) u108 108) u122 122),Z5741,(R (R (R u106 Z2188 106) u108 108) u122 122),(R (R (R u106 Z2188 106) u108 108) u122 122)⟩,⟨(R u57 Z3013 57),Z6956,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z733 79),Z4397,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1518,Z5229,Z1518,Z1518⟩,⟨Z2403,Z6078,Z2403,Z2403⟩,⟨Z3382,Z7155,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3675,(R Z7425 u95 95),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1002 68),Z4731,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1857 68),Z5419,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2645,(R Z6578 u95 95),Z2645,Z2645⟩⟩,⟨⟨(R u4 Z335 4),Z3876,Z7620,(R u4 Z335 4)⟩,⟨Z1155,(R Z4858 u78 78),Z1155,Z1155⟩,⟨Z2025,Z5565,Z2025,Z2025⟩,⟨(R u53 Z2818 53),Z6808,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z564 4),Z4226,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1352,Z5136,Z1352,Z1352⟩,⟨(R Z2239 u108 108),Z5810,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128),(R Z7048 u108 108),(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128),(R (R u124 (R (R Z3101 u108 108) u122 122) 124) u128 128)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),Z4510,(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1568,Z5266,Z1568,Z1568⟩,⟨(R u79 Z2434 79),Z6206,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3451,Z7221,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3733,(R Z7457 u95 95),(R u68 Z167 68)⟩,⟨(R u53 Z1043 53),(R Z4770 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1911 117),Z5455,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2715 u120 120),Z6662,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u68 Z373 68),Z3970,(R Z7679 u108 108),(R u68 Z373 68)⟩,⟨(R u96 Z1222 96),(R Z4896 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2065,Z5672,Z2065,Z2065⟩,⟨(R u56 Z2871 56),(R Z6849 u95 95),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R u79 Z638 79),Z4305,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u124 Z1424 124),Z5170,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2325,Z5846,Z2325,Z2325⟩,⟨(R (R Z3206 u122 122) u128 128),Z7075,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4596,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z5305,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z6312,Z2459,Z2459⟩,⟨Z3501,Z7280,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R Z7344 u95 95),(R u65 Z23 65)⟩,⟨Z917,Z4647,Z917,Z917⟩,⟨Z1789,Z5356,Z1789,Z1789⟩,⟨(R Z2504 u128 128),Z6422,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z225,Z3791,(R Z7522 u95 95),Z225⟩,⟨Z1102,(R Z4801 u78 78),Z1102,Z1102⟩,⟨Z1968,Z5494,Z1968,Z1968⟩,⟨(R u117 Z2748 117),(R Z6743 u108 108),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z461,(R Z4044 u78 78),(R Z7738 u95 95),Z461⟩,⟨Z1300,Z5080,Z1300,Z1300⟩,⟨(R u121 Z2123 121),Z5719,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),(R Z6896 u108 108),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z666,Z4365,Z666,Z666⟩,⟨(R Z1496 u95 95),Z5207,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2375 106),Z6002,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3327,Z7125,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3613,Z7398,(R u68 (R u65 Z62 65) 68)⟩,⟨Z967,Z4686,Z967,Z967⟩,⟨Z1818,Z5392,Z1818,Z1818⟩,⟨Z2585,Z6538,Z2585,Z2585⟩⟩,⟨⟨(R Z303 u15 15),Z3833,Z7578,(R Z303 u15 15)⟩,⟨Z1124,(R Z4838 u78 78),Z1124,Z1124⟩,⟨Z2003,Z5537,Z2003,Z2003⟩,⟨(R u117 Z2785 117),Z6782,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z532 79),Z4166,(R (R Z7787 u95 95) u108 108),(R u79 Z532 79)⟩,⟨Z1326,Z5104,Z1326,Z1326⟩,⟨Z2196,Z5752,Z2196,Z2196⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6976,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u79 Z740 79),Z4417,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u96 Z1528 96),Z5249,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2409,Z6110,Z2409,Z2409⟩,⟨Z3412,(R Z7164 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3682,(R Z7435 u95 95),(R u4 Z152 4)⟩,⟨(R u68 Z1010 68),(R Z4753 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,Z5424,Z1871,Z1871⟩,⟨Z2660,(R Z6589 u95 95),Z2660,Z2660⟩⟩,⟨⟨(R u4 Z345 4),Z3880,Z7644,(R u4 Z345 4)⟩,⟨(R Z1177 u95 95),(R Z4875 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2029,Z5571,Z2029,Z2029⟩,⟨(R u53 Z2822 53),(R Z6820 u95 95),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z580 68),Z4249,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1367,Z5143,Z1367,Z1367⟩,⟨(R Z2264 u42 42),Z5821,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7057,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z4525,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u96 Z1644 96),Z5280,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2438,Z6234,Z2438,Z2438⟩,⟨Z3458,Z7242,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3739,(R Z7469 u108 108),(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),(R Z4776 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1919,Z5462,Z1919,Z1919⟩,⟨(R u53 Z2728 53),Z6689,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z384,(R Z3992 u78 78),Z7694,Z384⟩,⟨(R u57 Z1242 57),Z5058,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2078,Z5679,Z2078,Z2078⟩,⟨(R u56 Z2882 56),Z6856,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z644,Z4310,Z644,Z644⟩,⟨(R u96 Z1431 96),Z5176,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2342,Z5862,Z2342,Z2342⟩,⟨(R u64 Z3221 64),Z7079,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z877,Z4614,Z877,Z877⟩,⟨(R Z1736 u42 42),Z5315,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2463,Z6326,Z2463,Z2463⟩,⟨Z3528,Z7295,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,Z7358,(R u65 Z27 65)⟩,⟨Z935,Z4653,Z935,Z935⟩,⟨Z1796,Z5362,Z1796,Z1796⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6454,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z250,Z3805,(R (R Z7534 u95 95) u108 108),Z250⟩,⟨Z1108,(R Z4806 u78 78),Z1108,Z1108⟩,⟨Z1974,Z5502,Z1974,Z1974⟩,⟨Z2753,(R Z6759 u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u106 Z476 106),Z4125,Z7755,(R u106 Z476 106)⟩,⟨Z1308,Z5087,Z1308,Z1308⟩,⟨(R u106 Z2167 106),Z5725,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z6937 u95 95),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z670,Z4374,Z670,Z670⟩,⟨Z1500,Z5215,Z1500,Z1500⟩,⟨(R u106 Z2380 106),Z6016,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3341,Z7134,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3641,(R Z7406 u108 108),Z88⟩,⟨(R u4 Z976 4),Z4692,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1831 4),Z5398,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2608 u122 122),Z6546,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u79 Z315 79),Z3840,(R Z7588 u95 95),(R u79 Z315 79)⟩,⟨Z1128,(R Z4843 u78 78),Z1128,Z1128⟩,⟨Z2011,Z5552,Z2011,Z2011⟩,⟨(R u117 Z2789 117),(R Z6788 u108 108),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4184,Z7820,(R u4 Z548 4)⟩,⟨(R Z1337 u122 122),Z5109,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2210,Z5795,Z2210,Z2210⟩,⟨(R u121 Z3037 121),(R Z6987 u108 108),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z749 79),Z4485,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1535,Z5253,Z1535,Z1535⟩,⟨Z2418,Z6145,Z2418,Z2418⟩,⟨Z3424,(R Z7183 u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3719,(R Z7444 u95 95),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R Z4760 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1885 53),Z5443,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2666,Z6614,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z352 4),Z3884,(R Z7654 u95 95),(R u4 Z352 4)⟩,⟨(R Z1181 u95 95),(R Z4881 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u56 Z2036 56),Z5580,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u117 Z2846 117),Z6835,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z595 u108 108),Z4265,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1389 u95 95),Z5158,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2268 u42 42) u60 60),Z5827,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7063 u108 108),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z793 79),Z4546,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5287,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u79 Z2443 79),Z6256,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3472,Z7253,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z175,Z3757,(R Z7479 u108 108),Z175⟩,⟨(R u117 Z1067 117),(R Z4782 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1937,Z5475,Z1937,Z1937⟩,⟨(R u53 Z2735 53),Z6719,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4005 u78 78),(R Z7702 u95 95),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),Z5064,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2082 u120 120),Z5687,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2918 57),Z6866,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z654,Z4321,Z654,Z654⟩,⟨(R u124 Z1436 124),Z5182,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2347,Z5962,Z2347,Z2347⟩,⟨(R (R Z3260 u95 95) u128 128),Z7091,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z887,Z4618,Z887,Z887⟩,⟨(R u106 Z1746 106),Z5320,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2469,Z6350,Z2469,Z2469⟩,⟨Z3534,Z7299,Z3534,Z3534⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31306 ok31306)
