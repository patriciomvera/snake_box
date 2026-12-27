import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31882 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 139104664527037) (lf 8560172037099036901396) (lf 90119)) (node (lf 105014166282391) (lf 15033475168) (lf 105014166282391) (lf 105014166282391)) (node (lf 9224227824150620029098) (lf 98967723868206) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690001951) (lf 9298276037806919712880) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 7379454317793767374980) (lf 3227943) (lf 846764697184600096) (lf 7379454317793767374980)) (node (lf 15503515811) (lf 1035947769988956250) (lf 15503515811) (lf 15503515811)) (node (lf 56630687948871) (lf 918836584202731578) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454243913) (lf 1130506871300915232) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812111379) (lf 3440993) (lf 118760007204926) (lf 1812111379)) (node (lf 8707709974640019669132) (lf 112155823800348) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879339945998) (lf 126458467762266) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 15906676909) (lf 5903624713299868942348) (lf 15906676909) (lf 15906676909))) (node (node (lf 50029859659787) (lf 10604290078) (lf 50029859659787) (lf 50029859659787)) (node (lf 103916265447603) (lf 125354929586206) (lf 103916265447603) (lf 103916265447603)) (node (lf 1108003719927611542) (lf 8855419053356566134862) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 9224480056518695862450) (lf 6493974567954688507918) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 1204363) (lf 3260675) (lf 8560009908611962896406) (lf 1204363)) (node (lf 10625756950164884652048) (lf 17046683653) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11658617006051033448476) (lf 9371873826633658515502) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 6510338137) (lf 15234859020) (lf 6510338137) (lf 6510338137))) (node (node (lf 80999653353768227677749252) (lf 3178809) (lf 96768029491236) (lf 80999653353768227677749252)) (node (lf 12416524455) (lf 1144039658604183652) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 8043744288718243676218) (lf 1646665) (lf 1646665)) (node (lf 136905372803241) (lf 1130506871703568422) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 83418980732527781374738436) (lf 3375473) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 131403519221903) (lf 1144027563506122780) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101173961) (lf 136354877866086) (lf 15101173961) (lf 15101173961)) (node (lf 17114734831) (lf 6051252709085342334988) (lf 17114734831) (lf 17114734831))) (node (node (lf 981886983751221386) (lf 1080950781048127518) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819308723) (lf 9371873817837565493278) (lf 12819308723) (lf 12819308723)) (node (lf 136903762043081) (lf 1008926169741606996) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980549813) (lf 846754801579950094) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 122887) (lf 3211535) (lf 6936696432321592819738) (lf 122887)) (node (lf 12013838499) (lf 963883578881130574) (lf 12013838499) (lf 12013838499)) (node (lf 1432179320012783646) (lf 123157382692916) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 107598678076773038304280612) (lf 1022425976996937748) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 81604190059559036492267526) (lf 3227973) (lf 11140841510) (lf 81604190059559036492267526)) (node (lf 11745452195) (lf 963857187447488540) (lf 11745452195) (lf 11745452195)) (node (lf 15638143177) (lf 131955086458956) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 1130512370738184252) (lf 1958125) (lf 1958125))) (node (node (lf 118208171548823) (lf 3187075) (lf 118208171548823) (lf 118208171548823)) (node (lf 11215841098488869093392) (lf 1026940568519524380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698602707) (lf 1135019264605585484) (lf 14698602707) (lf 14698602707)) (node (lf 16175177961) (lf 8560136003903971360780) (lf 16175177961) (lf 16175177961))) (node (node (lf 2214830093) (lf 963865986829303854) (lf 2214830093) (lf 2214830093)) (node (lf 1107989974287270054) (lf 9298140884738121613342) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 137453652033690) (lf 1144040757645852756) (lf 137453652033690) (lf 137453652033690)) (node (lf 2089207) (lf 5903651739295679725588) (lf 2089207) (lf 2089207)))) (node (node (node (lf 79791760605869320014184452) (lf 3195163) (lf 107762474844186) (lf 79791760605869320014184452)) (node (lf 6641602578041397330052) (lf 138547391594580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13624729795) (lf 9150566944242804670516) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 16845553686) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3288473615) (lf 3408215) (lf 1044936275599802424) (lf 3288473615)) (node (lf 97318390292621) (lf 102260219002908) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 15301640276) (lf 1679437) (lf 1679437)) (node (lf 7584194661) (lf 16845946950) (lf 7584194661) (lf 7584194661))) (node (node (lf 5973155865) (lf 8926167047) (lf 5973155865) (lf 5973155865)) (node (lf 12550840499) (lf 1144046255204073500) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 9150666036628746534988) (lf 52232641372183) (lf 52232641372183)) (node (lf 111830139851395718072385586) (lf 666610816484802574) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 52231030448159) (lf 12483354682) (lf 52231030448159) (lf 52231030448159)) (node (lf 136901614280857) (lf 117659287601196) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510256157) (lf 9372081014206750490710) (lf 6510256157) (lf 6510256157)) (node (lf 1121531563521933496) (lf 6493992585651732906004) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 548875) (lf 139105000063164) (lf 118757188632596) (lf 548875)) (node (lf 105014032031887) (lf 15436128358) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227823600260169882) (lf 113261375242286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909938767) (lf 1022401787203895308) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1812062219) (lf 3440941) (lf 855771896439357472) (lf 1812062219)) (node (lf 2751782949) (lf 1117012563415990362) (lf 2751782949) (lf 2751782949)) (node (lf 118211393167559) (lf 9150503897146556252218) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642313) (lf 16845635616) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10403094675) (lf 3424613) (lf 8560181070686570725444) (lf 10403094675)) (node (lf 26941189316623) (lf 1080976068271767580) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714439) (lf 139652607492186) (lf 16040714439) (lf 16040714439)) (node (lf 1957999) (lf 7231790286609372577804) (lf 1957999) (lf 1957999))) (node (node (lf 85232590957988797898440714) (lf 927828393717252126) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 103916265447573) (lf 138549069316126) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526963769431) (lf 9371954909019137376334) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121131093) (lf 8560009904213916385294) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1597587) (lf 3514795) (lf 96767089967126) (lf 1597587)) (node (lf 123705863954577) (lf 927853682350473292) (lf 123705863954577) (lf 123705863954577)) (node (lf 139100905971885) (lf 8855419035764380090414) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457315872) (lf 1130507969604599822) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 95117487743115) (lf 3309881) (lf 107763145932836) (lf 95117487743115)) (node (lf 15637749925) (lf 1144040758115811430) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 9371927876426256826426) (lf 5973286981) (lf 5973286981)) (node (lf 9150634525732254580904) (lf 124805710594086) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 83572884127876) (lf 3482023) (lf 83572884127876) (lf 83572884127876)) (node (lf 131404458745999) (lf 125351037141020) (lf 131404458745999) (lf 131404458745999)) (node (lf 16175079625) (lf 138554572243056) (lf 16175079625) (lf 16175079625)) (node (lf 16040911055) (lf 720652912501719052) (lf 16040911055) (lf 16040911055))) (node (node (lf 33537319477275) (lf 1134993976576671774) (lf 33537319477275) (lf 33537319477275)) (node (lf 16577454265) (lf 1026907583170641950) (lf 16577454265) (lf 16577454265)) (node (lf 1117015867454570696) (lf 1135026961187029076) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8523817079) (lf 107761669537806) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1171591) (lf 3178773) (lf 8560009910810986151962) (lf 1171591)) (node (lf 55528894341157) (lf 1026933973664432206) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911243935) (lf 136351522422836) (lf 105015911243935) (lf 105015911243935)) (node (lf 134705812644037) (lf 16845537300) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 113811198713999) (lf 3211591) (lf 103365904662576) (lf 113811198713999)) (node (lf 12550758539) (lf 1035914782559158300) (lf 12550758539) (lf 12550758539)) (node (lf 6107553867) (lf 13825114190) (lf 6107553867) (lf 6107553867)) (node (lf 1941675) (lf 15235252284) (lf 1941675) (lf 1941675))) (node (node (lf 14429642899) (lf 3416479) (lf 14429642899) (lf 14429642899)) (node (lf 132503030849709) (lf 1135026961187029020) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569875) (lf 9298122895628379537484) (lf 14698569875) (lf 14698569875)) (node (lf 1085498367919587504) (lf 104463000387596) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 4093878293) (lf 12080685108) (lf 4093878293) (lf 4093878293)) (node (lf 1107989973884518550) (lf 9371954882630858309662) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 6510305365) (lf 1144050653250650196) (lf 6510305365) (lf 6510305365)) (node (lf 2039929) (lf 693635712783958036) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1384583) (lf 3490079) (lf 10335535130) (lf 1384583)) (node (lf 1368103) (lf 981902375571374166) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 113262180548666) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 1022408385213284378) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 9731956877) (lf 3211609) (lf 104466221613116) (lf 9731956877)) (node (lf 97318390243469) (lf 13825064988) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124496039062568972) (lf 16912449620) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389501029) (lf 16846094424) (lf 8389501029) (lf 8389501029))) (node (node (lf 14563877015) (lf 102263507337244) (lf 14563877015) (lf 14563877015)) (node (lf 1466531) (lf 98966650126366) (lf 1466531) (lf 1466531)) (node (lf 103367511432038389123694614) (lf 981897974504915022) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2007251) (lf 6936651389728249266190) (lf 2007251) (lf 2007251))) (node (node (lf 34636696870927) (lf 1080966174210916410) (lf 34636696870927) (lf 34636696870927)) (node (lf 34638710399003) (lf 126455380754476) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389304397) (lf 8855473103149164445786) (lf 8389304397) (lf 8389304397)) (node (lf 1121530463204868280) (lf 6936768486617095995412) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 77978150488493595035746308) (lf 14093884496544902398014) (lf 6936669408524805292054) (lf 77978150488493595035746308)) (node (lf 855771900802187406) (lf 16643981317) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 68723570860085) (lf 123156980039726) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232909873183) (lf 792710506875322380) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 13624254603) (lf 3457327) (lf 107762877497376) (lf 13624254603)) (node (lf 3288670245) (lf 1026943869403299936) (lf 3288670245) (lf 3288670245)) (node (lf 127007486173379) (lf 8043708259921224646714) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608659625) (lf 1022421580024102948) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 12013723795) (lf 3424615) (lf 1044942872669569092) (lf 12013723795)) (node (lf 91277957943850287122169870) (lf 113255335444508) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405532684431) (lf 138553498501216) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584210991) (lf 81373255860236) (lf 7584210991) (lf 7584210991))) (node (node (lf 120407194820747) (lf 963857190736281630) (lf 120407194820747) (lf 120407194820747)) (node (lf 103915996881045) (lf 9298077834343338311710) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426865689) (lf 9298239990318203011150) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389566517) (lf 7305649321597894688782) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 106501) (lf 3260681) (lf 882787996645490710) (lf 106501)) (node (lf 123156108132496) (lf 981896877879017548) (lf 123156108132496) (lf 123156108132496)) (node (lf 138551150198956) (lf 9298276001523035996206) (lf 138551150198956) (lf 138551150198956)) (node (lf 843875) (lf 16845488142) (lf 843875) (lf 843875))) (node (node (lf 918813498284261508) (lf 3473723) (lf 792724800190939174) (lf 918813498284261508)) (node (lf 1400875) (lf 1144050653250650119) (lf 1400875) (lf 1400875)) (node (lf 1646791) (lf 9298276008120105762874) (lf 1646791) (lf 1646791)) (node (lf 893003) (lf 1022425978875985968) (lf 893003) (lf 893003))) (node (node (lf 1237015) (lf 3473779) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651726) (lf 138546787287068) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1080977173958426768) (lf 139654889193596) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16040714415) (lf 7010501415318493364236) (lf 16040714415) (lf 16040714415))) (node (node (lf 1946378261) (lf 11543830572) (lf 1946378261) (lf 1946378261)) (node (lf 12819259559) (lf 8412679154799943008286) (lf 12819259559) (lf 12819259559)) (node (lf 9150593986187843141784) (lf 1135030259721961556) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 8523800663) (lf 118756785979406) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 139271) (lf 3326229) (lf 747682206847385626) (lf 139271)) (node (lf 88255274414894044227608580) (lf 1135020364721520718) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 981883680853753908) (lf 17114325167) (lf 17114325167)) (node (lf 134705543946405) (lf 1022408384944848918) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 6420178585566483398790) (lf 3162443) (lf 882802290296651824) (lf 6420178585566483398790)) (node (lf 26941055082509) (lf 11543085084) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 126457662455886) (lf 14698520779) (lf 14698520779)) (node (lf 1958059) (lf 16845881406) (lf 1958059) (lf 1958059))) (node (node (lf 1677910037) (lf 3359103) (lf 1677910037) (lf 1677910037)) (node (lf 1080961229026328744) (lf 1080989262411497500) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5973385237) (lf 9298140910026889052236) (lf 5973385237) (lf 5973385237)) (node (lf 958515) (lf 891789698342109196) (lf 958515) (lf 958515))) (node (node (lf 18144022454287) (lf 98961684070407) (lf 18144022454287) (lf 18144022454287)) (node (lf 1405189058262794264) (lf 9298194927933650157598) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6107603021) (lf 9298140915524447191126) (lf 6107603021) (lf 6107603021)) (node (lf 13872496543863466033208) (lf 6493974571253223391252) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1384581) (lf 3277089) (lf 7010501426313609642016) (lf 1384581)) (node (lf 10847144907794660253702) (lf 1117010364258517078) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 97926681115943860034904068) (lf 123157785346106) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394310) (lf 1022421579353014298) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 10805715085) (lf 3440987) (lf 891816086621175868) (lf 10805715085)) (node (lf 130304007577741) (lf 15033171996) (lf 130304007577741) (lf 130304007577741)) (node (lf 15906480325) (lf 125358687682646) (lf 15906480325) (lf 15906480325)) (node (lf 8389500973) (lf 15571116136) (lf 8389500973) (lf 8389500973))) (node (node (lf 12416458905) (lf 1105948) (lf 12416458905) (lf 12416458905)) (node (lf 1482805) (lf 9297996769550045495326) (lf 1482805) (lf 1482805)) (node (lf 135804250415255) (lf 8043744299713359953998) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023635) (lf 82472901722126) (lf 2023635) (lf 2023635))) (node (node (lf 52228882882575) (lf 13825515598) (lf 52228882882575) (lf 52228882882575)) (node (lf 94905178115550791936065562) (lf 139649520484396) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12839366270349736509468) (lf 9372063002007264231514) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 1007707) (lf 7010609506107596963860) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 1597573) (lf 1148555360443678910) (lf 84672461881366) (lf 1597573)) (node (lf 53328528793629) (lf 16912449541) (lf 53328528793629) (lf 53328528793629)) (node (lf 33538661785629) (lf 136351119769646) (lf 33538661785629) (lf 33538661785629)) (node (lf 69825364418591) (lf 1022421578413490188) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 11476885643) (lf 3260721) (lf 10738188320) (lf 11476885643)) (node (lf 7046832169) (lf 1035953267547095140) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 981886979388637242) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915945) (lf 15235055652) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7748434236364146507923) (lf 3457387) (lf 14496284760) (lf 7748434236364146507923)) (node (lf 105015240155303) (lf 1026933971449659420) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101190345) (lf 136354743648356) (lf 15101190345) (lf 15101190345)) (node (lf 8523735119) (lf 82472767504396) (lf 8523735119) (lf 8523735119))) (node (node (lf 837756402512576650) (lf 1026907585385365534) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9002857885867424759956) (lf 8265069173412979130398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103972048137830297449857048) (lf 1080981565829988436) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16980582645) (lf 91268994875406) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1155205) (lf 3195149) (lf 1044917583902130198) (lf 1155205)) (node (lf 2617548835) (lf 1135019265209892940) (lf 2617548835) (lf 2617548835)) (node (lf 34638576082975) (lf 113261777895476) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859747) (lf 1022408384810631188) (lf 1859747) (lf 1859747))) (node (node (lf 1171471) (lf 3309887) (lf 101166210285606) (lf 1171471)) (node (lf 11745468587) (lf 837756396002066460) (lf 11745468587) (lf 11745468587)) (node (lf 14564270277) (lf 119860458373196) (lf 14564270277) (lf 14564270277)) (node (lf 909355) (lf 16845766704) (lf 909355) (lf 909355))) (node (node (lf 10256777031044749778950) (lf 3408249) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 62125695688749) (lf 1117010363385823260) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 1008918473160163404) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 96766418878476) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 18143888187405) (lf 1026915281966759980) (lf 18143888187405) (lf 18143888187405)) (node (lf 16577454247) (lf 8265123216608507674654) (lf 16577454247) (lf 16577454247)) (node (lf 52232909905995) (lf 1135032458745249876) (lf 52232909905995) (lf 52232909905995)) (node (lf 16712130775) (lf 5903633724897170210836) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 204817) (lf 3277079) (lf 103364428267546) (lf 204817)) (node (lf 125906229436579) (lf 119855693643860) (lf 125906229436579) (lf 125906229436579)) (node (lf 5033730115) (lf 1144013269855010868) (lf 5033730115) (lf 5033730115)) (node (lf 9003056068993060733092) (lf 1022435872735952918) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7600842271574514024582) (lf 3457359) (lf 11811930160) (lf 7600842271574514024582)) (node (lf 90673421238059478307651596) (lf 12080021532) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893197963) (lf 139651802185806) (lf 13893197963) (lf 13893197963)) (node (lf 2056363) (lf 1022435875957178438) (lf 2056363) (lf 2056363))) (node (node (lf 2214797333) (lf 3473791) (lf 2214797333) (lf 2214797333)) (node (lf 1466419) (lf 1117019159478976540) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 9298185946023162839116) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 5534689832924518449166) (lf 974899) (lf 974899))) (node (node (lf 34636831121431) (lf 1135006071070359604) (lf 34636831121431) (lf 34636831121431)) (node (lf 16711622837) (lf 102266124582956) (lf 16711622837) (lf 16711622837)) (node (lf 6107537437) (lf 8486529212276024311894) (lf 6107537437) (lf 6107537437)) (node (lf 136905641238745) (lf 7231844334202947633172) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1646737) (lf 3260709) (lf 96767761055776) (lf 1646737)) (node (lf 127005338443943) (lf 1008926172224684122) (lf 127005338443943) (lf 127005338443943)) (node (lf 1026932878448541828) (lf 136351925076026) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1908841) (lf 137999044821018) (lf 1908841) (lf 1908841))) (node (node (lf 1319057) (lf 3342685) (lf 127555966140476) (lf 1319057)) (node (lf 6936768500368374268044) (lf 16643981340) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062962225558880396) (lf 138552827412566) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177933) (lf 6051171644292049518604) (lf 16175177933) (lf 16175177933))) (node (node (lf 1269787) (lf 138547391594524) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 10603888670) (lf 31339638464533) (lf 31339638464533)) (node (lf 972895731106496662) (lf 9298122896727891165262) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056371) (lf 7231817309306648477710) (lf 2056371) (lf 2056371))) (node (node (lf 88521357615255) (lf 14362386518) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399648923) (lf 1080958476085788716) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825498701915) (lf 9298240002412830916708) (lf 69825498701915) (lf 69825498701915)) (node (lf 2056411) (lf 7231979442191768993812) (lf 2056411) (lf 2056411)))))) (node (node (node (node (node (lf 548871) (lf 139105000128748) (lf 107762072190996) (lf 548871)) (node (lf 105014166282383) (lf 15033491552) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150620029082) (lf 102266258800686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701903) (lf 1022395190134030348) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 1138699) (lf 3260711) (lf 8560136014899087638560) (lf 1138699)) (node (lf 15503581351) (lf 1080983766262743130) (lf 15503581351) (lf 15503581351)) (node (lf 98530627489893313900199942) (lf 7896125300132025040954) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642341) (lf 124805307940896) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1812127763) (lf 3514795) (lf 12751454270) (lf 1812127763)) (node (lf 8707709976289488437388) (lf 963882476215304220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920488879339913230) (lf 131956025983066) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16980484301) (lf 6051198665889813790732) (lf 16980484301) (lf 16980484301))) (node (node (lf 50031738740763) (lf 10604306462) (lf 50031738740763) (lf 50031738740763)) (node (lf 101716973740197) (lf 126454441230366) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 9150566958536455831630) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 7010483402019495477262) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1335435) (lf 3293443) (lf 87970996813846) (lf 1335435)) (node (lf 10625756950164884619280) (lf 17046741118) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 103916399665325) (lf 1080959575597416494) (lf 103916399665325) (lf 103916399665325)) (node (lf 6510338081) (lf 16845471756) (lf 6510338081) (lf 6510338081))) (node (node (lf 81000833945388945089052676) (lf 3211577) (lf 8560118002699601379364) (lf 81000833945388945089052676)) (node (lf 15637749927) (lf 1144039658738401380) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 9298122885732774887482) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052579048063176) (lf 1022421580158320678) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 83418980840614172431630340) (lf 3408241) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015105904783) (lf 117653516222492) (lf 105015105904783) (lf 105015105904783)) (node (lf 16175079629) (lf 138553901154406) (lf 16175079629) (lf 16175079629)) (node (lf 16175194319) (lf 6493974566855176880140) (lf 16175194319) (lf 16175194319))) (node (node (lf 8043618172539877081226) (lf 1116979577932939294) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416606359) (lf 963857187447930910) (lf 12416606359) (lf 12416606359)) (node (lf 136903762043033) (lf 1026940568519524436) (lf 136903762043033) (lf 136903762043033)) (node (lf 16443547829) (lf 103363622961166) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 188423) (lf 3244303) (lf 7010483408616565243930) (lf 188423)) (node (lf 11476983971) (lf 981897977390645326) (lf 11476983971) (lf 11476983971)) (node (lf 12819325103) (lf 125356405981236) (lf 12819325103) (lf 12819325103)) (node (lf 107598678058756990325784612) (lf 124804502634516) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 81605370651179753903570950) (lf 3260741) (lf 8560118009296671146032) (lf 81605370651179753903570950)) (node (lf 12550791339) (lf 981871586225405980) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 136353133035596) (lf 1663051) (lf 1663051)) (node (lf 1941731) (lf 103360737558588) (lf 1941731) (lf 1941731))) (node (node (lf 14429659287) (lf 3219847) (lf 14429659287) (lf 14429659287)) (node (lf 11216124826914660876304) (lf 1035947767908483100) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134467) (lf 1144026463994544204) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856689) (lf 103363488743436) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 4093911069) (lf 1008901983103090734) (lf 4093911069) (lf 4093911069)) (node (lf 1107989974287270038) (lf 9371927861033094037534) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 137453651968154) (lf 1117024657037197396) (lf 137453651968154) (lf 137453651968154)) (node (lf 16577781975) (lf 6493947549655459119124) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1106053) (lf 3244315) (lf 891797394923503642) (lf 1106053)) (node (lf 8412490009117514285188) (lf 138547525812308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 9298185932829023305780) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 1022405086678351898) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 2214731789) (lf 3424599) (lf 12348801080) (lf 2214731789)) (node (lf 103915460059301) (lf 1135009369000722460) (lf 103915460059301) (lf 103915460059301)) (node (lf 5167996997) (lf 15435874388) (lf 5167996997) (lf 5167996997)) (node (lf 8389533805) (lf 118753900347480) (lf 8389533805) (lf 8389533805))) (node (node (lf 10268893333) (lf 117656670355463) (lf 10268893333) (lf 10268893333)) (node (lf 12148170915) (lf 1144050653250650140) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 9372026965513663807564) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 81373390077966) (lf 2023669) (lf 2023669))) (node (node (lf 17044242358287) (lf 918836587491065914) (lf 17044242358287) (lf 17044242358287)) (node (lf 1116994424494424216) (lf 119858310889516) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8389402701) (lf 9298167939321234718810) (lf 8389402701) (lf 8389402701)) (node (lf 1121531563521802424) (lf 7010501419716539875348) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 286739) (lf 2089087) (lf 9932881940) (lf 286739)) (node (lf 105014031999119) (lf 15436144742) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548349) (lf 11677630510) (lf 1548349) (lf 1548349)) (node (lf 69825364451415) (lf 1022405085738827788) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 9597722763) (lf 3457325) (lf 8560145022098342395936) (lf 9597722763)) (node (lf 3288670247) (lf 1135026961791287386) (lf 3288670247) (lf 3288670247)) (node (lf 127007486189767) (lf 9298077849736501100602) (lf 127007486189767) (lf 127007486189767)) (node (lf 66528037642281) (lf 1022408385884373028) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 12013707411) (lf 3457381) (lf 108864805060676) (lf 12013707411)) (node (lf 34637904994319) (lf 1117004865827602460) (lf 34637904994319) (lf 34637904994319)) (node (lf 13893165199) (lf 125359358771296) (lf 13893165199) (lf 13893165199)) (node (lf 7584211047) (lf 7969660049559096819724) (lf 7584211047) (lf 7584211047))) (node (node (lf 102815008776339) (lf 86870344761374) (lf 102815008776339) (lf 102815008776339)) (node (lf 134702859493557) (lf 139648580960286) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526426882121) (lf 9150611994532729618510) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121131061) (lf 87970459942926) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1597603) (lf 3383707) (lf 846759199626461206) (lf 1597603)) (node (lf 88521290481808) (lf 112159112200268) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916332548268) (lf 9150566940944269787182) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101272225) (lf 137998239514638) (lf 15101272225) (lf 15101272225))) (node (node (lf 112711552835723) (lf 3359035) (lf 11006623780) (lf 112711552835723)) (node (lf 12416589993) (lf 1144046255673950320) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 8486529196882861523002) (lf 7047028805) (lf 7047028805)) (node (lf 9150666052579047833768) (lf 1044959919260631078) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 810731505810817156) (lf 3359091) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7010555477762724118670) (lf 126450682986524) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16175079569) (lf 139654083887216) (lf 16175079569) (lf 16175079569)) (node (lf 16040911023) (lf 8560009903114404757516) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214830107) (lf 1144001175697211422) (lf 2214830107) (lf 2214830107)) (node (lf 12416508055) (lf 1134993975838146590) (lf 12416508055) (lf 12416508055)) (node (lf 1008925627905540248) (lf 1144034160575987796) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147495) (lf 891790797853736974) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1237127) (lf 3195157) (lf 87971265249306) (lf 1237127)) (node (lf 88253503491431971867082756) (lf 1035941172919189582) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140200551866543) (lf 138550545711156) (lf 140200551866543) (lf 140200551866543)) (node (lf 134705812644005) (lf 1022401787874983958) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 96217938911371) (lf 3260743) (lf 7969849220534656024624) (lf 96217938911371)) (node (lf 6862972516324592599178) (lf 1116979577059786780) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99739700883462732043010058) (lf 117661569302606) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1958115) (lf 16845865020) (lf 1958115) (lf 1958115))) (node (node (lf 14429708439) (lf 3441021) (lf 14429708439) (lf 14429708439)) (node (lf 132503030833321) (lf 1144034160575987740) (lf 132503030833321) (lf 132503030833321)) (node (lf 981902380672499858) (lf 8265123241897275113548) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974965) (lf 7305793435686459179020) (lf 974965) (lf 974965))) (node (node (lf 4093878285) (lf 12080701492) (lf 4093878285) (lf 4093878285)) (node (lf 1515577) (lf 8486529181489698734110) (lf 1515577) (lf 1515577)) (node (lf 6510305357) (lf 1144052852273938516) (lf 6510305357) (lf 6510305357)) (node (lf 66527500640313) (lf 8559982885914686996500) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1646727) (lf 3178785) (lf 127553684439066) (lf 1646727)) (node (lf 10846892702916925472774) (lf 1008923973201428566) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 55531042021443) (lf 12482936890) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608413863) (lf 1022413882771505178) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10805715087) (lf 3277145) (lf 882808887366418492) (lf 10805715087)) (node (lf 130304007577765) (lf 688156) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980293) (lf 17046683732) (lf 13758980293) (lf 13758980293)) (node (lf 7315693645) (lf 127558583386206) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805780629) (lf 229381) (lf 10805780629) (lf 10805780629)) (node (lf 1466515) (lf 8412526032412612132894) (lf 1466515) (lf 1466515)) (node (lf 119311441748167) (lf 1080977167783460942) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007219) (lf 7231799294908138962958) (lf 2007219) (lf 2007219))) (node (node (lf 52228882915343) (lf 1135009369739460666) (lf 52228882915343) (lf 52228882915343)) (node (lf 94905178124558541550665770) (lf 131952938975276) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 5704884253) (lf 9150621008329054142554) (lf 5704884253) (lf 5704884253)) (node (lf 2056315) (lf 7010555462912068419604) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1138821) (lf 14093884496544365527102) (lf 7231817313704694988822) (lf 1138821)) (node (lf 855771900802154638) (lf 16644087928) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 33539064438813) (lf 125356003328046) (lf 33539064438813) (lf 33539064438813)) (node (lf 69825364451359) (lf 1022413881831981068) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 10403045515) (lf 3178801) (lf 972865486751203360) (lf 10403045515)) (node (lf 3825541157) (lf 1135030260460388448) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 8855364999165921312826) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803303) (lf 1022425978070679588) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14161207443) (lf 3457383) (lf 13154107460) (lf 14161207443)) (node (lf 91277957943849737030778894) (lf 963883575726948380) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071970524325265550) (lf 139653010145376) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523735143) (lf 5903633720499123699724) (lf 8523735143) (lf 8523735143))) (node (node (lf 120409073901723) (lf 981871589245796382) (lf 120409073901723) (lf 120409073901723)) (node (lf 134702322458773) (lf 927828390294700062) (lf 134702322458773) (lf 134702322458773)) (node (lf 103971162662587912732344344) (lf 9372062995410194464846) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564565) (lf 8560027918612425900046) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 172037) (lf 3293449) (lf 8560172038198548529174) (lf 172037)) (node (lf 1008894837821472912) (lf 1008918475643289676) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1135011022429913260) (lf 102266661453876) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1876195) (lf 1022399588717477908) (lf 1876195) (lf 1876195))) (node (node (lf 7527046280383705464964) (lf 3522875) (lf 8560081975002093977638) (lf 7527046280383705464964)) (node (lf 3154485291) (lf 1144052852743716988) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 113263388508236) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 124806381682736) (lf 892971) (lf 892971))) (node (node (lf 10256524826167014998022) (lf 3539315) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 8781505959783715618958) (lf 139646433132572) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1080987069697327248) (lf 8043708269816829296716) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 9372026984762097385646) (lf 90169349013516) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 33537051025421) (lf 918828890909671468) (lf 33537051025421) (lf 33537051025421)) (node (lf 12819259543) (lf 8855401012569777553438) (lf 12819259543) (lf 12819259543)) (node (lf 1117015867454455960) (lf 1035953265466703956) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 7986798679) (lf 9530228750) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 204807) (lf 3162391) (lf 792718203121172506) (lf 204807)) (node (lf 95119098552483) (lf 1144027563976278094) (lf 95119098552483) (lf 95119098552483)) (node (lf 17114325151) (lf 1080962874132299828) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041039229124) (lf 1022413882503069718) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 7600770206283894702214) (lf 3457357) (lf 107763951239216) (lf 7600770206283894702214)) (node (lf 33538393350157) (lf 94563637493788) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 131955220676686) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 1022425980218163268) (lf 1859787) (lf 1859787))) (node (node (lf 2214797335) (lf 3383707) (lf 2214797335) (lf 2214797335)) (node (lf 1080961229026328720) (lf 1117018059967332380) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972254741) (lf 9371927886321861476428) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007735) (lf 118756651761676) (lf 1007735) (lf 1007735))) (node (node (lf 34636831121435) (lf 963869285229969460) (lf 34636831121435) (lf 34636831121435)) (node (lf 11511308765289616048152) (lf 9372080983420424912926) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 8389353557) (lf 9371927891819419615318) (lf 8389353557) (lf 8389353557)) (node (lf 113643491687329514818043960) (lf 6789122476433113088020) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1646725) (lf 3178789) (lf 90170691190816) (lf 1646725)) (node (lf 11342766243) (lf 1135024762768031830) (lf 11342766243) (lf 11342766243)) (node (lf 918844288368394372) (lf 125356808634426) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076870068535266394278) (lf 1130507970409906202) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 11879456909) (lf 3473755) (lf 108864268189756) (lf 11879456909)) (node (lf 103915460010125) (lf 15301640220) (lf 103915460010125) (lf 103915460010125)) (node (lf 13758931085) (lf 126458199326806) (lf 13758931085) (lf 13758931085)) (node (lf 7315497005) (lf 16846225512) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563942553) (lf 113258623778844) (lf 14563942553) (lf 14563942553)) (node (lf 31339638579237) (lf 9371783745845017919518) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211661586583) (lf 8265105228598277226574) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023603) (lf 5903651735997144842254) (lf 2023603) (lf 2023603))) (node (node (lf 52231030431767) (lf 13825531982) (lf 52231030431767) (lf 52231030431767)) (node (lf 94905178124557991190806554) (lf 7896125292435443646508) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12839492374438240485404) (lf 9372081016405773746266) (lf 12839492374438240485404) (lf 12839492374438240485404)) (node (lf 1007675) (lf 846758100114833428) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 1138823) (lf 140204511772862) (lf 6789122477532624715798) (lf 1138823)) (node (lf 10625473221738958618640) (lf 16912523388) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570810925) (lf 138550143057966) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825364353055) (lf 1022425976460066828) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 13624369291) (lf 3309873) (lf 127554087092256) (lf 13624369291)) (node (lf 7046897705) (lf 1035953267681312868) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 1080966172667183162) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803301) (lf 16845668388) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1220629) (lf 3506539) (lf 15570108510) (lf 1220629)) (node (lf 97318524477583) (lf 1080977167783411740) (lf 97318524477583) (lf 97318524477583)) (node (lf 16175079631) (lf 138553766936676) (lf 16175079631) (lf 16175079631)) (node (lf 8523735087) (lf 693631314737446924) (lf 8523735087) (lf 8523735087))) (node (node (lf 981871590588432522) (lf 1026907585519583262) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 9002839869819446395028) (lf 8855364983772758523934) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509769) (lf 1117010363385823316) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712114405) (lf 792711606051405838) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1220741) (lf 3244301) (lf 10067099670) (lf 1220741)) (node (lf 3422855203) (lf 1144026464464650316) (lf 3422855203) (lf 3422855203)) (node (lf 69823216705583) (lf 12080283700) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 1022413882368851988) (lf 1876069) (lf 1876069))) (node (node (lf 25840603766799) (lf 3350935) (lf 103365233573926) (lf 25840603766799)) (node (lf 11611234467) (lf 10603446300) (lf 11611234467) (lf 11611234467)) (node (lf 15638012101) (lf 123158993305676) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 1022420481854636088) (lf 811051) (lf 811051))) (node (node (lf 10256777031044682629126) (lf 3424633) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 62125695688745) (lf 1135024762163740700) (lf 62125695688745) (lf 62125695688745)) (node (lf 5839167571) (lf 1026932871938080844) (lf 5839167571) (lf 5839167571)) (node (lf 1657386792662171696) (lf 101164465455116) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 33537319477269) (lf 1144008872278605868) (lf 33537319477269) (lf 33537319477269)) (node (lf 16577454231) (lf 8412697169198452523038) (lf 16577454231) (lf 16577454231)) (node (lf 52232909905947) (lf 1080990361923141716) (lf 52232909905947) (lf 52232909905947)) (node (lf 2040055) (lf 6789077440436839301140) (lf 2040055) (lf 2040055)))) (node (node (node (lf 335889) (lf 3293463) (lf 855768597904474138) (lf 335889)) (node (lf 99517413531813) (lf 125353251864660) (lf 99517413531813) (lf 99517413531813)) (node (lf 13356277955) (lf 8412697181293080428596) (lf 13356277955) (lf 13356277955)) (node (lf 9003074083391570215076) (lf 124804636852246) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187857) (lf 3490127) (lf 127555160834096) (lf 1187857)) (node (lf 90673421238057828838834188) (lf 98961684070428) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504387) (lf 14362001492) (lf 14698504387) (lf 14698504387)) (node (lf 1663147) (lf 124807858077766) (lf 1663147) (lf 1663147))) (node (node (lf 3825410069) (lf 3506559) (lf 3825410069) (lf 3825410069)) (node (lf 3959857203) (lf 1135033558256893980) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 8855473095452583051340) (lf 52232775721031) (lf 52232775721031)) (node (lf 811091) (lf 5682263785514463297550) (lf 811091) (lf 811091))) (node (node (lf 52229017165847) (lf 1135006071204577332) (lf 52229017165847) (lf 52229017165847)) (node (lf 16711622825) (lf 112161729380396) (lf 16711622825) (lf 16711622825)) (node (lf 8389353501) (lf 9150611998930776129622) (lf 8389353501) (lf 8389353501)) (node (lf 136905641107641) (lf 720657310548230164) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1384601) (lf 3309861) (lf 6936804522011184791584) (lf 1384601)) (node (lf 15503532199) (lf 1008926172358901850) (lf 15503532199) (lf 15503532199)) (node (lf 1026932878649892996) (lf 138550948364346) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243941) (lf 1044959918455324698) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1450129) (lf 3318163) (lf 882809986878046270) (lf 1450129)) (node (lf 8707709976289488486564) (lf 16912449564) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 139652339056726) (lf 1695823) (lf 1695823)) (node (lf 16175177901) (lf 6493893502061884063756) (lf 16175177901) (lf 16175177901))) (node (node (lf 32437673631771) (lf 139646903238684) (lf 32437673631771) (lf 32437673631771)) (node (lf 33538661720085) (lf 117658348077086) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108004270019068054) (lf 9371909873022863589454) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1859795) (lf 693632414249074702) (lf 1859795) (lf 1859795))) (node (node (lf 88521357615247) (lf 14362402902) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399583387) (lf 1135001672419541036) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690034719) (lf 9298276031209849946212) (lf 53332690034719) (lf 53332690034719)) (node (lf 2056379) (lf 8560145015501272629268) (lf 2056379) (lf 2056379)))))) (node (node (node (node (node (lf 155659) (lf 1139548161054703804) (lf 8560181044298291658772) (lf 155659)) (node (lf 87421577519247) (lf 15301910628) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227824150619963546) (lf 9297996778346138517550) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332689936415) (lf 1022398488668962828) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 1006739467) (lf 3309863) (lf 103364830920736) (lf 1006739467)) (node (lf 8486285992611741450374) (lf 1080983766396960858) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217785703672605851654) (lf 8043699252721969889338) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454227529) (lf 137999447474208) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3422740499) (lf 3375461) (lf 127556100358206) (lf 3422740499)) (node (lf 1433647) (lf 981896874993221660) (lf 1433647) (lf 1433647)) (node (lf 100949364644899552838074382) (lf 136354072559706) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484269) (lf 6493920523659648335884) (lf 16980484269) (lf 16980484269))) (node (node (lf 50031738707979) (lf 918821194328277022) (lf 50031738707979) (lf 50031738707979)) (node (lf 103915996995749) (lf 131951999451166) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332287348821) (lf 9298140911126400680014) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389599349) (lf 7231844330904412749838) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597579) (lf 3326211) (lf 90170020102166) (lf 1597579)) (node (lf 10625756950164750401552) (lf 17046683655) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 139100906021045) (lf 1135002771931168814) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690018337) (lf 1130488178395004942) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 81000834017446539126980612) (lf 3227961) (lf 103365099356196) (lf 81000834017446539126980612)) (node (lf 11879653541) (lf 1080990363332509798) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 8855419042361449857082) (lf 5973286983) (lf 5973286983)) (node (lf 9150666052579048063144) (lf 1022424878693253158) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 83418980840616371656237060) (lf 3441009) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105015105872015) (lf 119852807913500) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101173905) (lf 139653412798566) (lf 15101173905) (lf 15101173905)) (node (lf 16175194287) (lf 6936696424625011425292) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143888236565) (lf 1116979578067157022) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819308711) (lf 981871586225848350) (lf 12819308711) (lf 12819308711)) (node (lf 136904298930377) (lf 1080983764853276756) (lf 136904298930377) (lf 136904298930377)) (node (lf 1135043461982748852) (lf 855762000834707470) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 319495) (lf 3260687) (lf 7231844337501482516506) (lf 319495)) (node (lf 8338730055520019054755) (lf 981897977524863054) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325087) (lf 126455917625396) (lf 12819325087) (lf 12819325087)) (node (lf 107598678076771388835266596) (lf 1044959918052671508) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 96217938927759) (lf 3342661) (lf 101166881374256) (lf 96217938927759)) (node (lf 11745452171) (lf 1008893184392282140) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 138552156323916) (lf 5302231115) (lf 5302231115)) (node (lf 2056429) (lf 1044959920737026108) (lf 2056429) (lf 2056429))) (node (node (lf 10671546515) (lf 3375485) (lf 10671546515) (lf 10671546515)) (node (lf 97318524526761) (lf 1080983764853276700) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430134419) (lf 8043744298613848326220) (lf 14430134419) (lf 14430134419)) (node (lf 16175177905) (lf 7231979437793722482700) (lf 16175177905) (lf 16175177905))) (node (node (lf 33537050976269) (lf 1116988373152940039) (lf 33537050976269) (lf 33537050976269)) (node (lf 1107986675349635222) (lf 8412724190796216795166) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1126020317460381850) (lf 1135039055815114836) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2023655) (lf 6936669407425293664276) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1187975) (lf 3277083) (lf 118757591285786) (lf 1187975)) (node (lf 8412526037914533249156) (lf 139646903238740) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161633475) (lf 9298194940028278063156) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563297027211302) (lf 1130491477735243802) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 3288473613) (lf 3473751) (lf 127555697705016) (lf 3288473613)) (node (lf 103915460059277) (lf 1144016568389681180) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167996941) (lf 16107044948) (lf 5167996941) (lf 5167996941)) (node (lf 7584194637) (lf 124809066037336) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805780631) (lf 136348368306183) (lf 10805780631) (lf 10805780631)) (node (lf 12148170899) (lf 1144052852273938460) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 9372081008709192351820) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056437) (lf 5682272792713718054926) (lf 2056437) (lf 2056437))) (node (node (lf 34636696870935) (lf 918836587625283642) (lf 34636696870935) (lf 34636696870935)) (node (lf 1531963) (lf 123156845821996) (lf 1531963) (lf 1531963)) (node (lf 6510190621) (lf 9371954915616207143002) (lf 6510190621) (lf 6510190621)) (node (lf 9187586568371679461560) (lf 90169885884436) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 548883) (lf 14093884496544902529118) (lf 127553281785876) (lf 548883)) (node (lf 720663361889681550) (lf 16107217008) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 33539064504365) (lf 117659421818926) (lf 33539064504365) (lf 33539064504365)) (node (lf 52232909938719) (lf 1022407284762116108) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 10403029131) (lf 3522861) (lf 104464342564896) (lf 10403029131)) (node (lf 3825541159) (lf 1135026961925505114) (lf 3825541159) (lf 3825541159)) (node (lf 127008023060679) (lf 9371864826031473524794) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404901) (lf 1022418281489170468) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 14161191059) (lf 3539301) (lf 8560262135479863541828) (lf 14161191059)) (node (lf 34637770711055) (lf 1135019264605519900) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040714383) (lf 131956428636256) (lf 16040714383) (lf 16040714383)) (node (lf 8523751535) (lf 666609716973174796) (lf 8523751535) (lf 8523751535))) (node (node (lf 120407194820755) (lf 86870478979102) (lf 120407194820755) (lf 120407194820755)) (node (lf 101716973625493) (lf 918821191039942686) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769429) (lf 9298194954321929224270) (lf 66526963769429) (lf 66526963769429)) (node (lf 8389566565) (lf 6125057700878335901710) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 7158066364012550996100) (lf 3178761) (lf 103364159832086) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 112159246417996) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1135011022429913260) (lf 9298140893534214635566) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101264032) (lf 1044959917650018318) (lf 15101264032) (lf 15101264032))) (node (node (lf 112711552868493) (lf 3391803) (lf 127554355527716) (lf 112711552868493)) (node (lf 15637815465) (lf 1144046255808168048) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 9298194943326812946490) (lf 7047159881) (lf 7047159881)) (node (lf 9150666052578913616040) (lf 15235072038) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 98966046916740) (lf 3391859) (lf 98966046916740) (lf 98966046916740)) (node (lf 8781505959783715651750) (lf 131948912214044) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069697327304) (lf 138555109113976) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 17114718415) (lf 87970325725196) (lf 17114718415) (lf 17114718415))) (node (node (lf 15944730714125) (lf 1144001175831429150) (lf 15944730714125) (lf 15944730714125)) (node (lf 16577405095) (lf 8043744273325080887326) (lf 16577405095) (lf 16577405095)) (node (lf 1117015867454570648) (lf 1026943867054456916) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121147479) (lf 108861181181966) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1368199) (lf 3277077) (lf 738675007592628250) (lf 1368199)) (node (lf 88255274378863047984037892) (lf 1080977169192976462) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866527) (lf 139650057355316) (lf 140200551866527) (lf 140200551866527)) (node (lf 128108474179749) (lf 1130488178931875862) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 113810124955787) (lf 3293511) (lf 855780692532379696) (lf 113810124955787)) (node (lf 1417261) (lf 1134993975837704220) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 119860592590926) (lf 13893214411) (lf 13893214411)) (node (lf 2056431) (lf 124807321206846) (lf 2056431) (lf 2056431))) (node (node (lf 7895918115861830975622) (lf 3473789) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833297) (lf 1135030259721961500) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972369477) (lf 8412697194487219961932) (lf 48933972369477) (lf 48933972369477)) (node (lf 958563) (lf 7969876222341210996748) (lf 958563) (lf 958563))) (node (node (lf 1302559) (lf 918833288956182580) (lf 1302559) (lf 1302559)) (node (lf 1405154423310975000) (lf 9150611968144450551838) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 8389402715) (lf 8265123247394833252438) (lf 8389402715) (lf 8389402715)) (node (lf 13872496543863466164312) (lf 84672327663636) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1187973) (lf 3211553) (lf 6789140497428692369440) (lf 1187973)) (node (lf 88859811084653856798556166) (lf 1026938371710943318) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042086981) (lf 117660227125306) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 1022420479841370138) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456911) (lf 3342681) (lf 107764756545596) (lf 11879456911)) (node (lf 103915728511117) (lf 14362001436) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980237) (lf 119861129461846) (lf 13758980237) (lf 13758980237)) (node (lf 7315693613) (lf 1859678) (lf 7315693613) (lf 7315693613))) (node (node (lf 12416393365) (lf 1089564) (lf 12416393365) (lf 12416393365)) (node (lf 12550824099) (lf 102265185058846) (lf 12550824099) (lf 12550824099)) (node (lf 119311441748119) (lf 1135020364117213262) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056439) (lf 7305586271203111387150) (lf 2056439) (lf 2056439))) (node (node (lf 52231030431771) (lf 13691297868) (lf 52231030431771) (lf 52231030431771)) (node (lf 94905178124558541550665754) (lf 136350985551916) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389304349) (lf 9298194960918998990938) (lf 8389304349) (lf 8389304349)) (node (lf 1024123) (lf 96766955749396) (lf 1024123) (lf 1024123))))) (node (node (node (node (lf 1204357) (lf 115457101795695841518534718) (lf 7305604289999667413014) (lf 1204357)) (node (lf 855771350710796430) (lf 16643981319) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723570860077) (lf 126455514972206) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418639) (lf 1022418279878557708) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 11476787339) (lf 3211569) (lf 118757993938976) (lf 11476787339)) (node (lf 7046766629) (lf 1144037459580928096) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 9298086856935755857978) (lf 127008023109831) (lf 127008023109831)) (node (lf 132506789404841) (lf 124805576376356) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 12013756563) (lf 3359083) (lf 118760544075846) (lf 12013756563)) (node (lf 97318524510375) (lf 981897974504865820) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101190349) (lf 126459138850916) (lf 15101190349) (lf 15101190349)) (node (lf 7449927759) (lf 7969669056758351577100) (lf 7449927759) (lf 7449927759))) (node (node (lf 120409073868947) (lf 1008893186875850782) (lf 120409073868947) (lf 120409073868947)) (node (lf 6936804533563976614036) (lf 7896134291938117009438) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103972048106303450790821912) (lf 9372081009808703979598) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7852564533) (lf 90169483231246) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 303109) (lf 3326217) (lf 107762206408726) (lf 303109)) (node (lf 123156108083344) (lf 1026932874152804428) (lf 123156108083344) (lf 123156108083344)) (node (lf 138551150149804) (lf 7527109350565335220276) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892579) (lf 1022405086275698708) (lf 1892579) (lf 1892579))) (node (node (lf 918828891447050372) (lf 3195197) (lf 96768163708966) (lf 918828891447050372)) (node (lf 3959791659) (lf 1144052852877934716) (lf 3959791659) (lf 3959791659)) (node (lf 15638012103) (lf 13690896460) (lf 15638012103) (lf 15638012103)) (node (lf 909411) (lf 1044959919931719728) (lf 909411) (lf 909411))) (node (node (lf 84023517438318590189256710) (lf 3252619) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8781505959233624260750) (lf 981902372551442460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080987069697294480) (lf 9150512914241415659596) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 1974385) (lf 6936768482219049484300) (lf 1974385) (lf 1974385))) (node (node (lf 1946378253) (lf 927836090164428844) (lf 1946378253) (lf 1946378253)) (node (lf 12013854871) (lf 9298122870339612098590) (lf 12013854871) (lf 12013854871)) (node (lf 1794139) (lf 1080989262411497556) (lf 1794139) (lf 1794139)) (node (lf 17114800375) (lf 127552879132686) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 335879) (lf 3211543) (lf 96767358402586) (lf 335879)) (node (lf 99517413499043) (lf 117656670355540) (lf 99517413499043) (lf 99517413499043)) (node (lf 1144019321196232862) (lf 1116991671688134708) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9003074085041039229092) (lf 1130507970141470742) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 7600842263877932630150) (lf 3408207) (lf 108863462883376) (lf 7600842263877932630150)) (node (lf 33538124849165) (lf 11677319196) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893198019) (lf 136353267253326) (lf 13893198019) (lf 13893198019)) (node (lf 1859755) (lf 15235317828) (lf 1859755) (lf 1859755))) (node (node (lf 3825410071) (lf 3408255) (lf 3825410071) (lf 3825410071)) (node (lf 1080961229026295952) (lf 1144039658134208540) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5704818709) (lf 8486529206778466173004) (lf 5704818709) (lf 5704818709)) (node (lf 974947) (lf 9396011020) (lf 974947) (lf 974947))) (node (node (lf 52229017165851) (lf 1026919677798285319) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622761) (lf 95669054717996) (lf 12416622761) (lf 12416622761)) (node (lf 6107602973) (lf 9298167937122211463254) (lf 6107602973) (lf 6107602973)) (node (lf 136905775456473) (lf 6936696429023057936404) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1253521) (lf 3195173) (lf 6936768493214165762080) (lf 1253521)) (node (lf 127004935774371) (lf 1135024762902249558) (lf 127004935774371) (lf 127004935774371)) (node (lf 8412634141899923931268) (lf 126456320278586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076843046387410583718) (lf 1022425977399590938) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187981) (lf 3490139) (lf 118759872987196) (lf 1187981)) (node (lf 130304812884133) (lf 15435874332) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480269) (lf 131955757547606) (lf 15906480269) (lf 15906480269)) (node (lf 16175177957) (lf 5460875833932270125068) (lf 16175177957) (lf 16175177957))) (node (node (lf 14564139161) (lf 117656670355484) (lf 14564139161) (lf 14564139161)) (node (lf 33538930286629) (lf 112160789856286) (lf 33538930286629) (lf 33538930286629)) (node (lf 135804116066455) (lf 8855401038958056620110) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056419) (lf 6936669404126758780942) (lf 2056419) (lf 2056419))) (node (node (lf 52231030431759) (lf 1089620) (lf 52231030431759) (lf 52231030431759)) (node (lf 105016045559979) (lf 9298077842039919706156) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690034775) (lf 9372081019704308629600) (lf 53332690034775) (lf 53332690034775)) (node (lf 2072827) (lf 8560136008302017871892) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 1204359) (lf 1148555360443678910) (lf 7231844335302459260950) (lf 1204359)) (node (lf 87046200935750735069642768) (lf 16912449543) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723570810909) (lf 139649654702126) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664186958) (lf 124803965763596) (lf 105785658228184424664186958) (lf 105785658228184424664186958))) (node (node (lf 7453250302387237781643) (lf 3309875) (lf 6789194542823244169252) (lf 7453250302387237781643)) (node (lf 11342766245) (lf 1117018059967332359) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 1135009369000935482) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835899593) (lf 1022413883576811558) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 46732801187861) (lf 3539307) (lf 46732801187861) (lf 46732801187861)) (node (lf 131403519221927) (lf 1117005965339246620) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101190289) (lf 139653278580836) (lf 15101190289) (lf 15101190289)) (node (lf 7449731119) (lf 8559982881516640485388) (lf 7449731119) (lf 7449731119))) (node (node (lf 981886983952621714) (lf 1035914784640122910) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9002857884217955877012) (lf 9150512888952648220702) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 136904298930391) (lf 1135024762163740756) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712114357) (lf 96766553096206) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1351813) (lf 3260685) (lf 127553416003606) (lf 1351813)) (node (lf 11208532131) (lf 113258623828046) (lf 11208532131) (lf 11208532131)) (node (lf 69823216705567) (lf 117659824472116) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731139018789) (lf 1022418280415428628) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 25840603750411) (lf 3547567) (lf 855775194974240806) (lf 25840603750411)) (node (lf 12550774955) (lf 927828389891653660) (lf 12550774955) (lf 12550774955)) (node (lf 1777865) (lf 125358016593996) (lf 1777865) (lf 1777865)) (node (lf 614443) (lf 15235219512) (lf 614443) (lf 614443))) (node (node (lf 118207768879251) (lf 3449251) (lf 118207768879251) (lf 118207768879251)) (node (lf 62125695688721) (lf 1144031961552699420) (lf 62125695688721) (lf 62125695688721)) (node (lf 6107603027) (lf 1080976068271833164) (lf 6107603027) (lf 6107603027)) (node (lf 16175194345) (lf 7010609501709550452748) (lf 16175194345) (lf 16175194345))) (node (node (lf 2214830101) (lf 11678031918) (lf 2214830101) (lf 2214830101)) (node (lf 16577257623) (lf 8855419026968287068190) (lf 16577257623) (lf 16577257623)) (node (lf 104576584825607806998102042) (lf 1117019159478976596) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17114783975) (lf 675621314274443284) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 598033) (lf 3326231) (lf 104463939911706) (lf 598033)) (node (lf 125905692598437) (lf 131950455947348) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624713411) (lf 8486484157588052852788) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 137998776385558) (lf 1892455) (lf 1892455))) (node (node (lf 1140973581) (lf 3424597) (lf 103366441533496) (lf 1140973581)) (node (lf 97318390292645) (lf 1026919677798285340) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504331) (lf 14630469716) (lf 14698504331) (lf 14698504331)) (node (lf 9224444023323630321834) (lf 1044959921408114758) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 5972893717) (lf 3539327) (lf 5972893717) (lf 5972893717)) (node (lf 11289668610479358230546) (lf 1117024657037197340) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 52232775720983) (lf 9150621000632472748108) (lf 52232775720983) (lf 52232775720983)) (node (lf 811059) (lf 5903624714399380570126) (lf 811059) (lf 811059))) (node (node (lf 34636831121423) (lf 1144013270325116980) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622809) (lf 113261241024556) (lf 16711622809) (lf 16711622809)) (node (lf 6510256205) (lf 9298194958719975735382) (lf 6510256205) (lf 6510256205)) (node (lf 136904835801273) (lf 8560009907512451268628) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1646745) (lf 3162407) (lf 101165807632416) (lf 1646745)) (node (lf 11745419427) (lf 1026940570734198874) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 139650460008506) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 16845586458) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1204243) (lf 3342687) (lf 107764890763326) (lf 1204243)) (node (lf 8707655931444491223180) (lf 17046683676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232104501263) (lf 123159932829786) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484325) (lf 78074720927756) (lf 16980484325) (lf 16980484325))) (node (node (lf 50029859676187) (lf 810734803271188510) (lf 50029859676187) (lf 50029859676187)) (node (lf 93091568025198314593337380) (lf 119857371365406) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9076770979996205891734) (lf 8265123242996786741326) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859763) (lf 84671925010446) (lf 1859763) (lf 1859763))) (node (node (lf 105014166282395) (lf 14630821978) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911276699) (lf 1144008871808499756) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690001999) (lf 9298240003512342544486) (lf 53332690001999) (lf 53332690001999)) (node (lf 8389566525) (lf 104463537258516) (lf 8389566525) (lf 8389566525)))))) (node (node (node (node (node (lf 286731) (lf 139105000128700) (lf 8560262109091584475156) (lf 286731)) (node (lf 105014032031895) (lf 15301927012) (lf 105014032031895) (lf 105014032031895)) (node (lf 9224218816401005428890) (lf 112161863598126) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825498701855) (lf 1022399588180606988) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 1812045835) (lf 3375405) (lf 7231979448788838760480) (lf 1812045835)) (node (lf 1384489) (lf 1117012563281772634) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 8855355991966666555450) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500738601) (lf 15235022880) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10134659219) (lf 3391845) (lf 891820484667686980) (lf 10134659219)) (node (lf 34637904994343) (lf 1026932871938015260) (lf 34637904994343) (lf 34637904994343)) (node (lf 13893197967) (lf 138553095848026) (lf 13893197967) (lf 13893197967)) (node (lf 15906480301) (lf 7010429357724455305228) (lf 15906480301) (lf 15906480301))) (node (node (lf 85232590831888008332066826) (lf 927828393583034398) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 103916265447589) (lf 136350046027806) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526426882133) (lf 9371927887421373104206) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121131109) (lf 720654012013346830) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 1335443) (lf 3416479) (lf 747680007824130070) (lf 1335443)) (node (lf 123705863954585) (lf 17046757502) (lf 123705863954585) (lf 123705863954585)) (node (lf 139100906021037) (lf 9298122879135705120814) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510288929) (lf 1022413881966198798) (lf 6510288929) (lf 6510288929))) (node (node (lf 81000834017453136398098436) (lf 3277113) (lf 104464611000356) (lf 81000834017453136398098436)) (node (lf 12416524453) (lf 1135033558995271782) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 9298140900131284402234) (lf 7047028807) (lf 7047028807)) (node (lf 8855486620552901755048) (lf 1022425978204897318) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 810731505810817156) (lf 3457393) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 131403384938639) (lf 123151745450012) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174915729) (lf 136355548954736) (lf 16174915729) (lf 16174915729)) (node (lf 17114718439) (lf 7010483400919983849484) (lf 17114718439) (lf 17114718439))) (node (node (lf 18143888236557) (lf 1134993976442454046) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819308695) (lf 1008893184392724510) (lf 12819308695) (lf 12819308695)) (node (lf 136904298930329) (lf 1117012562409111636) (lf 136904298930329) (lf 136904298930329)) (node (lf 2023543) (lf 104463134605326) (lf 2023543) (lf 2023543)))) (node (node (node (lf 581639) (lf 3293455) (lf 720660609083113498) (lf 581639)) (node (lf 1351717) (lf 1008919575154917454) (lf 1351717) (lf 1351717)) (node (lf 17114325179) (lf 131953475846196) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132933) (lf 15234924564) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 113810124972175) (lf 3162439) (lf 846773493277622320) (lf 113810124972175)) (node (lf 12550758563) (lf 1026907583170199580) (lf 12550758563) (lf 12550758563)) (node (lf 6107537483) (lf 139651667968076) (lf 6107537483) (lf 6107537483)) (node (lf 1941707) (lf 1130531062436134972) (lf 1941707) (lf 1941707))) (node (node (lf 118208171532435) (lf 3391869) (lf 118208171532435) (lf 118208171532435)) (node (lf 97318524526737) (lf 1117012562409111580) (lf 97318524526737) (lf 97318524526737)) (node (lf 14698569923) (lf 9150548943038434689100) (lf 14698569923) (lf 14698569923)) (node (lf 16175145137) (lf 8560145011103226118156) (lf 16175145137) (lf 16175145137))) (node (node (lf 1946329101) (lf 837768495663366196) (lf 1946329101) (lf 1946329101)) (node (lf 1107989974287171734) (lf 9298167906335885885470) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1126020317460381850) (lf 1144046255204073556) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 2023639) (lf 7231817312605183361044) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1253511) (lf 3408159) (lf 1044919782925385754) (lf 1253511)) (node (lf 8412526040113757855876) (lf 981902375437156438) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8338874188302428700867) (lf 112162668904506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777095) (lf 1022407285701640218) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 3288604689) (lf 3178841) (lf 855787289602146364) (lf 3288604689)) (node (lf 103915728511141) (lf 13690830876) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167947789) (lf 16643981396) (lf 5167947789) (lf 5167947789)) (node (lf 7584194605) (lf 15235481688) (lf 7584194605) (lf 7584194605))) (node (node (lf 12416393367) (lf 86870344319004) (lf 12416393367) (lf 12416393367)) (node (lf 1532083) (lf 95668115193886) (lf 1532083) (lf 1532083)) (node (lf 103367511405016791359471638) (lf 963883575726997582) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007267) (lf 5903633721598635327502) (lf 2007267) (lf 2007267))) (node (node (lf 52228882915351) (lf 963872583764852794) (lf 52228882915351) (lf 52228882915351)) (node (lf 34638710399027) (lf 125355869110316) (lf 34638710399027) (lf 34638710399027)) (node (lf 8389402653) (lf 8486529214475047567450) (lf 8389402653) (lf 8389402653)) (node (lf 1121531562716496056) (lf 91269397528596) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 548899) (lf 14093884496544902529086) (lf 5903651740395191353366) (lf 548899)) (node (lf 855771900802187414) (lf 16107233392) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 33539064504349) (lf 119858445107246) (lf 33539064504349) (lf 33539064504349)) (node (lf 69825364451407) (lf 1022408384273760268) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 11476770955) (lf 3408175) (lf 882793494203629600) (lf 11476770955)) (node (lf 7046766631) (lf 1144034161046044762) (lf 7046766631) (lf 7046766631)) (node (lf 118211393151171) (lf 927843783457488954) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835916005) (lf 1022420480512458788) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403111059) (lf 3359079) (lf 118760409858116) (lf 10403111059)) (node (lf 91277957943850287122169894) (lf 1144026463994478620) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 113813078204559) (lf 136354475212896) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 8559955859918876213260) (lf 7584211023) (lf 7584211023))) (node (node (lf 102815008776331) (lf 963857190602063902) (lf 102815008776331) (lf 102815008776331)) (node (lf 134702591025301) (lf 8043699237328807100446) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526426865737) (lf 9371981930616901648462) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389566549) (lf 6936714440123032567822) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1089541) (lf 3227913) (lf 104463671476246) (lf 1089541)) (node (lf 123156108132504) (lf 963882479369502796) (lf 123156108132504) (lf 123156108132504)) (node (lf 138551150198964) (lf 9298194936729743179822) (lf 138551150198964) (lf 138551150198964)) (node (lf 827491) (lf 15234875406) (lf 827491) (lf 827491))) (node (node (lf 774698310208405636) (lf 3440955) (lf 6789194543922755797030) (lf 774698310208405636)) (node (lf 15637881001) (lf 1144050653720461432) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 9298239979323086733370) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 16845684774) (lf 909421) (lf 909421))) (node (node (lf 98966248267908) (lf 3424627) (lf 98966248267908) (lf 98966248267908)) (node (lf 8781442908838841073806) (lf 136347495596060) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1008919579920498832) (lf 139654620758136) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 17114718383) (lf 6789140486433576091660) (lf 17114718383) (lf 17114718383))) (node (node (lf 33537051025429) (lf 11543814188) (lf 33537051025429) (lf 33537051025429)) (node (lf 16577405079) (lf 8265105202209998159902) (lf 16577405079) (lf 16577405079)) (node (lf 1117012018962432152) (lf 1080987063388209236) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 8523800679) (lf 972855591146553358) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1630343) (lf 3293461) (lf 90170288537626) (lf 1630343)) (node (lf 88255274414891845003001860) (lf 1117005966212005966) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12819226783) (lf 8043699249423435006004) (lf 12819226783) (lf 12819226783)) (node (lf 130307497435301) (lf 1022407285433204758) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 113811198828687) (lf 3342663) (lf 104465416306736) (lf 113811198828687)) (node (lf 33538393350181) (lf 1144001175226662940) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980291) (lf 125358150811726) (lf 13758980291) (lf 13758980291)) (node (lf 1958091) (lf 138001460740158) (lf 1958091) (lf 1958091))) (node (node (lf 1253401) (lf 3539325) (lf 1253401) (lf 1253401)) (node (lf 797232803100295312) (lf 1035953265466703900) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5973385285) (lf 8855419052257054507084) (lf 5973385285) (lf 5973385285)) (node (lf 958547) (lf 107761535320076) (lf 958547) (lf 958547))) (node (node (lf 18144022454295) (lf 927840488210939956) (lf 18144022454295) (lf 18144022454295)) (node (lf 11511308765289616048152) (lf 9150620975343705309214) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510305309) (lf 9150566962934502342742) (lf 6510305309) (lf 6510305309)) (node (lf 13872496543863466164280) (lf 6051252713483388846100) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1253509) (lf 3244321) (lf 6936714450018637217824) (lf 1253509)) (node (lf 10847144904496058220550) (lf 1035945570965700694) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 97926090784102505085681668) (lf 119859250413626) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805189808295) (lf 1130506870898262042) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187983) (lf 3391835) (lf 7969885255928744820796) (lf 1187983)) (node (lf 130304812916909) (lf 14630469660) (lf 130304812916909) (lf 130304812916909)) (node (lf 112713566560397) (lf 123159664394326) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389501005) (lf 2056286) (lf 8389501005) (lf 8389501005))) (node (node (lf 14563877013) (lf 229383) (lf 14563877013) (lf 14563877013)) (node (lf 12550824083) (lf 837756397747126302) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 1144027563506171982) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023651) (lf 675618015739559950) (lf 2023651) (lf 2023651))) (node (node (lf 34636696838159) (lf 13691314252) (lf 34636696838159) (lf 34636696838159)) (node (lf 94905178124558541550600218) (lf 138550008840236) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389238813) (lf 9298276025712291807322) (lf 8389238813) (lf 8389238813)) (node (lf 1040507) (lf 101165002326036) (lf 1040507) (lf 1040507))))) (node (node (node (node (lf 1335429) (lf 140204511772910) (lf 693636812295585814) (lf 1335429)) (node (lf 1318945) (lf 16644104312) (lf 1318945) (lf 1318945)) (node (lf 68723570860061) (lf 131953073193006) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232641437727) (lf 1022420478901846028) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 13624270987) (lf 3244337) (lf 1044923081460269088) (lf 13624270987)) (node (lf 3825606697) (lf 1144037459715145824) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 963872580610719802) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 1044959919126413348) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14161240211) (lf 3391851) (lf 13288325190) (lf 14161240211)) (node (lf 97318524510351) (lf 1008919572671741980) (lf 97318524510351) (lf 97318524510351)) (node (lf 16174932173) (lf 131956697071716) (lf 16174932173) (lf 16174932173)) (node (lf 7449927727) (lf 675616916227932172) (lf 7449927727) (lf 7449927727))) (node (node (lf 120409073868939) (lf 1008893187010068510) (lf 120409073868939) (lf 120409073868939)) (node (lf 9002857885867424759972) (lf 8043708244528061857822) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103972048137830297584074776) (lf 981902372551442516) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7852433461) (lf 747675609777618958) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 565253) (lf 3178765) (lf 891795195900248086) (lf 565253)) (node (lf 1335331) (lf 1035940073407561804) (lf 1335331) (lf 1335331)) (node (lf 1564735) (lf 112162266251316) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 1022407285298987028) (lf 1859779) (lf 1859779))) (node (node (lf 918828891648401540) (lf 3277119) (lf 8560118003799113007142) (lf 918828891648401540)) (node (lf 3959808043) (lf 810734797835190300) (lf 3959808043) (lf 3959808043)) (node (lf 1646789) (lf 117661435084876) (lf 1646789) (lf 1646789)) (node (lf 909387) (lf 15235153968) (lf 909387) (lf 909387))) (node (node (lf 10256777027746147745798) (lf 3375481) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1450033) (lf 1035945568885194780) (lf 1450033) (lf 1450033)) (node (lf 1080987069563076752) (lf 981896874993287244) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 1657386792662171752) (lf 792710506539778060) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 4093878299) (lf 963864887183458348) (lf 4093878299) (lf 4093878299)) (node (lf 12819161239) (lf 9371909846634584522782) (lf 12819161239) (lf 12819161239)) (node (lf 6376087579) (lf 1117018059967332436) (lf 6376087579) (lf 6376087579)) (node (lf 16712130791) (lf 5682272796012252938260) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 139269) (lf 3227927) (lf 101165404979226) (lf 139269)) (node (lf 125905692565667) (lf 117656804573268) (lf 125905692565667) (lf 125905692565667)) (node (lf 4765294659) (lf 1135006070466052148) (lf 4765294659) (lf 4765294659)) (node (lf 8707908163813707907236) (lf 1022425977131155478) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 7600842271574581174406) (lf 3440975) (lf 118759067680816) (lf 7600842271574581174406)) (node (lf 90673421238059478307651620) (lf 1135002771930857500) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698537163) (lf 138552290541646) (lf 14698537163) (lf 14698537163)) (node (lf 2056395) (lf 16845930564) (lf 2056395) (lf 2056395))) (node (node (lf 5972893719) (lf 3441023) (lf 5972893719) (lf 5972893719)) (node (lf 1080961228892078224) (lf 1080990361923141660) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 102762974708232082422267924) (lf 9150611993433217990732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 974931) (lf 127552744914956) (lf 974931) (lf 974931))) (node (node (lf 18144022421519) (lf 1116991671687872519) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416622745) (lf 98967589650476) (lf 12416622745) (lf 12416622745)) (node (lf 8389353549) (lf 9371954913417183887446) (lf 8389353549) (lf 8389353549)) (node (lf 136905775325369) (lf 7010483405318030360596) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1384593) (lf 3227941) (lf 792721501656055840) (lf 1384593)) (node (lf 11745435815) (lf 1144031962022789206) (lf 11745435815) (lf 11745435815)) (node (lf 1026930679425286276) (lf 131953878499386) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870067985174806694) (lf 124804905287706) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879587985) (lf 3539291) (lf 12617236540) (lf 11879587985)) (node (lf 130304812884109) (lf 16107044892) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 136353804124246) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980517101) (lf 5903597691702104670220) (lf 16980517101) (lf 16980517101))) (node (node (lf 7969822190145161576596) (lf 119855693643804) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286613) (lf 113260301500446) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004270019068102) (lf 9150548944137946316878) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056403) (lf 7010456380421731205134) (lf 2056403) (lf 2056403))) (node (node (lf 86441664369572614550798350) (lf 1106004) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 105016045559963) (lf 981879282807242796) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034767) (lf 9298194966416557129828) (lf 53332690034767) (lf 53332690034767)) (node (lf 2089211) (lf 103364025614356) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 1335431) (lf 3195139) (lf 720658410059857942) (lf 1335431)) (node (lf 10625756950164884652056) (lf 16912539772) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570745373) (lf 9298086850338686091310) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 1044959917515800588) (lf 1843297) (lf 1843297))) (node (node (lf 42334217805837) (lf 3375413) (lf 8560081973902582349860) (lf 42334217805837)) (node (lf 11879653543) (lf 1135032459483644004) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 1144016568389894202) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803273) (lf 1022420480646676518) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 83417800140907063963435012) (lf 3285391) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 105015240155279) (lf 1135020364117164060) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174932113) (lf 131956831289446) (lf 16174932113) (lf 16174932113)) (node (lf 16175194343) (lf 84671790792716) (lf 16175194343) (lf 16175194343))) (node (node (lf 981886983952621706) (lf 1080950780913909790) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9002857885867424645268) (lf 9298086841542593069086) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509721) (lf 1144031961552699476) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980549861) (lf 101164599672846) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1613957) (lf 3162383) (lf 6493974574551758274586) (lf 1613957)) (node (lf 11476967587) (lf 113258758045774) (lf 11476967587) (lf 11476967587)) (node (lf 69823216607263) (lf 119858847760436) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076773038304280644) (lf 1022420479438716948) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 43433863667727) (lf 3195205) (lf 104464745218086) (lf 43433863667727)) (node (lf 11611234443) (lf 86867055984668) (lf 11611234443) (lf 11611234443)) (node (lf 1908937) (lf 126457528238156) (lf 1908937) (lf 1908937)) (node (lf 109412288176133264657432618) (lf 16845832248) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10671562903) (lf 3473785) (lf 10671562903) (lf 10671562903)) (node (lf 62125695672361) (lf 1008926169741606940) (lf 62125695672361) (lf 62125695672361)) (node (lf 6107619411) (lf 1117004865827668044) (lf 6107619411) (lf 6107619411)) (node (lf 16175194289) (lf 846753702068322316) (lf 16175194289) (lf 16175194289))) (node (node (lf 33537319477261) (lf 11678048302) (lf 33537319477261) (lf 33537319477261)) (node (lf 855785096216887446) (lf 9150566932148176764958) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 137453652033738) (lf 1135033558256894036) (lf 137453652033738) (lf 137453652033738)) (node (lf 17114783959) (lf 82473304375316) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 598057) (lf 3162395) (lf 882790195668746266) (lf 598057)) (node (lf 125906229502117) (lf 136347495596039) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161584323) (lf 8855419039062914973748) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 1044959918186889238) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731791) (lf 3359063) (lf 855785090578890808) (lf 2214731791)) (node (lf 103915728511147) (lf 12482723868) (lf 103915728511147) (lf 103915728511147)) (node (lf 8043708269824413548682) (lf 15033172052) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1941613) (lf 15235334214) (lf 1941613) (lf 1941613))) (node (node (lf 3825475609) (lf 1089543) (lf 3825475609) (lf 3825475609)) (node (lf 1482931) (lf 1135039055815114780) (lf 1482931) (lf 1482931)) (node (lf 48934106488855) (lf 9298194953222417596492) (lf 48934106488855) (lf 48934106488855)) (node (lf 679987) (lf 6493920524759159963662) (lf 679987) (lf 679987))) (node (node (lf 52229017165839) (lf 12483338298) (lf 52229017165839) (lf 52229017165839)) (node (lf 136901614280873) (lf 11543412780) (lf 136901614280873) (lf 136901614280873)) (node (lf 8389402709) (lf 9372062999808240975958) (lf 8389402709) (lf 8389402709)) (node (lf 1121531563521933528) (lf 87970862596116) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1646761) (lf 3211559) (lf 7010609512704666730528) (lf 1646761)) (node (lf 127005338427555) (lf 1026940570868416602) (lf 127005338427555) (lf 127005338427555)) (node (lf 47834058006599) (lf 7600977394952135344186) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642343) (lf 1022420480244023328) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1543675923) (lf 3375457) (lf 972881979425620030) (lf 1543675923)) (node (lf 8707709976289488486540) (lf 927853678659469340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920488879339946054) (lf 125358956118106) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 15906676941) (lf 5534689831825006821388) (lf 15906676941) (lf 15906676941))) (node (node (lf 50031738724379) (lf 837756401035460638) (lf 50031738724379) (lf 50031738724379)) (node (lf 93091568025196665124454420) (lf 123155906297886) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1108004270018969750) (lf 8486484171881704013902) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1728691) (lf 6051252710184853962766) (lf 1728691) (lf 1728691))) (node (node (lf 88521357582479) (lf 14630838362) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911211163) (lf 9298140892434703007788) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701911) (lf 9298276032309361573990) (lf 69825498701911) (lf 69825498701911)) (node (lf 14020088513050675347516) (lf 882786897133862932) (lf 14020088513050675347516) (lf 14020088513050675347516)))))))
set_option maxRecDepth 524288 in
private def p31882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c3fd89e1141616e41a489b1082a3a841ec842c8b731fdc51387af0e261fe44ff87fb13c21fac4df843b056e0f644e5841106b60fac45888af116624a449e88bd123224bc4ae86bf0ec216e440a4b41a4a61dd43b686cd0ff61d945a08d3b22ea1a6c3a486530fc2195415580fb007e02048c4804f0ce6287c4f08a0b1d42105420889b104be272a750cec71d42197c76052538eda1d9434f84bd0fbd492e07c8080a2eb2d0476591750ff631ca8bacd1b082e2bca69dcb410ef21db43fd87651b5a1a6c7658d3b0fc63afc0b783991c920ddc6214d3b8d36346c34d8d3a9b5b1db43b287df02ea1f8269dd175082231ca5a0d24b1a362d043fc8dad0b9a34ea6d6c7f91b452d063fc85ed0ba62d02418c061106223aa69dcda31b5a175c2918d3aa4a3012419a4877926a21da551caa115460202925c7750d9a1fec3b2869b24961d2432a82e70859493e0778080833f05d4040419d833e00840ce524d8c1e35e2925c7750eda1e7434d87e1070e1952924c3490e4a0cc2921c3ef248616f2923c54108c6125a922c3c90782043c0b3814ca48722cc45e88f6a4831fdc3de8727103148fe07b823291c724f447148d58e1e1afc46a84fe91b7240c46d523d81f6020291dc8bd1165244e4948912a4732544455880f8fde203c3ac83eaa46f457c4a25235a3c21b728dfc631237d48ce3d78713101948c6141832ea45f03b4069522d8da61dec2e2522b890219828f6c2ab07c5448e3fd9225080e448c1b6836f23d948a6435885f9282217a913c83100c148963fd86db058e0b24890491790de229649a88a491ab245c4a488d4915323ec45452238a7e1592910c66b0d51487e09f8080a43b1c34406521b92321afa90cc721102d47ee37d84d723f5485e40387690b7d48563df8816a427120488b49478ff617043bf8408904f209c4a3521186ce471a415c82b128a1ffa907c2c30db948368f586dc88971fec161844b0e5e20743b98408a4170af48dd515b8ff6065c26e915b2415204e3f78812a4171fec1648197080d482624a8230a40f08bc84c52058e464632899c7fb2265229e03088a707a5480e164818f23bf11148ef51bb8ff60d9c8dd52018b0a15922d6c7fb06ce111420145a98b5201f42d643538296083a1a8c35300ee0d428ffc7fb088e4472895c7fb032644aa8fec7c702960f222bfc14b0af315fc3b88578a3f71c8c36e51f989b2135401646658c6219928fbc6350e5212543e1867698ab1e3c62a51f588a220628f9c2a3053a195248ac6350c720a1247ac82b122a1afa414c82911e947c64a488eea3db13748f651ef813606548f6c4db005947ae26984cf005914ce29988eea3d300a40cd51e78136119408b802ca3cb109c38282faa3c747044ab51e18c6e18e401651df8ff60d9c20451dd8f62185440648d39252234a8edc959101947663818808a3af251c4a48922a3ab449449051d38e0e46328e8c70d239f1fbc40751cda11a3ff40dc8f48a397033c1618449066147261618330a38f1f1c0a583c2a38b46cc4a851c38efe16028e0c93d122144a689486bea37f120433251bd922624a447251af902a46bc18751bb888a10028aad155102946e60bf9156a36f14ec2b151b58a821f1c0a58580901b1fbc40651b392a62512448c929112146c63f782b708760c4c40a91af912224a44ac51ad81b2035c0108075029946ae1e88061114f229c418c91f106146a61b5878102260f0a8d3c45b093146960268669063a0a121cfc03d053a08f41324395872a1dac1cf40af80720bb405751a39096250c43651a18a8217028cfc0e30435042e086810b0f0146761b08400a3371f1c0a6519986be0f0a8cbc03b0f3a04ba118c7c50461465631a866d0db9464e11e8262a3230aa4354518f809e11842668496a31b1fec15e86dca3171ca426686dca31301341508080824f04240935187821205b4093518585721c1c26886dca30705c41155181809e12d4040517f85da0d5a8bec2f322ed45ee8bb80b10e0e0bea8bcc3f7033145de01c80ae90eb250c43a517587c21a6c621517382e208ca463c941118d22b6290808090cf22b44a48866a2e310e405f81f6a2df1fd437e879f100945b625f8080a2d7041c096513f8ff244fa8b4c7ef087a452489d8814a2cf01d42d551658a7616142b151638e62144a8b0c18d032200b22e3c5410ff244b42e384db0931457e4a988aaa2bb08141e44533904e2552296c52d00f214ca10ac14b0429456e3bf85c6a2b3123c01651578fde10ec38d82b71026455689d83eea26318bc3ca86ed2261454e0a5857aa2a30d841ce514f8c66194a8a6c7c70f01452e3fc84d10b8945263f7843d02f6104c15a83eea28f12e43ef514583060fca8a1c3670f0123fe89288fea2831fe42a0913f89ae16fa89ec7f9225944de3c886f108361ffa359c7fb06ce1002357c7ef226e20ac4a286b3115a209c4aa881110261d2c35787fe8d670fb43a886b2a277255489cc949115944de3f788ab12a20fb43ac8810a26b0d6c1f5513386ce0b0c200513184921912359c3ef0d661ffa897c4bb0d5544b626b912b8a82171a894c949122d449e22d84af0f3611da892c95312a1448e2e2877f080d44862e285470a9200b2118c6350e560a0c33b422f845e01d4118511f88c2127a88ec7c110391a9603a807b06ad1a8e351807f0d49) (ReplayFast.packedGroup 6 0x24244a9893d121e2224331830705ad138e37487ed007a429c50487af137a0acc38d807100c6005c142862f00da004c01e844501a2260427186790c8224144848953127a243c4a888890cc6205416b8a0106120fdc7c744e39412018c00c803d00e61d2439189f1093202fc790437f8d261c7c3a4437d888e2062017ca1b0a4e138c272802f06fa26f421d89de86fb1ba431787910fda00e401f89bd13be1c6c20882b706b60fac45588b112a624a448289191f8e1912017c5270f763cc42938a1b09c61394374862f0f221fb4036802f0026018c3e4843712be26f451189df08a6104415b835b01a20fac77488ab12a6241444f86450c820df41bf84ab02b60a6c8d544e58f7600e401e8367057a0c0427284091e6226f44b68ff91e113cc640c8a229e1300ec01c803d1e611396036801300c611141fb80d109c92806309861b0c3227f44f8912d13f1139601d8039007a41cc7f28f951e66497482744e394361ba431787bb0fda00e401f85271402206451189bd0e363c244ef8411056e0d6c21d83eb116224a448c86bf098613e44f684e509c63d12784c039007a0af417e896d0e8e0d9c20489bd1e123fe621f89810326176c4fe4fd98ffe46cc91c48d9925223627a3c60b10193c2601d80391e1218f47fd8f470372422a784c03b007200fc7fc908703723d12500ca010d2628245008679086e286c374862f0f221fb401c803f137a1c5c78489df08220adc1ad8fd907d53c2601c803d057a1d1c17e4a018f76286c2938f090c7a27d423689ed0a46145c50089f12432288c301911a9e1310dc37487910fda26f44fa8f0913be497e20882b706b60fac415c82b11553c2601c803d057a0c041fb896d023a3c2292ec1ad03a2259a7ecc8ab1162254c4948905123218fc7e3c6bf09c6130c27c89ec9e1300ec01f8f091fb2069c7e3525b86ce0af41e48409078241c60fc91829fc701bc036844504553cc67f1907103723cc292cc42d2149494e1b38443249b10d420051bd807200f41a482b905f93e4e484893d11113e463ce803b007a0d7c1ec839a9f1b09247474f7f862e0c7c2044f219f1a3e4c32f8f909df301b4038834e9dd33ba401c803d1df2038c7bf4ee9807200f477448198e422062784c03b007200fc787863d1e113ba606f80dd1e413b8638f867294c31ee42ce87de945718cc5154911922224f446b4a3986ce0f02515c79b0d36194a293c527007200fc36b84f90ff228e45158a8b0ba22982515c7f90bd228aa485c929121528e651c8a310ba628ae51585d714b13b463fb87fb063e1152757c7130cc120be49a882f00c137565b3843b16d92d06484893d12950c6618c8284939715bc10949b191ce214e4a08852925b169c04047eb82e2272a2dcc949125a1d82293cb410fd616e492985270eda1d944d887e30e8e1a846ea83dd01013a8610e8e23a49a215a6eacee91d721ddc3b686d90d9a012c024804d009e39847188eaf065e3b842be83090abe270269cc8e91097250c4254527a4a62d042dc87eb136203d407c852b0a4e18ec7748e891a72388a6a5c86f044934e623d8ed70a9e139c3138d38936318ec3fc89b101ea03e4295852708f63bbc76b8e891c46139c3118ea11a952ad62e68ea0908f226c47d884693631f743a386a11362375455a49b18c761f244d8847b1d7e3ae476b8dd5052e00dc040814f02e605a40b78e891cc2392407f81bd0aaa0484425894311460f42760cda10bd2352a750c5d70ba634e24d8c51713623756026804b0eda1de41e24a7581fe04d24d8c0810b463bbc3fb89b114ea17d42fb85f91af529d653a8d890c12375a53ac60b0c1e35ca4d8c7f90fee26c46f28d7d0c2a37324d8c7f90fee26c46e985fd1b0d26c62ff86031ae11fae2dc86930d42494c3bc876d1d421fac4d88eef0eda1d943f18ab514ea1fdc3fd8dd5010203bc28f8ed11d8211526eac5a31ba93b063bc87770eda46f40a58581078a3b0424c4ed194ea1b64366832f089e1db43b287e3156a29d436b86cd076e496428f85131da202042478dd582e6375292cc76d0ff21ddc3fd91bd0b0212640128029034638c473e81eb0b6e2f026eacdd51beb188c7444dd58ff21fdc6fa8de30c163752768c51f0102168c6d6c49b0a252ad62d38aa78a56020253ac76d0eca1f8c76887790eda10dc53a8aa71b5a0202553c4370db21b3455347eb8d9a3a842dc86a124a61b643f5843714ea0f740408aa781de0cc43fb87fb18f62a36698843b183529d621b87790eda27ae025804d07911fae2dc86930d422d0492989eb07ba1faa4f5c7f90a56149c4edcd071a22172c66247eb8fba18bc3fc87f70fd61ddc3b687fb010246040258a8d156a27ac553857d0e261ebc53a860b0a7e0f6440a89db12ae0d6c92bc795125f24f44978760a4ab21ac41fc941107d493649a886ea37b1fe43fb91751be636543048de0a2eb45d49268dd0a2eb182c30a8d849d8f1ecc2b191bd0cc13b0601582849d431d1c2dc4839928620e26d6c169078534ee0a583c493ff05cc4e5c0f7010126c6025804d078916e65a092530eea1db436687650e921f846d682ab01f616e44e580812312013c33989b1154d16e62dc89cb807a00fc7798e9b0c7a3b5a2dcc78d0dd203ec3b2876d0fc236b431785b893633bcc757865f1dc116e636687750eda462433982ab0102)) (q (ReplayFast.packedGroup 6 0x2352757c7ef235d29d602492388fd3006c3f449538c623b1a4a4c9eb2489250e3fc9120928300e48bd46538c66194a49ec7b3245524ee3fc9216926b1c6c8d845c7809e171a499c7f3228924c6318908a92571f1c8a949298fee47d2493c7fb1efd10b63f9842c923f010c53a491d8c623aba18cc04d06311fae15587ea9237012c8d6490f811a45e2483c0f322fd0fbe3f983ee8c7f18bc31f411f8066047a330c6310cc1093601a824c849f00d4127424b806a092a237c03708dd029601880a4814300c405040a38062028a053c031014d04de0218136826b010c09a413b808604ea09cc043027104ce0218132824700cc09140c180820302061c041018509b6022826c84df0114137426b808a09aa092c033024911c601b847084a300d41284271808a09c2090c033024112160238484890f011c2434483808e120a408c7ef1021198e318866292072524483483592a620d246fc953121d232e4a988de9043247c41048c3923e230a441c91f110521e648f8878907b247c41e4899923e2262422c91f1089230648f88ca917b24d44604881926a220242bc93510ad223645e888c90d3240c43449099252486a47ec929124d23ee49e893a91bb24f446e48f9927a242245dc8bb11f923b645d88f8918b22ec46248d1917623b2467c8bb119d0d7647d835c917323ec45c489b91f6226a442c8fb110921ee47d887a903f250c40f48bf928622fa45ac943116921864a1886089972504265487d928221f23b0c9330ec122764988760906b24ac3b046bf923a1afa419c91b0d7d132e46884ca86bb22741ae4061906a0182416c83300c12096416806080232094008482190420042411c8230021207e40f8010a2ab10ec38d87ef02fe0adc8aa48b3916622f44ae8814a49b184c21e818307da1d7c3f783ef0d7a1d6435c881512aa23be4a488ef0b790fae3f983ea87e71fcc1f943ed8fe60fb21f8c7f307e120563f788148b7b1fc42de46418c5e1902321c62f0c8519163178644a0e7013c83950458092411240cc7f7103148be024922e9dc318d47705247809e491a924c2b9249148663fb9218a42b1fdc90a519b8096466a8d2c29f234902be07980aea3e718cc8f951a7809e469a8f2c2bd23c9472e39891caa3b31fd48ec51dd8e3247728d0c7f9234146763fd919ca3270a748c951878076461a093c03b024d45f6046917c850b0134142449b809e126a24fc04f093d12660278498892f013c24b449d809e127288fc04f223d206e3fb881a902f1fdc40b481d8fee207288ec7f72239098e01e82628b871fe42e145c18ff21702204c7fb081116fe3fc85be8b8b1fe42e248078fea201a05ac039016902c601c80b0848b18e412244678c6e119a096c03b025904a601d812881ab012406a40d98092036233bc6350ced45ae01d916a829b012c0a640d78092035a068c04901a1034e02480d2816700e405940b7807202da095c03b025504be01d812e8cab18cc32a46598c66196233ac6350ce919ce31a86728ce318d43384261807a0982133c03d04cd099601e826488eb00fc23a4473807e11ca23cc03f08f111de01f847688f700fc23d44018ff61002201c7fb080510163fd8404880f1fec20351378fda44da32bc6330cad196e319865a90131fd440448058fea2012401c7f51005421e0249086803f00f400f4a2b8dea28aa8dec6fb237948b63fc922c922b013448a5127807e449a799c2d3059e3cca91cc0d1012a025c36e51b39f6a074483551359a52306c19c8beea25b126c31b84630f0142fe36a82c9058e1e04853c5430a8a00b2845c7130cc5421e0778507208941ce2308498a08b025c069501d8092013419740638c6a0a0c0314d799af2185430d8bb49af32e7c30c8d789ff71bb412482d69ff30d9c22291fc9fb3013c2bc4fc79f4e0c2485f43dd87ba3f1a329c79b228e194a784c1431fb136b63dc857b0ed21f8a3f4c02509b236b23f3c7e70ec61fa26a8c173046924b62d2892c9a833c245868d410baa35427f1c16902ce1f8a7ecc5a30af13f1e1ed80809f1f348c2408cf89f0b06f40e08f0c9e8b1eec35083db0fc1007e034801f04c93cc67c2901d03c64112790c01b003a066a784cf090bd617646d44f09966217445a44ee99712344410c8afa94031eec1ee813f078520ae3f6882a92bf449448249518dd21e3448cc2b708761c6c455c7ed1fb11ffe3c686e90a4f1fb43ff44e38c6a018a017c4e3005e46f450d803f145600f41b88a05135e106c124852724b1222e494888a913f42947fb837921b9149e01782c306e246f42939252805f00bc50d86d3007200fc27c89ed111317a44fa44e589023b6a017c02f09c73e444e4442d856e44d2031c6930f6e3b82017c03f145610b40178a0514361ba43c887ed137a277c21d925e805f00bc50d803f1456149c0318a05135e092420d8371007a10d4852442d8a4e1eec90c8a2285bf0b7c36e406386ce1eec037806d0026018c00b801900e20af47f1925b08120a1411a822b0e3e064c8c685230a36137a017c03f145600bc502430f86fe09a419b830e86fb3f7c79681ad209500be3dd8a1b06e201b40388527005e0d3c1bf837d085a00f44d7841b049242921bec06d00e20d3c374862f0f220dc41b3837d144626bc20d8249137a282438d82b30f5e138c21b924d0da21d2433c8641120a) (q (ReplayFast.packedGroup 6 0x4fde484889ca7eb4cd48e753f3a54a11cc22d8576a28f11ec25d9146a7e312048ee861512b2236427f53ef8fee1f049b953ed856a0faa9e6c70d0f521a0c9e691cea4f725644ab890b11f619043e7824724f54fae3b98396a7bf4f7c4ac53e98bda302a9f3c36122a20e5c0b6812892471dcc20349039206248a9f2c6830c7d4f8e4818938a5ef242c97b53e182e648aa9efc8fd0e714f762ef8c0aa7b71eec1ec9198a7b3449440653d78f22104429353d5a3aa20329e9c16f0b554b3e38092cea79b475439b47d5a79a05a40a6856d07661f529e8c45302994f3e296853701de144a9e6c11102261f52116c0f90c5608b23eac7d90faa1e029e5c027004204f499d53c982164eda98dc49b092e463c98d53c7822604443c053c5811603a48bb80b122be03449e1c4cd0e624e629e0c72b06594efe07581fb04554ef60b4856f02994eee07f8122a5a71a9c96986aca7730db41638406909f22a442753978946115c090939708dd4ede0b58128a76b0c9c9cc426d8cbe09b2000c0010145191e32384f108e91cf625f85370e821cf436e53b38202069409053b18f46196a9d7c8cf10b94eb63978354a7571f04229881aa75303ec29b53a781ea14d2985c07b26154e96099800b04d54e8e3978350a7430d5415582ad0fcd4e7e0b88234a73b01e411a539b8f82454a9ccc70725bd4e5e4628850a72b05cc2d85393820e04a29c8c0f706aa01ec11a538f81e235429c6d329025216cc3ce810aa717129c417538986be4d329c3c7c11035470e3e3814b238647f29c2c7c50e560a0c33953838e0a24a29c0c4ed09ea1b721e3c293006a010c0aa9226877f0f1c3b983bea6ff28f43078a58a6fb142c06a537b822a02341fc81a0a6f304543c0537781fe04829bac121263a247a9b9c35f0f014dc61208264a6df192c132536d823e0014050536b821204a29b4c3af07461e029b3c3b50f014d963268476a6c71f1c2bd5361811a02c2439c87d10e54d7e41c8840a6bb047c98e8134a6b70dac01648638206061c09a885710c509c64428270906f217c41b515f811603a4069480fa24a457c40753598fe64d5c48488b112b2203a9abc7550eba4d568e79353a2760faa9a8c4d70b894566853933b0aee051c8ac534f854a09929a6c7bb078145ce07b9172a69715042bd534991f61f3a9a3c835126d2d065a0863ea68b022406153438f8a19da9a0c55102414cfe2c2858919cd4cf6378878f0a4d4cee853857aa6731dfc2bd508b895e422a99bc2bb0db94cd647d8956a66708e4125533185d2098a997c41315b14cb6996840d081e2b42996cbd908322b7a995c31f01da0d3a8b8c41d15a1219e21c82b722e2219c1f75327857a4c9c980514d8ff60d9c8a6532982de04ba6b1c5eb1ac54c9e3b58406a6130d9c984436f86de101a992c0f1016d4c8e07580d6a6431ca41408676a63f047c98ec84b10a94c6e39486dca63302340cd531781d202da98ac71b10294c4e3d0842506c220143648406a6230d9c1e1530f852a489a97dc367088e4bec8ff530d907a2132985c07506a94c2622182c3081116564d88594a60f1ea44085305822e152c012819aa60742fc20053018e0a109c40252e78f764b9a97fc28307914bf6087814ca4d30f6493452fb8da2102297cc70510094b9e3ce92e69d5f1c6c75752f7848e190297ac7290f86125433852f384921e5432052f1887e2042975c43f25d54bbe3ac8814a5db104421652eb8e36204a934c35f24d124a63d088048e5f1f043978928a5d31e643f1493388720adc49952e787b21f8a972c35f07b20e5a971c2b905fd4b8615c8330a5bf0ae436e52dd84322bda96dd1f90db94b6685f8406a5af1ed440d52d5811600b2969c7b70ced4b462c38564a59f097c32a52cd86c2100a188c0bf0e3a0c42965c83512894b2603f807b0b65480629d9200a58f1b6c17f5235899202fc38e850087ff065c0ca83ff24694b160b985b300f208ca961c0750a6d4b060bd83eca57f0d841cc52bd87ee067217ac2f50db94a1629d9284a577097c95cc7010cb54ade15a83eea56b1cc436e52b3857a1002958c3610f014abe04a80d8a55b0af48ce52ab811e45da954c17101014a9e26885bea54b117c23952a38f7a1c9c40b52a1a276204294fc67908fa19c294ec6790b061f3294dd1c50a4d4a663958670a52f03bc198529588b6125a949c6770ce24a4615186aca51f169434b87dea51b073c817519b821e466a945c55320154a2610c9098a50f11bc4628060a50b161c2b152838dfa1e7c4015281927a237e3e6869d91be24da329c69d0ca549fe2dc8954a4fb0b0c19a527b87960e5a93cc09301a149de0ba85b2a4eb0abc35352738f0e19f43e75271851e20ba937c2c3080122ce21e88b3249949b604980d8a4d719f48d6c6eb23594486890911aa4d31e741cc4825826e214c41252678126034a932c6c71005498e39792618f6a205a92fc72f24294976397911ca4b70d6c1f952598e06200a929c0ef01ad49163818804a4871cb490a52398b124462915c0f90459486e7c581d91ee1099e1528266a42f1e643f051f5855a1a9a8d8c7890b1a1f328d7c5410b7d46b6236863ea2ff0adc1f9517b855a1aaa8bcc7b522a71cb440b48d791ae238c2b1514581da035a890d0e30f964462845c45b09353dfe2c387cc9d8f1fcc92148d5898a) (ReplayFast.packedGroup 6 0x531e28a85a8a76705649d954c58712461a047c08f01221b72a61c64d08e94d9625d9364a9830c340605445853a5112a5fc1e306120302242c4570cbe1212a5ec20924f152ee0b492fca9732af4561860f159d52de0749176a96b00e407880808a0f141c28686dca7071cb440e4ec18f5a14ec3c487d1126e232c2b34d4188524e0a55ac45f08f1276e55a89db1d82177c2f18d36956b2ad44ed45119a82143e28785110bda17a458245118a1e2c942f78d368a1f176c2e985d716010c8628785110db90c5e18b83210db952ce2aa9396a963157c09a464b8c960e7a416c82d295f22a41e654ad80f201dc23b802b04c94c3e01a8157008612b498754ab82a6040c0e78ea1026552a608081b1294f05742a88d39824234e42c954a585260f32a51c16f0251459e03c9166a9430a1401180d0849f0a2411c824ea93f0abc1538654a6eb054407f81e703624dd2a4ed31d0241526e10e91a3024145b607d916ca93300dc2549226a92f0224060438f871e5122a46c7a10f3e099275dd48d037e06a47044e8d85f60c0407980b09c7f024c8f04e3d9c7e3a3475d837b1c7936ce33f8db2a92b0ddc0ad811ea9270544a36c0ff0265358631986351a3251cc68b4d5b8c6a356ca36846d1ac2357633d8d5c9ab71a0c33e8d5b08da36eaa48c00b0495523e074808b01a1523673681a71c2d522e01e80390601522604380a0a90f18cc31c934ea90b05bc2d9539d80fa4e729c9c163272538fea428e3f06ea38daa42c37706f23a3aa41c16d26d54db6425936ca90303b418f8354a8ff0e94970547d803601940584eb5871a2742755c08b01a93a7674e8eb505163aaa74ec299051e3a72a3dc90911620fc2a3cc07700ea0f8a716ceab1d6a0c24716547780fa01fc1f15475835639daa39c67f1a294f3637093cca8e30594100822aa8df05ac097546d8c6618d46e18db79b6e19ec6de546b82ae15744d8c1351362164aa34c67b1a41519e33f8683169d519606e9226a8c70424096546195ce2bac2368af2a8bf30ec621846d186d512e25b944a93a318cc31c89d0a8bb054c09a545b808e010c72b54598bc2515e2e78cdca8ab2bac2e48aeea8a702c4010812aa8a31d9c4014b5796ae19f45a852dda5ba2e12a27c6330c720aa4132544d9daa154c773544b8c6618dc23b4961807625825aec06d00de08d25a9cb5316ba19ec5ac544982da04ba9b3c061118a11c2967c4b701ea13cc29b522192aa44e41f6512d837a07047024fad8c6618dc772c4b908ed258e0d589629cf705d404082ab054e0bf2718c0f50a5d35ce14283c4956318545cc4a9d832206348f04a5f8c3635ca4ebc76713ab1c1440149d1854e09924e2cedb1dca157c72d496586921d224b1ce7b037a07047228e1f12c3042404691e091d701dc11a483181f614d23ecc70d0f52473a337c7a3259d16561f187c90b2a04da029c04300a63dc2324c8310b250e4e36086c906610156380914e80a701147cc80471f5a014c1d58f9f00aa1e743d183bd1f62192425a84af1f6a0e4c7d446498f461e740228f99008e3eb42ba8fa911d63ed41c9c7cb0cde297c7ca855307263d8a1dec1690ade12cc2d74055808a3e641d58f9f00a6011c7d6916b1ec60ef47d881690ade12cc2d791270f361f647d4839f00aa3ed21ded16b1ec601147cc83ab1f3e014c0238fad0c92154c7d484af077919260228f9913a20de47ca839f0c961e6c7da87cb14bd0ef68b58f6300a6011c7d6912708b615d432483bd1f6923ae15192208cdf1f2c31e8a9c8aeb116c23b4573918623aa1dec053008a3e641d58f9f0f96297c4eb855306f23ea47ca865108ed01567ca83790c7a2752029c0451f32011c7d68e3100a605a42b784b30b5e012c1de83b507561f84335912c80a701147cc80471f5a012c7188e2f00a601fc1de83b504f601548964053808a3e6402983ab1f3d014e0298f8b01f2014c7c581651f6201147cc80471f5a012c7188e2f076a512c02a85730102258c4b2858712c115ce7d880471f5a12d47da87cb142901562b985750f01014e0228f99008e3eb47188e2f00a615cc2ba936680a73ec4a2480451f32011c7d6805100a60154a26866b0cde3ed41db83ab05063e9c9208f9f0f960f444e28ab1114a10fc4378222a89b01147cc80471f5a38c402583bd076a12c4896544b877a0eac3f1466f8cd619bc3ef54498c4a3ecaa23cf6306f23e7aa22c23d04c1510e14f82ad0ce951061b387c5078550fe1b682c7080150f632d82a9229d50ee3838300a87305bc09353e58f0e4f923a2c0eb24f11cfe3a2873f0db950de26885c2a86b064c9128408a86703dc6a854318a7e16f29ecd3d9126d50be3cc9300a85b211443249298dee1094494542b8f760f0aa14d29b101924f6318893ca84f1c848ff542582ca0532a11c6610f9a11f42c18576a8431e6492c52818e1e18c433f9280a83f1cb488e541d929a23f439b541b8a8215daa0cc25527cd505e24a87c30aed3d1e3d88f46a82b0a041e24d4b905e352aa09c7bb2285504638082fea25744ac0c986db0811503e34187cca31718d48c5528ba2264a2c88c51438ff6450aa06c19326a14f8e9f18640a817064c2d6540981ca0d0405088391129501e9f187cca80b1f34a01c69d0cc150068e786b907d54ffe47d8924a7fb1f0490c53fb8e4248529fcc8f5110d)))) (q (q (ReplayFast.packedGroup 6 0x44bc32d55c98e020b9c32a865b097645eaae3c07b054204a41cd55c581da0d5aa97c7892a5d570e32d943d04c157064898664ab7f0d9c9848541032e151c4a4827d0059366e3d487b11b3556f61618449081156ee04680b4a5ef1a0c3c386e127be1f6419b895925ee0beaadcc2af2b6f12d435653eb8ec64faaadac2832b1a0f241e0802902ce0532ad9c2830f8a4e141e0867907961f3aad8c6790e7156be161919cab5b041c0a643ff89a21be41ff55ab858209f412255a98dd21e3432055a78b82170c2a495a589ba00b2ad1c281048956862a384db0b7d567e26891d2ab3b0954122559b89a24a9caccc77b0db922b629288aca77356149dc547b8fe651eaacbc2af0d594f7e38686e10fb21a0c9ef559585663feaac9d1ff0da25542ac8c5411255563e15e86b2861f0c3c271475785721bec36e46b78c26060c40988110d721adc3ab8ec6ab1b08c49c2958b896a125a902c6fb09ae48120fbc71b0c3602fc0fb8814ab131504953558786ce101a9a7c70728764d3c17f55858046009c0cd493b90121b1c49d53f986720acc9fc82d8ab07008c15d8e8c929f106c1598339226e3fec446894ea5374a6c8e74aa78a522a9aac0d3d7246e4bb2960c35b081e4b029f6c35b081a4fb26d9c6831b654b663fd92d8a6071fec98143ff8ff60ffa2b9c4a90ae5526e0ac949aa997128ca6552818f664a0285fc7fb217d235637288d4aadb01d49b5552b82c255b2750c1031d4152960a994a4a97f1ea4a9553f1811252fa760c5871d814f2e03793caa6af1c649f846b58d6a4d5a459c613116516662568598a497012c925448589561212a58c157296154d626d9534845b05ac116426d851e09b2abfc5d515a94cbe206932ea2e3106c8b8528f8f6e4a3a939c7ab24e55436154950caacb12d4ab24647897e191a333c4b50ccd193e25b864eaa831094aa0536f85524dbaa6fc17329bd0e0e1538382935b058c4d654c38976530aa68c62b29a14cce1449332a7cb1b849f2538987b24e2249ec71512794c9e2139326a6431f149905331854a4cc2498c7af1261247e0a8891e923b1ebc48e4319853e0c62483c2ab120d52de04594b6aafb05ac9b540538082014a2bac4af0ae93aae0748eaaaaf7114ca0f52bb8f464aea94ac4af2529469e25791a6a32700f48c955798e62033c19a5551888e1aca1b2c3652aa134e60ae8d38a5c70d2497152358c2248d2abbc7b52431141605f871d087e186c40a89591122236418986bd0a09067e155819eaaeb11d401280b2aae712fc3a382ad0d590e3e0b6838eaa4311cca908476aae303d405b556f897a16baa86c4bb2a190e3e1c794d6aadb1f2c1e8556b8f8619d2126c28f0c7a08e412655698f361952ab3c72306a955963358498aac716742bc5341820205740d89340aac304a4097802129b6096c8bb459982c21f2c2cc4003806e22f4417800308dd557e0798de2aabb1b4436d8512969303e411a489988ba11ca438c89910e12cfe5938b3f164a177c5a4555b8f721602aacc0f91aa153f627994fcaaaf03bc06a516d855a45b2aaac09b01321b72aa9c0f90a6d199e33385090931545e07a9516aaa30d8c016464f89e2193c23a554f81de14baaa6c6f90db9250e4a181950059492e0b2924a8ae715cc23752b18ff64ac2aa5c0ed14e955263b487710fc535ee25884988ea71d4c5db8ba10c122f0a3a9c7531af618446e947538c2e18346c3433382d608aa195c3330da20caa35fc7550ea61afaaa3c68f2709551640387990f423122aa1c769100955068ce87a10d922012a9fd0f70392402aa9ec95d102554ee2a485be90d3095c12241f790d207da47fd21d11fe18a2a9cc0eb24cd21a6434895aaa6f1dc41e1410d82d604a49b5810d0b8954d601280290a8e06642e25533881e0fb2a98c0f11bc702348bb4b27964e17242e785cd1661368659f8da10bda378aa97c7b30b0e4a02a1ac77f286954b637193d6aa571e14a14409d857e0272a94c4810cfa254aa93c18710be2122a36c0ff28d92d360fe85c2964f549c5a685d3164d549e2ed85d51b614dde0a8937684e309c44665525892e532424d5379822e4de2a91c0852a4523ae03d88eaaa47037405155218dfe1952a8fc23904d554769c080b0aa3712cc04055198962142c24b551789e602c2a8ac1cd0455544e913887104391d063a086ac86070de4a5242f985f21b241815511a75e121aa87c02926c9543632686a8aa1707ec9e25509804245da2b9c5730b25541e7118222aa0b05d4a70405584c20154132550382ea1f7426085aeaa0303c405854ff8ec60ebc1cc54fd88b612bc23954fb89e614baa7cc08701453a860a981cf1d4204d2a7bc2af010153d60b980eb046551b60a8949d28d94bf60fc92fca9e7021406e80c2a9e31a6c37a8748a9df4f1c0a654ed8436245c1e854eb87660eec3c054e98966125aa73c08b01d202c2a72c2052975538e22b8561090526b6083820b02990ea61d483a10f0126ae4d689ab0101538615783e2a9bf12f431585b0a9bb02344a054a38212528a9c5c0472715536e00a801d01015366009801b0101465e8cb8128a9af042c094536d90724db2427c84f0249535627380a2a9a701d403c85b2a9a312f407c852ea99f117423a54cd8256465e8cb810aa997011c22b928687070e0c132492d8a3a24b2a64c7290ce5) (ReplayFast.packedGroup 6 0x662b6dc17b087a48848e743738d061b843d4878912b2255c2a6890b11f619041b987ce8a9b1a0c31787a90fde1e244ac8957121623ec2a6892eaa0f039ca8356d98d1a1d22b6bc71d098a23d2b2cc4c92cb15b5636882feada71bec17e55a5ab4256942df56d18e32186c40656cf8cfa24c294ed2f5253a505ab66c6fb05fd58de31896368ccb1c4c3324baf8c162ebab65d133287e0a12ae7c447270d4f5e68885ed15e1158e3d685870a76238c47d8563253e3dfa99ec41526794b2e1ad92cb27ad572e13095cb2b9d4d6e1b4935aad93027c79c56c783264682b62d5bb1e595b0e37b8802ad83161c30c9118ad7f3ff42aa90fc8cab57bc32a4385870a1e02894d1392cce44a2839c581096641cab5ec03d00760e72b18c719098a4d62ad6c1632b59257e3ec895f2c61085622782149b9b18646e656bb81e24e7ab5cc1932b791d863f78760ad6f35f421556b58e36473ab59c7c51dc12ac614e828494bf297c30c8ab094bf297c5d756b18e1a1b8c94d56af8d064f94b56c54f0f99500608e8fde9afb1fe439291848ec31ad43b0892f2476255ca0046b58d761ad234ec67d24e61a744984b9997325ab430d86131af95ab66f286111b11483602687fb0df21c9498482c304fa062cb3b920cad573e8c0ef908497332f245dc860f1731483e392920ead5343d487685531fed029604280dd01491d5e3928756ad4f12d42bc56a58af615e42a18498ad473aac10656a18f7e206ab4fd4631fd95a763d092589d8f05fc763486782f6219ab4dc7c108a62062b4cd0f71f4607c4816566facde102227bc44d032613dab4bc3fb0db95a460989690ad2b12dc23d5693884e563ab48c3cb23314c7e07f8151263d564e2129592871f0e5c1c7839c921b555448652b386ce111c21392b2ad1f534c6a8423382e608ca760c13107963b02b46c7270ce14d1e3d693471efd4b7e38289d725bd5a2e25c847aad131e7c37e865aabdf00fc01e865a8cab57bc32a568788a64902b42d47724ed4b4629d92d0ad07574c13e91eead030b0c3928349203a46f43fc844326120cb40cb819504fa47848f78756acff17a42f68b0e8c7f1f342a7863eacfb05242a28118acf71a349c256798f8e34eab3bc76f06ce11148ef818f13d6062c8f050bf8f8e42fab3ac16723d9586eb0d84f8ace71b4c3c05671832650dab37c2bd08695856b0a83f0acdb1ca4338566b86ca1e0245dc53b117559a6ad0958caccf1aec3ae83eaaccb060c0bd8b4aa69716743dc934aab871e6cae156638ed21712b30c5d30bda2d2ab2fc19323bd597633c8469229d101616184490809596e3db8670acb31c74484454d8f9a15349f25657809a013c33b56558db60bf2135c26b11062162b29c07f05094bee0c992faaca308f41e2564f847a0a12b26c70b0cfe1eac331564b8e02195ab24c6ff229d4c7e98f8132a347468c10e56218dfe195aaa8c2bd2aa122ee318962080c322ec030410b821604b2ad5c3692b55591e26b85c2abeb1e4c37295f52359591613e9388a5cb1e749725643889e4bfab09c35f09a2589c13e95ab0b860cac1c39612ac83113c8e3563f8dda18fab1ec14b0419487e108820f018a487ab1dc6310e2a2422b1cc5410f0158de38a88f4ac6b167c0bb4f7f8f123dfa33ac7c50ce957a63c495e8ac671cc426b86dcac6311b49f2562f811a0682b16c283078158ae3e2828307892236341888cab734e14adc8230ac5307f41154f7f8f5a3dfa486d379034122363738641121a23e4446892505ae1ae439c5627a86e56848b056258e1e1a0c370846d27ca240e4818736ac4705fc5e156218f6624bab0cc2692b3b0f2c1e050978cf219ba810c3632b392b8e2ea8ae287e71fcc47888f7125e48ec35d83f29f13425c7c481f12041567615d959c88bb18cc38092bb08ba5862b0fc2c104fe0912b0bc03d00720be232ad3b12c2e1952b0ec02500520662968c7ad25a1586e2908476ac334aec3379617897611caafbc46d2bed58563ae8908ac2708141df56118f863b82b07d47923050b6604f86f305b140ae03d8075069d02ce07980b29f431bcc4844f699f4240ac0ef8f689f43076c0eb8fa0ac1b3ee47ed81f11eb9582e7948ef703e23c4ab04c2bd06c2108c20352ad88464ab2b03c53d0c22581626485bc9c031c3c39d4dfd8b82170c3bf86db080d37e67008df90cfa37f2b01c6831bfd13de20486d10db620743b885c489df13bc27b86dcac034c2caee55ff837606fc78755fd811e02c2afdd58903353a36746808d060157e6213920aabef1b8434193e52beb240c39c503f906a241222ec45d0db93f0e7e181bd207d57ce3888738abe31edc33955ef84b200b2899c443226557b6ae195cb08e547a601291e8abd71124ad750cb80f201f4115503f9f8606c481f4feb9fd615448654fc39f8606ac7e855e98f5a161c3e855e78cf2091c32a4493809e124c01655e585420a12af1c0f51bc557168c9832d066a0a94ae25403a8061f3aaf0c1690299577e35295dd81ee08aa9e0c28327814bfe3e292feab3356642df4d538bd617546a955db8096012410955d981f60d5aaebc193128f251c36d85c29bbf37c46c986091bbd57563bf83f90b89574e196922f066957461b695850811573e3558654a87b50f4355914eab97570c03f84bb2b9557368f98284ab97098432a512f8caa)) (q (ReplayFast.packedGroup 6 0x5b3c6df44cb8f4233a45bc87a12f22132c4aa88270a0a224e2f78aea89975e7c3d4923310224bac21b84ca8a0b370c3b587ff0816224c2828cb4912710dc21f926f181514163b4914b02f213446e1979f0ffe102c3d487670eca2bac20f81c317be44fc15e870719924bdc0fb8ce50eae302a125c24b0a0a21de2f38aea8a0b092c65744cb98161dac937979919c511663d49703266a503a125c5e10bbe02f63d08afa817711f4282400f856e10fcbcf87a91b860dc43c187630e3e3b84338826908fa3abc49a8505017a02ec1a18897112621dc265800f08b2092a657c7a119d130163d48c75195e1c7c2b186730ce24e14651826908fa301497a8505192959663d08b890bbe2de28e2c7b11671204e8e288129a7f06749b082bd05fd2c2e5858b2f0bde34fa5cec60f1739570615b965887e70fcc2de54178ed21d8c2c052ef8fde1c6426289091162256497783ea8ad304c413495c10ad12f3e33d8bcea5271ca43d1879d0ed21d8ca0b84950b364a4abd1c70d10255e863b492a6af3f5e9cbd0879d2f46174cbcf57a98cf624f2bcfc7692f3d5e9e3ce87a11a595e863d0879d1a5a5e84bd157a581f614c2bd1c79d19cd5e863ce8b0b8bd217b4585579fa54e3412bcec94b11f6253448987ab0f061dac3b186632c321f3a6e1c7a31b86338294ec7830ed24a72bcdc44322665e661c5962c896b12d415486acac5b1dac3b1962c87ff0ffc8a55797891e1602b48d7370df60d2413b8749097e1aa26e1cdc30bda1e8c57949318f56237c49845658f061d8c47188fb0aca5a443e857958e32183c406578b889a206a6e1c7a10f46346a6ddc95912ae242c47d978a98431c3c3888c209b6f34143418cfe9b6b36d46e1867d1b7536ce6d98db6af275d8cbc8cce915d6176c66e5763aec617b42e98aee9bf719fc33d8dfaaf1f01f403d86a70fcd5e361b99702af171ea4b5757898966126abc3c09303315e1607b8356af074c349bb54f7897e53dabc0cfb303ae40eabbfc4d72e9948762ff87b124395df63dd87e4aef7033c8b1851909355de63d4880caeeb0b04ad1409982961f1c39880cf089e085410980f92eea09f413b9777267615fc2bd809909121dfc19887eb07855dde0b984bd01015dd622791c323fa55e424782c526b54e9601180270341220642b88812749559e04280c0aabf0bb4aaf554b81da552cab380d6aee71e6440157718fb615b43c0576fa1ae3fb42a990d2ae5b05ac0935705909a048ab7cc02100ea04aa95ac2c3256959de39282b906925c1419746b7887a1adab19c6332df1483e3fd920ea30b1fe48c255d1858e5742ad1c7f92c6554ae14d952aa7e303849f853cb80ce4f2a979c7b12e5919963d78664a5bf1fd496f527b8daa59da8d6c793235930be1b495a287071bb4979424184820e0a2cac1570b29309e3c3927a983f309c6178481183d3e167c28fdb038e3ca2bb6d76b10065c6c3b186cf102d5dae36086c7102e1dc42df52158d824852bb4c76324315a363de968c91e323c447b892f24761aee35d83f09a933524581c5ed0bd22c0a6a4cb3b0bd63522bb3c5d50bd632e26e8cdd10baa2ceabb2c5c90bc22bbabb1cd070baa2beaba7c07d2e9d159e02380430acd5d862ef8cc4aeb35d64bafc5ed2ebb17a4573575b8bc217745735759998a17ac57d57578dfa57babaac68d0cad5d4e2a79002aea301d4297574d819e458a9ffc6e10d06503c9ff974cae9f01d4298574d8e1e1cdaba1c0892e855d2e68e86831a554d7607f935cae931b9470057338f865ccaba3c41715a15d167bf958915d9259637d872512c95d0e0f18862acbb1c3439b55338ff218d43959184960f1bbc3748b06a5b71c8c96d49b182ae26c2274c7372cba13a2322c17f2a65092e1258644ae8318bc375973cae7f1b3c27c573d8fe61c6c15b8908a81f1e1ca07571d8fea5c72b9dc73125c11ade926913b0d6d5ce630c8dd0ae6f0ae4392834906595cd633f893cae6712542c057318c2a33b2b97c7190c1e2052932c5c10b861da4932572d8e32185440a57258e365c92b95c2b9065d5ca636386cf0e910baeab7862c85bb0b7417586dcae4f06cc79657258e32307aa08c2bd28215c8e159833905b10d3e15e834eae431bd432ac7a30ca95c7e3b88816ae3b1cc496f571badd2200ab57c7892d5d5c6637d8748adb31c7cb6c57178f1211b4a0357158f465b82b89c6c70b895c4638f8562ae1f1b0427c84b70a694f9e1b0839d02124f9ab86c48f08cd5c2e2d9857cae131344b749244ae0f255c40a529f804e0662110c4c50e6e4a7c27f421f843e016411055c1ab822392b82d4e705f95b6637a96d8adaf0adcb6b54078d06501c9f24fa18fe60ad42628fa0a4d71e2493557038f524872b71d6e30baa2bc2b80c5331e8d20ce3768832adff55540d0561588260ad43739614adfb10dc3ec53478f1214ec9a356fba2761f62b7cc6350d463bc27fdcff728c641627c9cf931ff559b63e2966caa030234a8056f788761f62b7ad0a70af95b8eb718cfcade710fc8e756f18dee2022b77c71902f610f430d922110295bb621e93ecadc74f5c57896e32dd7134492c96e98ed216fab73c7a1100d5b862c3853b0f12237447d96e10aad5b961ad87a926ab10ec38d82b726a95b8e2f58cbaadc359747bf52a1887a452430c92a0adbf15048a656ddaaaa) (q (ReplayFast.packedGroup 6 0x143a3afc1830992570445888f312661d7c2de48938f5a120438a88928a1f1c3c2874b31801e2cc46754c058df64b8a5ffc7f32dad2fee26884f90a4a378a343c7a30aea5a2c3434bd18f56508a598c00f0f422cc45e8967f1ac92fd62ef8d3097a31e840078d310ed24a9c0079660966317a45984bb58ed21d8c2cf81410af52dc63d6928496631e840078d3095c707eca9c4ad78c0a361a49ac93507fe32d249ac7a11989246648c94d3258a035c7c34919a1264c8c7d748238bda25b2007c7a1001e208c3b492a72eb1245e2f68aba9167146c94948978ba617b459a48938cfa5012411c395001f003c3b2c765195d003e66e88232f3e003c3d48dc30f061da43b1860f0c16336c0a58cc90af65ccca0b858319c611f433e88df1239208e0078cdd0c262de2408c71b2de51d963b492a70e6f224c65a450f8d061cda007c00f0a1e1da495386438f425e4231fc5e7167d1536a57885a8a1f1da400792a7072b1e84bb1400f8f42003c1c5d75919d1003e287979f1b861ba4007839503260e2ca5f840b0b590e2e38c871b07150e56baf839487ff17b457343958a1e370c3c18c6b072a1d9444b4395801e5e7c3d487830ed61da422783ff19c656cc141893723fa44fc8928cdb23ba33221c5c76b0ed25ae40c9935118110d762c696e284970d7441140bd8aca341a007c38b2f3e092c6e187a10a0a34a41c5979f04961ea400780bd2466203438d83950baa2b543d0979b16b50e5638c87a10ed20e54bcd8ded227e36321cac71b2e4a44fc61640bd92ae23ec4ac89131216003c1c5979f04961ea46e187a10f061dac3b487630a9a02f42f588110cfa0ffc93996cf0f9a18fc1e582690a9e1bb41e286432726091c1ca842307ee2ffc8a58bf49023092c05e89570f425d8c12585eb07165e7c3d087630aca5c4469140bd871602f22a6c7a1049616d4bb1400f8716003c12587a10a9a322c4088ae3194d20461c5800f0f422dc4bcf824b0f52370c3b48763227e562464a8ca30e325b442c3853b2a52255cb888cac8a9b0e2c00787a116e2370cbcf824b0a0a1ea43b487630ba2329c89f8c952da225644ab890b24d646b433c8c048a0b36ecb8144cb8dd21ea4265438b84960e2c28285ed15e91416bcf8dc30dd21ea43c184cb8cfa48cc4ac8957121623ec31f43ffa466245c4ab40bb8e3e5844338826901750e2e125979f0f52370c00787a1071610dc40885e90bda36ec4ab97632f3e1e843b4876307fe31dc633871f2b12158c63643ff95ee25b44b897590e3e0ffa1c5c24b2f3e1ea42e9800f1b861dac3b4838b1296255c3ff880d08161c6438d84cb227e30249378c68899731bcbcd8c0e87171dac125979f0f52174c6e186e9001e1e843c188fb099656cc1c59429081617a42f697630a0a31b4ac48c668a0b100436d91af15d90e2e38c871b181230348a08c0e801f5e7c3d48dc30f061dac007838b0dd21ffc48c94bf1296251438988fb224a204421b843d16ce56cc5c1438b8f425e7c125800f0a9a238c1f287a910160e2c22a8505046211f49428935171233e4683920911661c6466b4935af3e1ea412587a10a9a238c40583e507161154282823108fa4a1447c8dc3270a19e48d68565998a562467c45058f425e7c125800f0a9a23ec47c85050f52370c40889552272159433e926b1efe2e246628cf9249a562468346878ed21d8c2bb45658f42348a1c5c7a12f3e092c007854d11f214143d48dc30f46159434389350996245c6ee958921ce357c1c5846d235a437c87d87cb08f612e487f4935af3e1ea43d0891717a222cc6f6491791f64704bcf8dc30ed61d8cb67961924e51a1ebcf87a90f421594007854d11f61a1c282881512aa44e45c48c1b056e0fbc0bd8afa8d0f5e7c3d487830ed656ca2b2c7a12f3e092c007854d11f614143d486b90e261c6498384cb12aa44e41f78565176a2f4494e8b9e8acb1c4cbcf87a90f421e0c3b5817b0aca56cc5ad45658e362b5a2a6c50512ae4c1a112c15f044a245c1e641f7898a5d02007c00f03ee1054ba34505887a2e220fbc7a1001e2fbc2098afa801f5e7c6e187a1001e07dc5c48d29087a4f32265d79f0b0e14ec2b241f78f42003c5c4843d2f3e092c3d48afb02f607da1f3d2a71a0d07de57d87690ece5d8cbac81c31afa44fc60d81f719ad003e166979f04961ea46e1862f0f421d9c37485d3082e0f9c39a84cb102217a44ac8957121623ec55d976315ce35f4ba28ad50cf219f4343973d001e2bd2265c43d15750f9e20b824b2f3e370c26583e7087a2e142a697028997092cbcf87a91b8620446dd8af684975e7c3d48dc30496132c282824b0eca132a44bc6e91232302a3b2c41715d5132e2658c6a8a0b1ffc4a29125102210f45bc424b89961e845d58c9d04961e84bcf843d17f61ea4408895522724524598424b8f422eac2658c9d087a5e7c6e1824b279a3712125c7a12f3e132c64e8bab049636c43d48dc30a0a3094978895711f61d9449a8dbf0cfa5e7c3d4880b0f061dac3b18896926b1e84bcf824b1b622eac2658c9d0a0a30943b287a925e2255c47d87631dc219e43d4880b0f061dac44bc4552b3a1f3a3b2c7a904d224d405f851b1ad914163d0979f099632745d5843d0f52370c3b282830a0a36fc8e087132e0d1d9615c83490eca1d9c3ab8725210e0cba282c2690506) (ReplayFast.packedGroup 6 0x1ec9b55539809254e248cc6350c6e24622cbc59306ba165a1ffc6390c6e00e41ff4915853e0c6c48a55f5810e0394050430382b60c0aae3c31f2979570607895bd82e258a2ad9c0eb2305569e0b895dcab3b1df43b392930732521aac5c2f3296d389e06f80e71c4d52be72981071c75475e39c91d70acd4946a57804d0d961b542249251295f1df4a57558380f608aaaa2c0eb066554e601d86390c6e024c084802caa535994b118acea5c7394472f865f1cad3b7e9718d2a9d5b3ab47784ed38bce17846e54e939da618f47494ead9d5a197c76f54afa95e56f2a8dc3892891541e7788ed50c7a3a62a57c18b031e4782a28d4d922ed51362e78d08a53b4a74a11c6c328a15066a268e46937746f44dd540785460a12a02c1f904554f3619784549d4b1dbc3b387e29d173a2c31e8ea4a6a705941154f8d88363e32969c4c125a5363e385870f1b1d4d262ed8d089c433a6475b82d11c414d1e74c8ebd06f2391a94ec6d30ef616fc94e52f780f201dc35352e3983a0ce45f852df8cf657d2962cd9f1ade18246d552938c6618e417382a504c538fe0878e3e91bf1eac3c3867d11be198a908c4c10d4d4536a69912b897a14d27fcc6c90da21d224f5d507123d24ae07181590372086a164d203125643fc93d8ff9088a484415087c706ce27ac89582810592429c1f1800f22994a16942904b036a3cb2942c1ab03823c7a249c4931fbe07047884493837a4a12164d0ff0f8e0d9c22289eb24223fe40a581750592063c0c58492a25724ac7fc844524220a843e3814b2d9644ac21283e302ea05c494982130a1615e2949c07d25254ade26384c919654a766848afd0bb634c2949c1752d4944ae1b3844522565e4a927c4bd154e16ca6d4c4bd249d2cfe85590d905a23d52332c5670d064d244a5446ba466478c33242c9888a48440b6817521fe3fe415087c706ce27ac0a5840908d659f416484928c7f18fc5938b3f0bc236a2942c1c71e59124e3e3828109265bd2495d0ff088a48441b38a011ff20a84895892b246f33f45759223a8ae337a67ed76515e2175467e51cf981e0ce45f1446bab7a11ac1424403acde100a8e0c02b05021262495c14b0f8e558c2ce892b0ed2150c3ef91810a3a55928dfc6c12e7d46ce21a913292f325e420c89d8a2931c043479568a1ff11141b3912b13fa27d64fa90e78baa25b286fc35d0fa1424e5ec809f15bd3ebe3b187691b853cf6b6185309dc31cb426685129b631c64bbc4d75a366426a5d9c9192e991186395828308c24b7a5cdd5a122c2569a4a3c6932cb50fd66d88c771aea34ac1fa89471bf90fd61fa894783262eca1fac9472c8e0fd4b2f8b9a9aeb35d45b08dc72b12358a6e2c799282535d66e2861b1ae9377638082572b053716b638b849b87012c02785809aeb45046694bb399ea18645c24b9b9766186430a8b9a97672ecc30d8d749b7f1f1c1b487809b63573c63b4d918dde34f26c6d1e10ff2003c3c08547283200b26afc55b0abe40ea657c9f513ee020205bc0b1016e1bec047486382ae218a656c04f2a3519161ad8644994f104c95b4c2d881e1ada11dc25504752ffe20a82b508762cc638d8590943b0f0410383c4943306e479e493983a23e9249ac53f2c092466258849a91671ec430c881491570cdc19544518f661142419c00f0ff21b4c26e966a90571fe4b3985c48f471314ba089588f4314ec3d887608f3b102c20695448e97136406685128e2f114cb5046bf90560fc2343c6bf2e5d190e31a86330d51187648583828b2322ac2c8875126a516468e7874b1155159e37185268acb18bc3f982b51065118633b867308c2562a235c36d058e1022228c715237d0dbe096946306dd0ffe046802c87cf1fe4b1c4395887a186c40a438f841e024c109433b801e00f401d839a8497003c1c7423b84b206068c981058cee12d433940bd853a571a007c643017a174cbcf8dc30f420e5400786831a51003e1ca80bd2f3e190c007833b1b861e843c183710a76161c3d687cd126e232c2b3893f121646b449c91f10c5e1fc49a38a1917123314694860d0dc2501c2e492230c8211acb71810504760604b038ca6830306040c1824a872b5da459840bd817a0e54598876322a65e84bcf8643001e161c3d68b311b861e843b189352e2e17a490c8d90872b0e5432140bd8c860f9c2f48769017a4a9c49a40bd87ce02f432143e796625da46e1979f0c861e843b48d292c4a0f9c49a433d8e2a54a219dcb3108a62ffa030c6830cfa347a007c00f0c8617a42e98061017b17b457740618c861da495383fe801f2cc4616845108a6111cbcf864312325b8c6e1862f0f42003c63d8cf91712306c69193fb116634a466b86e12c4a1d7c05e400f9b865e7c33e87ab0cba2cc4616845108a6111c32189192dc6003c3d1879d0f421da463d8a1d19f228645c48c1b27f61c5c3518d290dc232b468392a70d0e159423696252e2e57dc888858f0b220cec19e80610c3932b631785d1198a1d7c653c51519ad1d7e3f9875e9947086457749198ec62cc440d8b3108a6596448c85df0c852466598845108a65e7c321858d0c3e1e743d08ca309f6181460d80bf1dd22462651cb310f42335c9218cf8985b2cc45ffc76310352c9633e893c8ecb17342f38b248c871d943214933a46e1ffa3afc6110ebd24863178bff1242))))) (q (q (q (ReplayFast.packedGroup 6 0x12c398916309ae1334aae901d0d8e0cd419b8437089e22e43e385811f5e4a9446089930bf2265c28d9563287a26844d293df133523067d7804f0096184c3038a7b0a36558ca1e8a8515124f7c53f48b9917218643098a6891732644305899290ff03bc43f487190e2088a04bc0d5004a008c04a8097232a594c24c488586360d5243fc4b10a1614c2432c03100825192410cc1d0c7f10f46014485a652003ca6b43ff9c46086a1f4c7f50ff610ba138c5bf0a210616369877b0b7e016e31f8b271b41016601c86390c6e4b52028c6d30d8613e2008c05d1daa038c06f8e1300b2380c4e289151c3e383c02d8e1b08ae197c0088e0700a2382408181cf030a121c9d7945c830b016c70d85611c39014676a805b1c36115ca9c8e051c3a076c2b09511123d004607180591c26271470f80df1c062454707805b1c36197c02880491c7e0042028ced50c6618d401e81851531004602c80e31c26037c70189151c1e271470f805b1c36197c0248ed50ede1dec36a877d0c6618d470480110076058c0288e17080e31d41f48e19041626b42bb8e1d1b5207541528bcb030b18f4706405180b2038c70980df1c06245470789c51c3e016c70d865f1daa18cc31a92931c1a18f468a401181c601647048e1301be380c48a8e0f138a387c02d8e1b0cbe012406d8ed50c6618d40c292931c1a18f40088a991c4e478470c81d3028a2f2a008c05901c6384c06f8e03122a383c70682391daa271470f8e050202069402d8e1b0cbe115c028805d006e020c1388e1903a6004441088cf10ca121424381870c123872138ced5138a387c706863d1c0a1df4319876704160e9c70e8e15073607541bc8b6a830b382470281a5122a383c4e28e1f0daa1df43b38e17080e06141388e1904160e9c70e959d072e38f40ea8ab684e318d41f481d318ea2ae432f80cd04e2386a0c2c9151c1e271470f80490c6a389c70c83e903a625a463a8ab923c2197c0a389191c3504f645183cc80b3037c717805900b7142c13840598d86384c02d955f0ece201476a804912c21dec36985bf07fe00e404591e101fa24544e286390c664cc402c876f0c6a160409e84fb030a21fc7198e431c6e38e4720863d0cbe15846ec487f80b2017476a86330aaa06f40908849109a231c461887f1b4636e42eb847090ff3b542348e93090a3a2a0c2ce5f1d2e3bac7228ec512c63b740ed856106f64d7209ec76f07fe384c3be808b122a48bc10483c880b7012401c808b23c2384c48a89c50c7218cc998805101b61df445c805b245e03541828927027a09c40a280fd1daa1b4c3bd86351c96393c7288e5725c608e422b826d18ea17140c2887e84e318d431b8d7a827b384c4e28ef080b7384c4e28ef10c72384c3199331138a022c024803923c203f445c84fb0a16230406d813d03aa016a09ec9151daa1dbc36586d50efa18d47348e671c9639d424282391c4e197c466881d081239c463a8885253a10ec136405b8c72384c3199331138a022c024803923c203f445c84fb0a1623043be87670ede1dec415891500b6036c76a84690d96379c713881d19564a740688305027a3a2c74984850cbe09c209ec50b009200e404591e10ede1dec3198bbb0c1617e45d88bc50aee04f428a8da9068a4c5a713c20b063e03426f3ced50c6618d472792e30c7a16dc6f34cab8116012401c91e1042e051410741859daa00dc3198635047218f440f81851bcd23063be87670ede1dec4158e13122a014406d8ed5006e1b5431986351d523a5473b8e5b1db63bac11c88c108ae18f432f84851796379c464820b103e10240c28caa938b12fc8fa48c1839a074c068831f1d9922e645c81cf03b639da45cce130116012401c91e101fa245402c805d01b63b5445c80d509f6142c4608ea91d4e115c2b08e270269230607e80590266384c02e885910a623044358e3b0356271476d8623043d27160988ed508ae120c2428561138a3bac25e91f49c773b5473b94e31ce922e631c8e130c664cc404580490072478448a805b060a38ec42d88b9110a39a4a8f8e669c7703f402c81329173384c18f8305011602bc48a86390c664cc402d885b117222147298e3b1d22547c7514e539d3e547c7474e3b87d21102135c26b0265389e42c88c10905384e0738e131c4e012471d8e531d663ac271dc1bd035638ec4b08e6a9d67076c7594eb19ca6012401c808b23c203f47598623043e21ac429945d0ab2158448c8eb09ca7012401c808b23c21dbc3bd877d0ece394c1ff8e6b10563acc0ea93b30b6e05145d253b3809200e404591e1295e155476a530d81c64ecc9868ea4a44f129c91340ed81da571a752c1a729f137466e883ab28b5190e7528642a52f1b2c36a86350c720a841429189074a03ec94b4b4396b62cac2e98b429cdb06ac0e18e6c90e321c41a04e1381ce038c709566b8abe19226e8c047008a3a9a44bc8971ba1512e08189b0a34f142c8d34ed5a8963b52b32c15126b9598627d86031731596e07c822aacb31dbc31986350ece148c31586a324ea1f8a8fac6330c6a1d1c8fa563980ce08d272cc62b2ab127164e28e590ab6157472b4e599db2158472c52fd82ca4bf21ffc04b021e0ffa71ace35038e382aa16d42d030d15f6025804f0af94b5602492d4ac4705bc25e85b0ac33188c0e081530439581e0b58b48ac0b) (ReplayFast.packedGroup 6 0xcea10ac6e90de226e200cc72f117202041988a6508660cc43e988b90102085400c8a590c16295200cc0cf089e0064bbf849b270a0a0c46342158fa610cc06788b901025364a6d82152282237a219c33111720204346937f1172020400c87d3089e23340a58793070646d424c8635270a258c21948cd8d1a0cc445c8081147a185452a468d866222e4040872f14c910ce4b494e086631f4c22788b9010200643978331029610cc3468383126216cc4b18499236a23345298a950bee2a3a466c8cd14f2180c52149318032113c0a587930706167449891fd06be0f8a498c0190e5e0a0c24c91b5126228ec2e88a8e926300641418499236a24c43078a310bd625da498c9911451237e87f81a08f271f1c1e183bf0efe0a0c24c85808d1b22e404087d3066243fca6c94db019e08548a081a088670cc445c80810fa6052c2278433019e14545ae821288670cc43e9814b089e22e40408019007a00fc21986ff2bde195c3b594172aca47f2219d4db29b222e404087d3066210cc1c185830f8e052c22780190e5e1a34ac4859d0d5a4e1424c858123861dfc13491c707961e4c4988aa11556294c5578aa90e1e237a498c60f1492292c34e8a4e8f2729f45478a8315022a1c3c9867b12611a361c1814b089e00642d98963093246d43464963a70a0a0c3ee83be8d1b43fc0a5844f0d1923362fc860f148d1a360d08b5d041d10ce1c187c70296006437c85230b66018c24c85810ed2200c01743838f8e052c2bd96a50efe590a198c7d311720204397833108661a341c188cd0a2e258c52985fd0a462a524b1c5170bfe18542918a46919b28ec2ff86151466146c5144383917202043e9833108661a3422780190e5e233451d8a350c1618545188a292efe033c24d9385050619e4356957906563e4415882b905860cdc4e689b30706278a466c8b901021f4c19884330d1a006439788cd2b1a125c4b386a712c625cc4ba8615149619ec5264975955619ec5544973807600fc4b98a53155212048028555221125ce01c803f0c2a290c268897309f21c0c2f68a5092c72a8c30a8a48919b1f4c22788b90102006406784cd17660a0c4be468d889e00643978a2f14da1a3446693850506563433c86ad2af2033c7c882b105720b0c19589d3136e279c19b8383870610347c948cd803223342668bb2919b00e401f896714ce13444ba84f90e0617b4539468d94ee145c52086030a4629aa219c3310fa6113c45c8081007a00fc3978919086629dc5178a730dfe57bc32b93b10f3619e44e98a710d1a29bc3558713237a5e7489b89b68d1b1bfcaf7879b007a00fc9d8844f07c658b2219c8b901020cc43e9844f003210cc2ff860b0c2a23349c282832b1a1a34abc80cf12f5233600c803d007e258c466879b0cb61b1c37f8bb31451233601e803f2dc61aac46686570dfe28a24b1c6f52bde5b8c3b488cd14864a9c5144433807a00fc3978a3b0dfe57bc32b87690f362abc21986ab0a2e259c9538a8e88671dac22782312c5a4bfc23e8ec086631f4c22788b901020064a6c94db0662258c21980cf09ae2ecc9c282830d1a25f6abc897b86560ae41ab4433923210cc2f48a728867006424b958d09c21cbc4bd8a531552120429889191566006401f91bd13761bd451597212bde16bc55789dd0ed6161c20d96b9086643ba4bdc61513e1259e4b3860b0c12294a4b3c97d14ed258e4bf89190e5e258c55985d3151d258e48c860b0bd22a2a466c019007a00fc5d9851b0d8e57bc32b879b0d550cc63e9844f1172020400c872f119a126c4b1897b12ce1cc4067955d06620cdc4bf85ff0c1629e453e8a810a361c4c96f8a8292ff1744533496792f61cbc45c80810fa623344b1896714ce25f63078a4092f71cbc45c80810fa623344b187ef0032126cbbf8967148229b453784c508da1bac49391bd136e25ecb1b890524d644c45388f9113a525ee15882b52cbe279a4b3c72f117202043e988cd12c613842988615149211b45258019093600fc8de89b512ce156c4bd85af149e1aa433e910c92f700f401f8f91139e0924854496788da00fc88549638032126c01c803f14ee2aa4550846d0ba22a3cbbf8a5309023d2c49389bb013e25ea493c4e10a6123362278019270a0a0cac680cf118f55e419582b90e8e0d5a3e9c8b901021cbca6d88c7124e26ac3f78967131623348a0814d131e17fc3d8853b132a14544c28987133211b44b1938512fe19e44be91ad06be3e4419d890b13460f2c49f85870fa5258e4cc898f003200fc24d899d0a36267c353896292ff18bc46687c5270a0a0c33c91ad120a20d41ac835b0792110c4bf4987923217a44d34967930e262c30a898f2b1226142f58966924f231c45c80810e5e32bc49389932b122624514861b1475264e4c9861b0c2e29da4c9ca530c3229024c4c9890c3626462f5897293131cbc2f5897a92d31f1c007835f07cd249e46391411172020449388ce92c719ec88485612065249e30c89f892331e7cbab4915801e0d7cb5e48cf8e5e288a466c7890f2e268c7c8897c918f22e4040872f13fa288c309898091731cbc45c8a2691870134025877f0ee20f22460c04d00921b6c3678334917322e446089f30c2a27ea460c04f009a012c3e385810efe15041e4844f1182184c30d8a449183262430789929173013c118804d0092)) (q (ReplayFast.packedGroup 6 0x597c2a540178dea1a6cab4401587860c641e24013802a0cc41658a23002e284c00c87590f56004c5048437248100661e58017002a24542058a1312ee00bc3c680190cca283200cc2cb27fa288a009c015122a102c00989df003226f415b8977005e24cc1f5402f8026277c00a803f005e4aec502402f802a00f401f802f27622812017c9af005e00547c88977082a263c4bb8015001e281450986f50f0a2834293871106720b3c4a6402f92ee005401e803f0dbe4ec410a40138596288c00a8019001e00ec01e915108463be41b0806d00261f042238073137a25b44fa89fd270613dc06a89f1130200bc05f8070805f0054036806f001e00ec01e9151045601cc00c84231df200e40174073888e00543e0800f007600f48a88423003226f44d7833910322832038c03b00723bec0dc8f5e805f3c8c0e38fd0802f3e4400ac975143600bc4f68017135e00644de89c9002a19e44ca8657129e281200ac015141a263c01789c912ea1c4450d89ed0f221b8c00b89af08360ce48eb4017803201b4038801506aa25d44c88016805f01b40398015005e249a214c3392b2900be01784288caf0054506402f802a28344bb941f139200644de86e3086e560422389de802f10bcb0b401593920b2c511807100de00bc1f18019002a005c01e803f12ee195c50286f5130a196c14287630ed60f141e093fb27a1195e32b807100e618ec35487bd284e277a3dec7bd1039195ea1389df0f82195c502881d8dd200644de95810e4210dc40e4657807a00fc32b402f92ea286c4448975005e27b2490c53b126124668648f3905aa4282408c6c1102d1ce637089208cb31e64219c9d5085510a61658a228677003c9f742d9801e5b0a169c43b056e3b1a165c98f059626641698919140a283400c806d00e20d54037803b007e01cca108caf13da11b480190d3067226bc4cb897313910b4e50987a905a6256447e801900da01c41658355133224644c7871b007a283450286e10d061ce419c89af132e585c8f289c913be102c4c542d3931e1c6c40896b5130210dc21d89df21fe27e47a395d713f90b3e47e803d007e57bc32c86df2b610b2e2198a1b05b210a4037803b007200f403882cb08160b3c1698915133a3c0c4e483e306ee3cba165c4291232281437686f70fea0b6419b898f05660b3438d80190072004c00b803d1c4225e44e48915084a0b2c4ef843b101e4d6449b84c31f220d7c36e8a1306761c7c1e59273141125e648c8a0512fa10a216cc42905b2102c4bc8919122a26744bd82cd003201bc01d803d00e23be450283e3049242741bb8fe092f70b64205897a92f30b64205843312f224544ec497988660b64214837112f10b6621982d91435262e1ad935485b30b642148919059a006401e8ef91392281412490a085b3263c21482b30e36003c4cc8915084a25b44ef843b101e221c16c925913d910a6219842914361bdc4cf898b135d267e4c78429133e24544e48a1306b61ea49aa840f12d9267e21484331436267637b899b8f322012214c4330852286a4ccc433143510a621489af0d1e109c20589df1392263c1ad93550f52284a214c429135d265e00c806d00e210a41aa9616932b00f401f9620932710444114991803201b401c803d00e21c1c15e835505f9263e00c89bc904710ec411498ba9160af44ef49898f6217fca1449478e3e251a411c2b71661164620a85908867208c21949858dea26124c3c43b25d9261601e803f2ea900be37c802e919f052c1df44cb92b223f4b2e401989963e4400c48b98e1a1ce2347c6f72ee5006621984cb119e01bc036803d007e01c403989c90f2e22e44d78985140a2464515879b0cb2196c3478a1b141a1b7c504841b0e1a1ebc00c9428930b25f44d748b99392132c4678039002e00f415c91bd141a22e4502898513da1c1c9a782fd08160cdc4c394211435261e370870d0ffe253447e873a917300f401f88b8930b10cc01d803f08da25b408e900292cf1eec9c2823105061f741e2934d089e4ef2265c433130e233c4bb8a130f0a01bc036807100e600644b384cb128a4494b818db1130a19e49c28aa51496145c2f48a36930b233c4bb8a130f52259c4a588fb129a242c4c38785130a5ab4b1f4987919e01bc036807100e600644b38945224a48cc4b38945224a26244c3967b1411261e50988cf00e201bc03680730032259c4a291252e06261c33c8db1129623ec52d8a9914923dfc9048a6c92cf25dc4c286f114261e14293840b226624544b3498980e201bc03680730032233c50997031419261e01e803f270a2a9454c86578dea195a4c2c9af237a283415c88cf12ee284c037806d00e201cc38686e3130e522c2058984930f10cc4bb87070bd227b24c2c019297d25fe38686e3285125de50d897592ea01bc036807100e632bc4f6897721ce27f24bec24900de01b401d803d00e201cc657896d023a3f924bbc703007200fc4bb497b922a27224bbc4d109f125d6039897500de01c40368cae92eb17ac4b64973823a25b24b3d1370a4e10544e34825808620924a4c2c326120d9c90482830f8a55e44a449638c0636c23e9c7d309f124c6317925691bf07ac0f1901e919b3e1c0f38f66918f41b41bd907a91731e6c95c47d3899a14d23c9c0cf2aba55e2346c481236d10ce037806d00e201cc657433186be) (q (ReplayFast.packedGroup 6 0x5e3a405c61f101536a63cc88069b4f07140df8fda9b43147428c80809b1b1b1c3608049009e144a5d7cbaf1b9a2ee25d7c613175d356e15b947a995f52e4309861b16292866305860f162525264a48f2720fe07147eb4949943206ec4a44cad9e7e3fcc0dc908099571dcc2004bc3819e0e4a5dbcbb70c0e18042fd8dd2976f32ac5e185f5176d32ae2ff85f9175931563dc96a70fbd297e52f86070c0617fc5ca480b901617e43038b96984f5364a6d81a098430c8c84386dc978b103c4c54bb18c0e5e8a50cca191fe12e6e9c49193164d2dae00783d90fc10fbe15b843b07dd20ce26d883296bb1e649224b318496003c03d82a729ae0e62593c35f07b20e6a55cc78921bd2ade3c388f911f619043e7824707960e5a4a4cfd7037e3c1a3d0c79706b61e8219ac72b0586110c14193091292574c0498334956701f49614aaf85520abc1cd4aab945209f4abc40c981920d1cb95493186b624c2162c283058921a615d886895530aac15382f8954f13cc239408f811e5472552c631090223522bbc5410aed0c6634186e1154e2a9460e87a90632303c26597948633302c5528c1d154e58946039589181a161c18c4aa5aeda2a946074aa798122a9c9cd8c1c954f30245548c0f154e302c28a85d1180d2aa63d48aa72282302c60685872e2e14546034aa798222a9c5528c0f18165bac2ee8c06954f30449ee8c1a954b55fc60546ff8c6a1bfa551ccc10672301a4c2c2c32612110c4608984954318cc3cd878091031ebc679426b91e623dc060d23b1369001e1af8396800b0a2c440884301820014003826a858b1ca49a18491019e113c19a82c5058229ac01681452c852a7621d931495330a941cb4a958f361f823a5c4b10a16553a1bfc7990d260dfcb2b92170fbe12f40ba80388e830a74b27469584f61a54b5946ff8f8a1ca4b2b91f7092a4bd414082a30e9615dc3bb8a3309b2144c25f80ef012a020453a873d1e121bfc3a04577a5ea47dc1518281092a1f1439496570aee5ccc0a48169145229f4289474b82961d2c5198580951f0ce4af94a8b8f6a1f8a544c69b0cdd2a1e0468198950b12dc2984a83a7260e6a540c2270452020253fc93d23c647724a9c713090218544a948d78e0e1fe4268933714a513fe3d984810e2a1824264853f11ae13fa009c013252d29f60098da894f7004c9284a798026493a53bc0131b1920ce009883294e7004c6564a7180262e6a537c0132eed29b600992da94d7004c9ad4a6980264582533c0132b49299600990be94b7004c9064a59802649ea52ac0132b7d294e009962694a3004c90f48ad802622b2527c0132c2529360098aa69497004c925436580260d924a1c0131285067e009819e925b004c4964a49802650d2523c01324492916009916c9487004c54e4a41802639ea51ec01322b128ee00992d8946f004c99d4a3580264c0a519c013214d28c600991e687bb004c1ee47eb80261faa517c013224528a600991f8944f004c8f74a23802647aa50dc0132311284e0099180805b004c016408180260202506c7fb0ff20672504c1572cd528162eb8aee85a33d0c16890a489bf0fdc217409b8136137a04cc013013127fe2a38541093d204e409856693fb523440249f9802612f491e49f5a43607bc0ee902293e3055409949ed8f725dc24d9c7111365279e071961888c31f14230450f8dc2143a449c7871125278e37d9676817b003c05e49df8eee0faa4eec7fb256918fe21f863e8c8712fc321480b901659824ecc4bf2cb1275631c8dbe872b1c641ca499782a2265a444c0ef11112526221894885130a24a8f49d38a865c324e7c70d1841273606e956693930dacb3e49c7801e4afa4dec00f25610e5e0078396873b003c1ce4399801e0e623d2c00f0f4926ee021903a8e8b07ec3a249b9801e4dba4dbc00f184d26d63f9961493671b9c9fc49af8d9e5c3a446c787111926b63e295b49357003c9f349a78f624a824d2c7f92b31268e01b94ca933f356c76a49998026130415689fe932f03fc08f464b801e192a4cac995211a42640fa8f8a932b265488181dd1f6526560f081df1f4d26464c88b8b0c0a33624c8c6070c062dda48ac915083e10745eb498fadc6337a30ec61d12b1261600981970d9e135cb4149818f32019c027804b00d61d8c3b4970a92fb155407f8151272d25ee027804b0a82556a4bcd2a70962491a4bbc3b30f0125d60b7948512ea1ee42d5497582de4e321cdc00f073525ce009935b23f925b6254854f000514be84380d701a614d429780950e4a55322fbc4fb2cc22e642fb8bc2929f004ca7b49338ac23a82493c1cf02691f2e79d8f570f963d4a48ad17115b124460ef821c9113142c069481daae202c4178808e90331eb438784810cfe1ef6330891109fd1d6600987710fbe552415792a88deb033c398844924f919963d487af1bd5196e3c2878f1b4d195e3c2879118a913de5618ba50bda2f02242c6150c362eb220dc0e31d490fae0b7848486630f64007836724d20e6c21191928633185422c42218e1e23f446c822085af131438784fe859f024c3f442cb81f20cca10ac6e705660ce416b40739fee06e47a14071804a00a40d0406f81de4df2036c707057e02ac17e403f8376525201ec08d2bf64d8201dc157026900be009802e8073004c07d802fa2da067c3f040198592) (ReplayFast.packedGroup 6 0x8342e18e2315993f863da87f702d24f44014811302223f82807c62b22ce44aa5c6c5ef0bda2e327fad2610d825dcc8078ff525ae137c759975915d540560ac81531f7d404e25584a72215403e8bc94d0a00b05640af8feea00740640ed90689feb498436097730d9e170c2884ff38826105c5f74f699ed242127f8c1c31fed3f960e490849fc32a847724e3d9c7a2b627eec1750b55075e7d481d720693f5e5788cbb997617ac66f41b983723ce22a5c45f0a953f4e0e48f6d036241027e5cacb1c473f2c71181ab1f993f4644b8b22959b2b3456185d3157d1d963b28ce89f9f1c1c17286dc9eb71cd47ad4fb79f6e436a72bc0e71cad3f2e0de8e239c46412a0d7c1ad035e3d0a7e2c70705fd3ef60dc8f1e9f6f42d432f90d4800b03840024f4781c23d1a7dac2e92c953e4e18f91449f233e44825902303ca42327c8cf9120ba076480c4f9183a64a327c3c77302313dae03c8f0727593cc655985b09d2b3cc474a81d1039e3daa7c0cfed0aaa434a717c8cd1c5e3df40eb901892371cbc48d4f79897a14da7b9d229030d38be0e88e2e9edf097c5934f6d837a070c0d58fc49ecf04aca66802122ee01427b2c5df15d53d7e2ef85c917813d0633583c49e47177c2e48d069e0b3c8c7a08f05037e3fa2791d0751e4607147e84f5b982244d42e691ce9e97418c0ed901495972b245608abf157a54bc5654f4782aa00127a0c1b903763cd278ec20729753c0682285c49aab3c046aa4efb9df63f2c0dc8f1c9e772b5421a8afb15d22bb456889150c2e0ce486344ff95ea2bbc57484ff15d93cce1fb84309e5f2b4419c8ad49e570d7c1cc4f27857629c2792c36507313c3e7878cbb2ec232d2787cf0f1a2217a466f4f0f8bba178c6744041808601026b9c72f1ae53c1e03f8f0680f301e403a85ae9e1313043558f0780f616ba16fc2ef05bd011e1c280469e072db420b8b889e0357fc7a081b91fe93bee0d281a71e1d3be636086d10d960e1417e4eeb8f020bd403683649db71c04a1e4ecd919a06f47344ec79cfe06dc7314ec5881e107463d48a782be229a563c2a526e20e7c9a648939d8a2b245638ac1157a224c5654ec59d8a070c0de8ff49d8b420c0e48fdc9d831b1c9634eb78d825b52759ceb71d6607240e58f009d6f070c0394eb39e4a071c7ea4d55a1063f740e28f2a979f1a0c33f8d5496a71cd45a9400980122f3a758cfdd1e5606b48244b53a8ce2d4a754c4b309390bd617182f49d4f0d7c1cd4ea5856a51ea751c6e10f0e4f8ca074c138632304a6c7c70d1b1d3a7e22393109d2f1b1cb2a48c79f1e335a1bac8c71f9e3f4c1ba8fd49bf737ecb018df69d171e442b3463982be53b202ac2e706a1011e02a93710c7101060238040979f3a2c7dc81551fa52f3674b94731a31000627380008fa712f43e94bcb979e2f3433f8bca979f1a0c5e74e978d0651a274acf7903ae404a738d01703be3d924f3c31706a100260ac8e708007076c4f340018006000401b882f1076139ca6a8009250d000641d80008c7318e43c04e9385260a6c84f4035806a18f425593669d23013414f8080918f231c1bb837920dd3a3e83c8f9d03ae40a24fac9f51f4e42340eb902e8347024c10481a29d17056c0ac8151203539ee75c8eb70f0139d602680809cd739ac7c080dd1e4517c62db85f09cd3237c7344b6b8f762daa738c15f02a63eea735c0e301be3bea3e9c7d30a6d2d063ff878d16812a8e5518bda87a70a5c1e9484f8e56595a1e9c15b109e0f4a734cf5b1f82075c7db4e6789e6530a257c04f095e020272fc10303ce51aa72dc159043501060208f6c9caf03840728ef69ca703fc09b412582b2468c0924a0980862822728d03d03ae3ed2727c1df03ae3ef2725c30b28113916023922698232f9419c8c109c8707ac04481869c8303d429b4e3f8e021e6c8a74e3b923e4c749bb4e3990a6524a71bc7770eda05940b9857a95af17ec56b4977a2d6003c4bb40b385d202ca145ce371c720a6414590b69c7338dc857828f218538de146829b052e42ca451d0b905164312450c201284921d614994a51142228c4298875292204ca2a6c1510a9a524a532c36714c90016184800492ef15b44bb4e33834e069478848df919a237c717c1cf03aa3dba6a8cadf1576060c57748cd9aa2237c4664d519ee6403c0f890469603459c6a8491984064c8a050d78301411d0e2aa84e7038e2c021abc7430e0a0d5a408c7b50f32204440142d192323ccc16845cb95ce172c5774e2783963cb2711c1b11fbd29eeaa1913e93bb29ec4ee4e21801e18d43e2937286ff1edc1bf4e1f9446474a70dc42723b13866316894f82e203e44a74e17857218cc38086dc9c2b41cc51b4591856a16421c2c00f07092ffe3788bfe9c27042498c4a7d809229f2707c29b0066056c9c54e0d96f62e2c3058b7c9c1313cc07a84b702d6545cab8947d0102009412e84789c0f03d425b94fa8c9b03ec3a384bf0a6112ee11e91a5009a12ec326919305ba288ca674e0582e616aa6f2c7ed2595237e0e888de91674b0489d88b29b734ca46dc4bb78f6218648b448e1890216e447091b696e754a45b9438f871e06825d7cbb7175e2f246eb860d1bc9380e7018f0d03623c6a701c1b5038e3f226f3c04b009a0efa6ecc04d054602026e6c21910cd36fe3db87e29b73042ca24812f0f6e)))) (q (q (ReplayFast.packedGroup 6 0x1fe03f81751f26082c39a80ef14de3d2a105ce5904150e8610883a70419082e03f81750e6a12f42d987d70fb60ecc1d080f5259e390427693a71436274c8d7820b2bc602349bd917d05ca091436b82132bb6043c01646d787b2137a105c211041a15b42b786d704150e8639a807f02ea12f42d983b30742052c4f64a6fa282562429649ed84263ccc26f83871d2e272e8d7805a87671f6c3fa94231006508436086c70a5a144c2b583a913950e860ba84bd0b66468402d82110fea508c1d089ed0419082e10583b30a261b2c3c046d78d9a1b5c28941419f5a0142063d1a100b501fe03f8a6f1cb235a425e91a10e6a083c79d8141018e16cc7a5cf4b1ef129be03f8d6923421cd47ae80c7041629ba7aec07f1ad2396479dd1a10e6a08347b68fb49ad3468439a8f5d2299142607c853480ff01fc39a850922823cea284c07f040a1cd428480c714df016c7bc87030a16505c401450980fe1cd479d41479bb20cb203fc07f2282562439a852c80ff1cd47b594d300fe4d846f182f705ca016c3fa8d6913ae200c0a381170ec645349c085090b0101fe7b594d31f1205cc2d9806b00fe29ba7dac1411f2712f42d94f89a946124c5e74847908e0d027b5c7351ed63db602d873d8f721fd490b92832ee6508436086c30d8e1b24289873d092a4bda7b5c7351ebb14b47a5d42100b53cee077912a9e3704548e34f138b9e17942f08d369e1315c41094ef79e26071c7dc4ee19dee071c7ae4e95a33210aa747d0372072197c8134e858c1e455a738c7e1242e003c2174e6f95e2377ebad8aea8c73039c14b86389ad302346f1842703412f3e67e8aea972342640e08f54971b591c82285c28d032e345c885eb175512e625c86810bda176c6b44b15a016071c7aa49039206190250ccbcf14322c5430a8b34979f2cf45a5860916411ed65e787b49b9f457ca4794e7296e1334b8e4d779aee377a277c4691daa0ca419184ee9aef373c307860b1aed373e6c186151b9d39a68e891d5117125f64d18e5112fa4f1272bc6e3297d394672881ab03823c6a728d047036a3ca2719cafd15de182c57643b384220ecc1064d5d81ce037c7cd4d579a963f4c7b681b71f81352e7e98f6d1fa92b2e565904703623f6a565c1ab037a3f224d1d4751d0525f674281ab1cf113660e181ab1cdd027626c809c92833f3caf148dfa7aa1cea121c02304862502449c8932096408c0f39098919b03bc93c4893a006073c0ea903a8fd33cb427390908f6b35746ab44ff8212068202ac4ff00aa05bcab744ffa4c2015436587b50fee0faa02ac05502d213fcab741d7898245ea02ac4ff0fd2531c39a84ff25461fa478484e1112601540eb8e3327563aa479d84f3119a394407992a31bc63ed45e648cd9cd2237c4668e95037a3d2c4be8e708fd301540eb80f30fee268c3f4489389fe224ca63805503ae03cc3fb88931347454c3b7872d1039224e27f805503ae38cc9d592a30b061cd44d18f09159613ccaaf80f31bc63ed45e5889295974eac71984ff1ed5268e0eb87e98e6a3e4a27bc1df03b63dc20ebc4ff03ae531c0eb91530ede1cb425e805501ea4eac95187f7278a2b2a0ebc4bd00aa13fc71980f509ee4eac95187351d52457c298912b00823a3c2708f0909e613b430f8e511f7a075c4ca90130532039c01b89a30fd20fdc72b47e99f7a039c80a88171a9513de27f8055254603d425e84f71d52142428587e9298e02c227bc05501ea4eac95187f7097a13dc8a9872d0ede4f147708acb8fd202c227bc4bd00aa13fc71980f527564a8c39a853109da3dac72b8de31c362b2c1fb881b0ee22aec2df84f69597205c5654f6ba5463f2a4d1ce6911be233474a81591e9615544d144f789ee17542ed8baa9caf02340ce953b033113fe02a8e331cae45e493086cf25464b5c9d584ff0b7e1524ae78a8689ff160c95e881709fd395e719917924c21b3c95185830b86388c27f4e3380aa03c40b993ab045535b63b583c4959b10c421782f30735205e40b8ff11fbd205e0de8fe48d0312e46b685d51b0912e65888b1f0ba62c52219d3610419015602a8e33086605a43e088170b5e12e48df44338e6a01547b5858300aa38cc39a92a31e124eac2198acd0926145475485250a2a4a8c175814f0d02421c93385c309fd1a060208e570c3e2b2c7c48e8f1ca23ef414c86811a953e2601980311e211a06344868116b139467288f889f7b408c84c81f11f153e4e25e97a49e773e4c92e91449e63308453a4e33a73638ca766c4bd1e6138ce39a8055097a01e42984acd80aa16a222fc1591a9510ce9d5805502e601e4115407380e642121bec37d1c663ef47e64385886610ba02acacd24d21ed493086cb159a1fdc02a91bf07b22c9c1c2845f1529015656692630e6a3b3402a8b269dcb4eac95e4ecd8f6a49845668ecd2b9e1cd495186c10da21694772977308613b9600782fd070e096c12f86a70fc13b3693086c116bb5dcc7874acd96ba1cd49308ff5237e12e4368926326160d442d58acd28760a942928354952b3b949b28a949cd708249364b5da4c21b443608acd05fe3fd45ae873522f2403c9318eb327563cec55d4acda2f249847fa91bf0d82498c96b8acd2ee6494c226842e959b1cd48bc9261201e1b3c36092d72546160c7f0977309be170c5668ecd09fd395e72b8e6a959b) (ReplayFast.packedGroup 6 0xaec01649e3a202189c84649e193c2179c2f08ce893c33d9457d49c38ff247ea4c8c9911385272e12a824a93874264313911893231884311909492f73d8c1848fe692a3181c21e93ed22764c1a297c0ef0a5d21de0ba91ec8ecb445c88d865f218119667918764828f0ae44b28725028d168e15a86be8b431c8c28944ab81ce038c79b43b585320a5c87043819daa12ac2518edc86ab339468b846d1981005e1aa9423002d0d5600b86d31395005e2d185a106aa39f400b87990cb20ed4b6f8380876b25ec1a543819c8239f200bc38106aa168c2d08659002e280c1a540179cfa1964abb83b50b42168c1aa83810cb210c4205834905ce0d2c4e180171526278454b89511521219e91d953c87630a04016438187021a3c1c083b106aa168c3dc85a100b615044de897b069610d21c0c3b107021e64b6f8baa87030ec41f28355005e016c1fa96c725ba0e0484c43b58f7215044de843487630ec440883b1085e016c2a0833a87630ec434783b106aa168c2d0840b153610c41a482e70696005c50f89e1137e2544503434b86960d3404043b1805e339401785e115ed0d561d8957706aa00bc686435586aa573c1d8435587620d543cc883086ab0ec4017957719ca0d541d8802f2aee172468143b190ce337c43b8e7d0f721e642a091430f7219646b08e7d10ee1bdc3cc89e307ce219c2d1840b07620ed45bc8c6b15d633244c88dcd181521de4338cdf10ee33a21dac7250e921f743508a7d24920cac1da8ba093c71fe4391913d2aaa2c5a433c6590d1e219a1d8c7b90f320f9c92c8455076225a47a28725085653c49b889e290cf4f5c7878bf50cb2358473e8e930c0e145c43385df1cfa1ee42a089bd0ff20fac6b0822f18963ba47388afa90cf181c2ef840b18f6335c7748afb0862219c6be8c1a9d27177c5c44e7d8cb21a3c02d4e71823a3f6a6b0c2c91ac1394e3f787af24fe48ca062c725018a4b82720c969085536be37788229ad30f7c0404d618cb21a3c217896900b52a6e6898ceb0bc22bf232cca9b0f322eacb6f865897970474805465997562a6c4b48658975700bc67e8ce495371ee4017805b0ff215041f58a9b045e0d541f289bd07ea2eac6d792dd21312eae1178af71a1a311c96e9400953746840c98354947331dc21d8c1693cf44ec54e488586b65bba03fc023253d00be03f802f2526271476a84690e6a3bc4a838d61138a18cc31a87671756394c0278ead153520c690a88028d4b548c9af89cc870305cc91f435592d210ba0ebd14113b500be03f8735097a4ea441884cd005e1fd438181d70a1a0b7c4f341d78e6a01fc25e88312752133401781d701f60d5425e8d691ca616ca1aac069009e458c1aa41d78d4a5c74985402f805e4f8439a807f097a20c47208a392752133407d83810092142c2869417110a394c0eb85b30e6a1a9498582ef231a0b7cae49185033a3bcc2b58bca87031cd425e883127c227d48a083809ca71ee42d18038910b1f0c8fb9443110900be39a807f097a20c47208a391ca6033c985802f0b65394e72c82129c831cd403f84bd1062390439a807f097a4ea44188f3309be528c1738e5302ea4c2c1cd87792785394e25e8b270b6500be3dc80fb097a01240174a3980fe12f407d804b0ae205a40cf8a451472485c2d94d698f3216ca51ccd6900fe12f40b4804b01f63a44522819f0b6615c451c8e709ad315bc39a807f097a4ea441884cd1ad2490c0a5845507ee390689e805a9ad30c7c8b1402f8a16505c0174bc78ed60f025dcc1eb1f052eae25e876f0ece168c00987e0974f3f1c183830b1f312e960f981f51ee12e861b38e949733052c1174b4196822e640f281e91ee12e667be81ef20312d067d3902f03c64172243c4570946121a0dcc1b91fd92c5e5069379033606641fc83e695af214c435892a957b0a5414d828b073e4272493c103124d0616a11818489ef13dc7de423381e208ca553d39309251f4e55e8b210c0e2c5a27bc4f72f010506087931880ff050403f81691f251cf69bb88490417214c553407f828201fc10587350e7a4532105c4bd15ae521494184bd045e1cd4a69914d0a6e4504381820b23d2067423b96932bc61f4a56bc4bd290a08bc39a914d22824af4105ce231126082a562ca6b078517de2fb8b9910162e82488c0df1221204e386881286af1ba45a042ad855a0d5a1bfc6f706fd2a3e3738a8e924f054c49344858c1e121255fc15127752a9e0a88e5294df1f0474f4a55852e3a4a528c7dd2a0927b625b8aa693bf1dc44ef44e98dca13a201cc4bd0071274e92c8f3c81771f0c05d48218e4a5a423dec44314a91c562278a508b9b1c543de456b9d1239f40ea8eee87030e045e38bb90ba62e9a0a0c73514de050402d43819ebe2e942e68baa82831ee40a087db28425dcc36386c128461fd42d087350ad61e041c09413070915ae2b593ce8daf2e644058ad682831b5c2d0873510421b5c0a0800f085e10d415e879b0b421cd439e85350a5a1c1c17e94ad09f2134402d41418dae168439a814110431cf49d341418dae1cd439e81410a591cf68a0805a8283050436b807f0f72168439a853500ca1cf402d83e709a2575239ec431070a016c3fc854109a254d477c8eea8daf168439a94210a6e14b4077873c8c7f09cc1e243b3904218fc21c8c7c84172afc56185c91589)) (q (ReplayFast.packedGroup 6 0x33e466b87b10c2a47744ab895511c644e466292a70ee21d946128c3116e25c4460f4765a86e05e4953877b0ee21dfc3fc8bc507de102c7f98a1f1896272c529430f8a46335c6628cf9098a5c943d8861518362a741878959081e3fccba08c4b1512346a187c6150f62131415b843b153a279c4ac89551122244cba091392cce4bbc36f830f0eca2dac33c893d0d3637da3b2cc65085e318c2408a2b252a43c23a7c5230d5f17bc2f68cb48a8f10ec7cc4533896212720a3d3ab028d11ae5a6862c85af1b8c3c2867f283a159a0a3c14719f2400c0a3c14705ae34c2233c7bb0ff20f647918b6b25ce0d7c2a389df1e562c9c5578431152a4aec90842d78b22051e23581471a510886b808fe4828f11ac11082d708ce325463a81471961119e110846b05ae119c8ba8cd70a66477453f89550cfe47c47f28dee8a6737b46ff8fe50a665c0a233c22108d6335c30a8d230902119c88b42d798f6363c16b91750f6220344aa91f11f9d196e3dd92e707d649a224fc42f08ce43c216bccd70c2a47744ac88d91226348c2408a7f2f52114416b867904d2127c2078ff31a3619bc625449f8cb6127c878842f0cde40846ac8a9f14a5196e2188ff521e1127e84589791c7e3562235c2210e9e11ac24f8d270bb636046f4861523ba12044ab88e316e2369224fcd8f0d5e1b8c3d884170bb6127c30a865b2851127e3d88d831f7635fa235c74f0442127c63a846b19260fd469391dd0902255c4718b71193511ae63a8c690c2a47742408a7f12b211ac33c867f11b209a416b8c8912f21d9224fc78d082e1ec46c786e31fce1854a5f94290f1e568424f92131b793f9e20b87b119a23eec66a474f97ee08843a749ff8bb617b46d2474f8e9e1e32233c49f223e12744ff84668e9f363c20b86e310461ec47f3861528524fa4227878f0e9e3fc467184810ad108861108cf9200717b466d4221844234c42c8c5ed19d508862c88c7b0f6234a466b870d0c2a20344aa87c523e208847e74ca78e5609fc33b42218ff218d46948cd7143e18548ee895912aa44e41108ca708163fcc2078c4b07164a9c529877f1395088666b843b18361cac11882211feb25e46624ca78d6a329c66286e51fe9329ea1b817907de329c60d953317dd3fd626282212e7a1cac60d4fcf99ae3f9468345918b222fde2f68c6a8d5f176c63745918b222fdc357878c9a7b17b46734bf7a02a1e362f68ce48d5f105c371870d0bb633347e78d048b23400c20b87b11a7a176c3578d030dc61c3494d85910f1e1e345fb900f1b4534f620b8437087634f48ee8955104e3fd43c7878d1816551c6704d3da0263022357c417202a406c30a86af02f250dc2f685ef1a79406e2f68d6aa02b59a47ed501385064e22807c25f2291400e20b8fe723ba25544138ff11feb17b42b38ce49fe31e3c3c88c3a9fcf17b46644fe58c1224d27f0c6e52c613f6e20b86e310464fa27eac61513cd3f0629f817f0c123f0449a4fd3881e279a7e7c615297d15a63d993890ad24f6a478c43b1f5916f647885bc94b3064c902877b26a12926af283c89183137426d88c09187111452c8dc511862922460c8c100593f2e22295d69f9343d4816855d21ed3f1e15e965e84431b9411045cd890217327e0c35b0f1623c63f988f0926b05fc49a41478cfe29fa062c44f069203140a34fbd870a36a2555c44f05722aacb8e4fbb8dc61e143868567285225344a5891311f624727dcc43b2df60fba48ec67f123a156c3e6434f85860d3a35cc6b90d7d279e21d89e708593ed601080b1250930466088d0c9f333e649794ee99dd23d0a7c5d4a30925369e3bd876f1f1532b66d38cac9f5b5ad47ccd13b07dd3e4e80581bb2131369e6d38f2903763c321b6c2c706da09127c5c77d148620aa7c4c30b061a42c27c1c27b29912af61b3942a94ab1da43b887e08523295455e90a30522430a7bcc7f90d8e1b3c26895fc9edb0a3414b90b4957b0a6455e4f6b979a345c0308d269ec30a9c1df4261854e09827afc07d00ea14d27aecce50b0a33d27a5ccf918da104461e4aa995520be41c6c38d07c51f963b3876f0fc93d1646183dc913312dc44c4f3d810e022477e4f3b9436549279bc693280d301675b82f9180a1becb8c864b073e08f4b6c95cc8c7f1dc43bf863e9e471eec73e4d6d8f7635b43f14f1382ae05740b08fba9e1f2224012951892733c3c0e989389e1f416c0ee8f7a9df3412c7c581e921193bc612982449baf440c0ec903a9b13393c7b044ff811a13fa5e4c0ff1361168e3c885a294bf297c6eb8bc90c2e36224dbc683136d1876341861c9dd749549a246978d2e1edc24592989dd307048424bb78e1a2eda76ec79106b61afa756c5552011389e0e18e269c2f1cc470b4e9f8bce178461244cb89965e8a74ac0f526c13a4e14183be9cfb003c9b94e7186d20f1271cce3910d5119e25b84b108cd20ce1cb93eb0efe20cc2e24e4184fe0cba6e6c7a927b21f3a6b4c70d2e0216f26b0c991131d2fd631787f306b640fc8984a2f832628ba5d5cbe708da2f6a5d0cf130b9524c63f989308b1b4cfc66d858d19ed2c5e996932f17ad248665a892119792a6e2f08a978bca32d2549cc6d0b0a31aa48ac41d18810f861f08d68883f245457d8bef0832312a20ac4151fe62f6420f8c7a882b2b7c568841515f52a4603e97509407) (q (ReplayFast.packedGroup 6 0x17ac5ef414793e613a4a1b8179254e14e4b84840b09a21c14ad0822105a6051c4da42218f521fcc8ee895912aa244c89c822106b61e2c35d85b889d307342748cdb196e051c287d62519e113a638282cd0e1a0c1430a91dd12b2234c46c891311fa5cd4287879f13fe1b94262974909d21404b2e829901c2211c4e649ff88c232fa287c50f08c234524f9c8f72a664a9c29c8c4919ce33dc690835b0f2e18543188e5283ef279c0fb842b2e123324482c5eb196507de0fb890493cf1e647de41f78e0a5c2426895a103ee0fbc4dac2f32c35241666a8ccb0f5233240fb8cb3199e161cb8b426b84d63f92463cced02fe1324307870d19ee2f84b81895912aa44e44da48b19a0a5cd468087a3846256342318e208ecb118468042d393f60b4a2a3c9f307de096453843ef93e60b4ead58a7084433124b9a84611889051e4fd814683ef27cc0a3ca7104ae56aa060c1f7018230746048719044103060fb80c119d6051ca10969d23b2102c16987651a5d0b4e2ea8d86828f33ac66385d11a1103060fb80c10a8e50843d192592d3a4764941876308160fbc2ea843b05a61ec430a92f3028e279c4ac895718c2316c4898b252e2231721f7cd9b07de05fc5e28c508f47148c669454783ee030494185470f4617542f58d4f1a8a1bdc3d8861510063f4c0078c4e8f471e8c407c5d919691e8e21d8d371b2e368c3d192f28a8f33242ea85eb1a650fbe21d83ef0a8e48ec6cb895d2e5d07deb7581f7118d1a662f58c0683ef03040fb87a08d2f17ac66341f783ee102c49d41f78d2e10ec932817903ee1ea47d641f7a4ca05e41f788b12506349c37b971b09861a642a38d4703ee376a34ccd352e82362a34bc7990d1e49943c6817919a6151c67a40c1939e1a644ff80c1183a273c11040c18d2e0304205840f248a003c62640c1a8420304697469794a61754a1087030d2e102c2079245001e30fa34bc43b056e203c48289370d2e1ea43ec8fb9178a255cb5781b119da30fcb8a8cfe94a750846cd8cdd14a6102c2079245001e30ea529c17f1f7235dc8aa49ff8d32252646b85eb127b176466e48d7aece32d2427d76718151a66b7586990f43331c2f58cea8d33273c34c970928424a9ca1b840b0efe1dc44278c19137e30246068c0b14e24774a978957182a23ec14087a12bd1213e0bc843b1f723eb43d88cf68f430f2c50e469991ae1a643d088c68d33102c207869922de003c6218c3b186e3124b128c388f431e846a0884f02f2170c26181770dce1b945ed47a188760adc3d088f70f522f147f08c3691ef339c2f58cc28f4330e466587a11991235e3cc8fbd1b5249946a0840b02f2213c463cc070bd6302a427c3ef1162222c427854717c25c8c65b484f99665c8c5ee478d8816104c97c8bea8183336467d8d090eca05fc2648fe51a8223cc47b80c117e108866078c09044230323b2ccfb1a12313439cc7ad1f811a66205841322de4be45ed8bdd17da2f5439c8be68d2f35dc8ab817f1a0905de15b843b26b1051e6c08c291faa317a031c14718f6018cabd81768cc33d0c0da90588ad342147a181a720b111ae1608e4088cf4e4c1be42798e621a5c13c8a8082ef018c0bb898f0a2a144416284d70ad105de031898f0a2a1444031898f0a2a05dc0a384d708ce537c546964708d6043474a85139e92071c7fe446780c6263c28a96470c5a3a547c543a19bf637e20bbc98f00c6051c28a8661131e018c28c851d09ae05dc72c913f169a3d14aa44177931e018c0a384d70a32145428e851b02ee2a3423392e7085e144c9a8954907ba01241d04513a7424b9c74a869928c63c141038209226a3adc289804f09360f7401587e7280e35b2233c5150a36169cb23913f26d63a543bd8eb308ce10ba34cd36128c625220bbc1770a2a19820bbc7290f6e595c28c8699150205da34cc2750f6e1a64a6482a10fcd05de28e851904ea1ca43db965707ba1d3c040813f02ee1d94285932114e11d9610692e728c509d639487b72cae24b453887b70d3209d4a64474f8f6e1a647c1427984f21a64af8469b8cfe39a2330cd070bb233120a3c0632af6051c031851b131d127e08e854c87170cdc5e14147828e2fda162c7c50589051e031898f028e0e2c2c8878d082e1b8c41186610f0a1ea42b396b1129a10dc489869b0a2a127c2f78cbe8d371ea46068fbb1829198628a8b0a893f1c2c33f964d0cc209a423e87928717018c2c887c5058a1ca4b2b86351fb6305c2f68bff071627fc46b8bf88717105c41185ed1b21051e031898f028e127c67d9349253a119c675838b1a5634947f88c4d0a761b8c3188de4893f400c24f85150bb617bc65c449f89ae127c2b4d5a12ef5127e3c687b1082e1b8c41189bf182a302c318878f0a763794600800f1b4e119a0a3c7bb058a051c2c842c5909e0b121c5c7b10f6634920a3c5ed1fb63392031c1472d36018a062c35f089e4f6c5b58a0127261a6c34f80c517350c3e2f68cdc80c7263c0a380632f250b4e6768c0d19b61324307853d05a5018e3a780630a46322c2f58c9c80c71d3c698874f19f21d3c187806319ae185422791dd12ae238c47d8ce91a5a4b445b895e902623e3c1e58e9280c7148c22780631a923672031c06319ae1c6430a8ce9118e348c29d85691896103c24f430f8e9e31ec3a78d31061e1d94270838a8ecb) (ReplayFast.packedGroup 6 0x31489f87692d8634ac135913f0ed25b0c0868d272c8e05e43c687a911e21dc43bf823b182d043689f87692d861dc426b94212ee64a0c08687051b1a451cab88267092628e45a696be819f0314067851b1b49033e26b913f2c8e56843b487710ef605e4b618dc714ba366453887b10f1a23c461180cf0e625dfcbbd977509621474235827f055a5492062c51503020314bb38735227e591c6a0877f0ee214540a38281047633ec6068179065a09e2140d13f09ae5dcc9418ab5021a3634133873506a21aa47c08275867230320a3d6470a2a06440bc913f0ee21dfc39a814704761524ad086971a821ec413c82748477568426b87312efe2ecc027823b14e109e621d96b511e225642058413121645bc5f68bab27ca2f9a13ac275137e1bf432a4275982630620a3cd41227e135ca109773250636a455a8d8d0816099c086873506a2051c76f8f80821b1dec08689df0c59051e3d8814684cf568426b8274828f591c0bc88f10d310316062826b19d903160c0826b13ce342429d8d05028e03120c0ccdb0e6a0a04007969d1a82337426b913f2c8e568413c928310061dfc3b8854902f20644add86c11b1a00b41338bb30302587a13cc4d72c8e5684bb981792b7636341338275976609d413c862c84cf1cd41a8826705823b7c6a196c917f90b063d888f118150a0666e826ba27e24ec3b48384847708ecb0f426788262f7a11fc49328724a120a3cc3f0f6618c43f9835b0f16227441a8e53122624dc48e40c5818a1eb46848c3f178a34041628c0e818b37c46308deb0f622f141628c2a81834eac0608063018a327c0a385d51951051e64f96eb0bd63232062c98f00c60304062823f03ee051c64b8ca12dd609aa0a3c14718d60a04291861504ce4994b61818d001e04b42f58bcb18690a0630a89e9194a349cad08a71004629ac8ee895711c623ec9688b712bd204c424083cb18ea1f14a0a4147991e3244b758146847f08fca1087992d8617ac643423f8d1e326a062c0c118fa030406281f78baa31aa062c0c100c60314b758c6e818b018c06080c503ee31b430a91dd12ae238c47d823f04b317ac635423f93ca32146408c892a5e57a49688a7118ea0f2c09887c5050239c2062d421018a32342f58c9e818b08fca1080c52842096464b826b8bd6320a12cd4210c2a096464c82678bd6321212cd7730e0a1b1ca1194210f321fd493285bf2b761dc458a93c9172108fea1081f7991e051e2f58c7e818b176463340c1a756018c3fa898f0182051c11f80c51a825a7466c8d530fe64b146d58d9f17fa350c49a84c90f460ad437988f32c763702062c23f0b7203040a3823f03ee031412c82670baa5a746a086150fea1fcc6828cb917c613143d182b50de63404240963b11ca2dc2133d69d101e337212cc00f2d86334a062c2590baa03146814259818a33920fbc23f028e030412c8d4103ee231c3fa861523ba25644aa891323e224d44584259a8423504bb3870d1992336c66e92b717be05fc135423f828e003c0608d4104ce5b0c11f84e9155a113c538928310060b04ad586c12b8908fe0a3800f2d86099c06087f5047e33946938a0f19a633d453887a30a76161cad58d1f12a609647b5423f84ce051c060833d0182350439a800f07de33dc4fd82d317c229c42278247047e0964ae2841319e21b04287888d100a0cdc52743ef8fea03046a083ef06e2073430a853b0a8e104c15a87390e065c24953943717f61dfc3b8817908d247744ab895511ba238c47d913907e21d443b2858725a23dfcaf485570d1615323b2ca1714e256ac13e838714391ce63fa83ef0bd6330ca9787a3197d151e5f6952f0f462fa21f7c547199633541f78ccf0f62161c12386db8d063a8a19ec7f51992336c8ee89591226339cb9a87a319c5099e0a380c128424a0c3d082670d1e0cf4672426784ce1aee2878cda8d5317ac5f9450f8bd632da133d7730d8e16fc3b88d4104ce0cf62f589ef14e2113cb224267999218543f989f717be32d46708a71056a18bc55288d519c611f4653414784ce279c35d8267028e16e2196c7a919ed051e13381471876175461f41478182051c13389e7065a14ec2ea8ccd0c2a340c682858725065bc467f842b067a1d92196c40f0f62332466e8fc119cd099e0a380c1065a099c6e396eb1ac5099e196826719e90cb64f395a10dee1c9429196f12e36200c932928308561b6c3b1834912ca407425f8e9514e2125c17e8ca704a61aa2133c2672b420cb430a96eb24ca4a0ca31847920161554889432d84ce5bac482426793ce099c1968d9914ae5bc4538844f04fa5cdc215432d9876103c1ad9265127605e40c6838508561da42df832d086e2304672827d2e6d0cb691092f284cf56846b58a3f0e4a29c4227958d25060b0413e95ab1042099c1964147828e143c4f386bb8d76367c2ea8dd28d771aec2ea8d088d7731646e48dab1ade103c39c450f828e03044f384e999f63364ad08ceb1a5e54bcac68d24828f03040a384e90a1e16e666d85d519d9143e4f3850f0baa1854682952f2e06255c47d8f7f0eca10ac8b78db68a1f185466e8fe51052256cb818ce689d303040a381f7999a17546644147ab42279c0fb814708562c5cb84916f08f223dc3d4870d09d2336c2878cb689d31fcc30a91dd21d63b0c4ac895728be0d6c4908fa10443)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0406783ef8bc230ea067c4290582007c13583ef0bc2515c2c6861f0b5217f46758ce718d61ec44b185e50f16103c067895912ae32d448988fb0f9a19e49c2853319c61204b9a90ef1db25adc67243ef8582516416085e107de0dfc3cc826b058210a42fe8ceb18d61ec41ad840f019e1334922868f085633948ee953311fe2554671913926ae1af40d583f0899b2a5c16043ef86fe1e6413582c1085217f42c28a9319d61ec438c80cf152e4914347842b1eba4774a99895919c6236448988fd09024d5c22885030d6209a405c844f07dd09ae16085cf04d5131e2f08ce684d70b041359671153510a600f82c10bc23322160c2c100c60dfc226911d10361b043b1880288274a54b4643ef91561cea1bfc9e10475007eabd801e842b178466d401f803e173c00f821504d50cf69968b1718650cde8e78d02842b0cf410a801f0c3e0cdcb7585a90b1a44641bf85ff196e2f8404f95711ea50cf610a801f066e10d420f861f0b52163487a4337866e145c00f8ba1003e085419e84132bf2187c26b971d0b52163488c85ff19ee0fbc61e4413866e145c19b801f0a3e0cf428787f909ae2964b23841302f24d8452185a10c390cf619b833d0a2e331a19ec5e5003d0cde21484c7066e085400f861f067a17fc2d4858d22310cf667685f90679131e21496eb08520cdc10a801f1f8e131c30f85a9085e16347a590f4898f17fc2d18eed0e62461219bc01f289a10a4b7583368853007c2748ba088331c14213880887df1ea432a437f8bca331a135c5e119b908561bf8517042a09ac00f85cf19d90cf6266833d2e3a176c67c433d987a30342ed8cf92bf2155c636421587de007c263826b06fe143c38184cd042a27742158808842b08542e78d02842b0cf490e895911fa222c38187990bc22f7c20c8c0b17be10a410a8a8f2bce3382287c5e70b9e341a1f7c01f098e0dfc1f784cd2e3a17fc3d895f90a8d0cf62e78c3e84d70dfc26685b904d630f45f08cdb0832047433b84351ff63fdc0bc9329289255242e2426b8b720dfc26684c704d65c24a1b850f2e3a27ec2058179067a31b4606888111e109ae1bf85b90ff2131c67c8cf5187a09ac3718fc718da10bc4c98ec9278630322dcc37f0b72194c33bd709286e064c21546538b72007c26385ff083e10d487b45b9803e131c2ff87b106fe13341f7850f2e3a151a2d1ce9f0f6217842f38c57178a32721f7c9e1003d0dfe1f7868f003e131c1f7837f0b45105e7628c33082e312a2d1c01f0c3e276a1bfc7230ff2135c20985a30ca61e6437b899d187a369c36e837f19e61ebc2dc84d70ff2143c3ab865598da2f1460646538b46135c20987f92c8e05e40c98a430c3b33e461e8cb718da3d2c3c886ef06b6208c35f8c0d056a1d5c5f045a38d1e168a2dcc42b0326291a2d1c4d70826147cb2381790326290c9b085a18bfe10bc2d084151e7e16e45ed8c37198a319c378835b0b4516e620a9093013e2fbc5eb86ef0f220d6c35c89888b4317fc3d884d70ff21d5c2d08c3718ce3f4c60345a18b4230cc6258c01082e36ba2d0c5ff0f6217bc63d8fd318350fbe00f83ef1741155e20791b887df131c00f84e907de230c35d842b0c3e17fc2ab977f2ae212c45599553025e32b2274c4d7098e007c274971d0a1e155c2f28cb68aaf1ec42ff85478bc2033c635450f857a064ca0684270efe101a274c4c707df591c0c9801f085e0fbc6198c3d189617fc20b90f687df10bc30f8ec507de13565598b48898f007c2f08cea89231b84481446b80e2379c0d081451589104e024804f0b410fbe87b90850c4a43d49948e9500e50ec626085aa867b1c1c3fc8f2723150cde769801e84ff09fc69842d38a7e35a2160c23b00c6263c19682c105a6148c20942d38a460b4a160c23b003e018c19695f9021a4a0c19682c108d60cf41d883ef0e3217546728c3b19ce338430e833688d750844a444138bb2235a169c2d319710fbe5eb8bed17d62f7cbc68be68763334c61c8cd519925e34667433d987e340c6828cdd2f1a33fa19bcd9b10190b4e2f58cdc821b043468442c58672302a160c2c10c1e182c66542c1ae62333200fc23b00c6007c2229540803f263c031801f047503161e483c328ee286a00fc51b003e0fbc1608515240602d416980c48583109c15e942f2d264c9c70d916f06de07f428e86a31ed64d846aa401f8a360ec41f7801f0a2a55c416280c58826213c1a882c108d60cdc19e8339018a32da209c3511a062f8c65c91cf2d91007e39486350ff6109c15e870526024c9c70d916f0dba1d8c0c5818f1d1a007c1cf84d508250b063f88c4d198e2fc46958edf08320b02235c5d91981104e01694c90cee094cadb43ef8326591a1d8c7290f6e595c222836714021d3c6d0433d866e0ce4b6443378bb22f6a196c19324c90b4e8e583510dea09dcaec42c1813e384404f84c713650ab632992a515410a067a181c71fed09fe20e8c4c84f31f14b3694c909220ec2135c41d1879099e0dd900a8477018c7e59792830356ac13e82e722ba0caa062c60b21b1018e03180c1018a06040a38c6b0bd6319a0c0cd4104d607dc63740c5818255ec062410d8baa33aa062c10d131e018c06085d5018904364c78063021a03020a3d69d08564762086c0c50a2a203a067cc0b1fa630ea062c51b019e031468140cf819e) (ReplayFast.packedGroup 6 0xb242a680ad870a396430e406d859203c4ade808d26c2378c036802912e5016602c823f003e002402c8341018e1674a3c814b015a562438b810d00120f2c02c8583003e0d04063859d059251e40a580ad0a2a49643c1851f23b2508c27687f5028e0bdc38481750b36286c3b591fd086e21dca2487510412113c0c78c491832339c08e897a831f1ea49fa87d0818f5a1400b87db100d02b6a73843280b3007c3e3814b0af61874164873b00b20e14759406dab1201b40d04059803e0164046814b0f8e0b24ac880c680b302b400f814b0f8e147c4e4820d0af215ec02c8049296e539c3bb87070641031e9d2848e815b007c8b5873b26c502761478e448137090c1424009818e007c1648009013607f48e3876b08d5026e0048e59003e031c0df87c7029613a400480ad031e2724164857f0c3a14cc2bd804f0912026c1018a810856027431f85a0831f39642d187050296187440140ad8012396400f87c7029606fc00485790af61dfc2a18d3b091a35ea04dd2f904d5002600f87c7037e13a42fc80090a2a143a004c01f0f8e13a424981bf003e0f3416485f9274a01c40bc87c7029613a4004861f0e2e031c3fa8559039a0234af1962f091e275c08a854526f2166c2cf8d3b0b021e7cab28499073e19b413d94db01b603cc056829101360bdc18581bb1f26063c2a3886f04460dd20dfc01f02960dfc16480c7037e5a3c30e846b870a201a1bfc01f02961f1c2fc86610926007c06381bf0bf2023400f814b0f8e198416480c70cd611ac1bf85848cd75bacac894d326c10dfe06385f9011a007c0a587c70cc20b249d2962f08d6123c08a8545089e4b2469d8581050a19b440b94d326c2275c3fa837e8cc31ceca1c857a8bf3007c3e385c789d2388a135c33d04d5168e28a93248b0b031c00f82070a6a3accadd85a30c3a491229ac3f708550f36063801f2dd60f34932850f9d2a124a224c7b90b3a4ba2202c7b90f32266c00b87e2879b45aca319329025e01f42e34201a1ca40341bc90ac837f1ee43cc87e3002e36a20d4c1a92e4e412a0d4c1a9037e3c7a0c7c8a510ae0f3409c878c818f161400f85350d7619840638201003e19ac287939128661124202943f24de063c2fc466b8d76198400f82810a9a540404681fd2b120684038801d0b8b1f1c56240c78b8a031a287c50f0501031e0638661044e080407b801f0cd6166c748868d03fa0efa346c6bb0a9919ae100866101ee031c113801f0e8e14a428d8e912c221a32063c2010cc250cc00f86bf018d1986330801f0a6a205a330c7af003d080600f8535003e052c1a082010cc2143c335972d05030a040e581c91e2119aea37854c8a1f007c1148e590a1d153633581b703923f32287c579009e28bc34c854d03fa32ac2874699857a4aaa330c341082e1a64140972d0cc11a661a0801f0d3207f4a8095891e3658ba34cc34128de105c335d05903623fda2fcc773091d15362bc804f0d310d0600f85350f4506ee83e81bb1fdd0c2e84290c9205a27ac7fd4201803e0d043dc85f90616005c21786f50fc607e4100854c861717e4067830b145e016a185c417061617e600f83410d2e17e42178e230326016a2fcc01f06821a5c40b454d8ed6100a1a0c5c5003e17e4335830b803e15640e690dd21920a5c06381f903fa5cb40fd902d21d23fdc7d1891f0a9a03847a3830b10b6227c85d889b288a0b341a0466b803e1c5c00f8535003e0b243c8866b02f2073420b90dd2192421414b815f01ce20946868d1318e234446878c411f721b8c76e82b510e12096842862321ed19ae00f8535003e17e400f866b1a951ebe39d932926c51e4600f8535003e15640e687a3018e07e40fe972d03f61ebc20f95310f2243a23d7c7a3018e07f400f87af271e14ca3d7c01f180a233a063c0c7003d1e8e00f97932342518c40b4791a1ba3e8c8168f431fee0374042891f10b62164454884506065304852944521751e367df837920491d960aa88248ea33fb40de907884474014111474f9df63ac239dc7690eee1dc43bd810a8e732e9c86790b5061a3e7237ac0171b591bc625284a922151bbe3e3861d2b2215ec3bb877b0ced1afe0fe85328d33248c34c46bb803e19ae3e384e8852b19aca034035852a00d235cc12f025a01d4a8446a9838206f477a408f81ea023a34cc57b0c3a1dfc51d46978f7213a22e3c5410af215ec3e185c68d1b1f1cb52468b8ff65a5a33bc7c70592243232ac6d31ef10bde17282f70db9194e7a0977c8b4300b45199796891f15e40278a368643123c066832105761682287c1fd03f2143c2bd461d8ec61da42bd45f98592105a246c04f091a09ec54045c58a6a007a2dcc883116d143e3bf85450a1d133607784cc8b470234a6991768b4328cc51e8f87005914ce3e38532899b142c26645858296007a2abc033006e3ffa2a3cc39189a183c61f4535859210ba28fc14b0a3e083a299c14b2672471a28fc14b089e5a8a28bcebb1cfd090e11e82428853275c214450f811a10040d044e9825e04b499493ca899b12c429a444d99fa488a214c2bd0e0a3adc76086dc87e31d8cbc5437f89da2502135d059035e3fda067c0652c7103063d9868c803f007c067826b018108562269386819f033c10a42c1835a4192067c0cf28b20b02067c0cf05820dfc00f861f2dd61f0490c852c819f)) (q (ReplayFast.packedGroup 6 0x44536410b8022042a3eac011241d1ef60088d7c8f5f0044aaa47a380224f0a3cac0112b451d5e00887568f230044acf478d802226f2283c0110a0d0c5e00883168f0300449bc43a980220ea23bec011232d1cfe008873e8ef700449e347798022450a3bac01127891dbe00893c88ecf004498d475980224ed23a4c01127310cee008833a8e8f00443ea473b80224e0237ac01114e91b7600891a88dab00448c646d380221b72365c0110f011b0e371965c8d2b1a5452646bf812626520a4c149091d1aee40692330f622cda319c6350c662b3a34bc61919d917e62fc869682f705ec0dfc1bf16d918ce3198ac10c162b0a354d6812365168e2d18b788d2f37843068df28d1b35c430c8b968cd719fc330c7c717a119669c981a11c5d190e0be8b728c7f187c11d46379b12583231ac633167a18345a546338c26186459a45f98c265ce2069d393025e04b4a318075004215249a880d31c5d16862d08aec84eb09d45f045c58f5247120e9c1d30b8a17e45dc90428bf307540ef8f768b8b24e484445a3970e161c5bd45a18c2a2ba22c2cabb087a2b7a2bfc01129d515a600896de8aa70044a0945478c361864589441d971210745b4454388762b7a28bc6190c36332a272cde70b890b4e30582d289b317fc91c41778e3605da224c79517e90a460a9829080a31dc40284405889210121efc62b27c10f4e27588988793370c70a43a186c229da1c0c7c11ae50a460ec887484e312945044185897a274a028c5490f79004e21e88b28023061402880110c56148c00940518d861d9c401827080230614a11862d074218d431b80510a2a35ec3b780111daa1dec14885551c8e05bc1c0956e80a31b4c3bd85bf00220144b1943a18a4609c2028c0110c6618d41d08051133e17a42e98d4c80273b54009829180220a421c0d3930b010deeb3a83c8833f03ec25e819e852358cc028c0110c6618d46d9805083673c0c55d4051802218cc31a8db480230a4472c80108027153c773401180221dbc3b38013138a1f82009c29100263ad43ee81b31daa11a4319950715e5004e1ec8011290e0f4c0d98ad91d92391c1bd8e9880230f4c1488ed508d21df426c8051097a03d4008801307320e5c0b7956080270f4c00884d91daa11a402880f505221b0c0d9876f0daa1dd43b387e1289e0bec71e816f1ecd004626c8ed508d2014407a8291097a1b2c36a86330d8618d40ba87dd00261d2400883df07c2283c5038a0b14fa407433d8e2d137d0046148817509b23b54234805101ea0f4c361876f0daa1dd44e882fb1ece0f4c14887dd13a21b5436182fb0d961d2426c8ed508d2014425e899b00224e9c7ee91410cb21392008c2910fba05d425e80131d3a06cc31a86370c3e1674bc48dd107023a1c0088e4689cb18cc6208d111a163e345f243d387a60a4400b8ed508d21dbc3b3851700a227143f084bd1fba148c48342718da61dec13843d3852212f427280170ede1d9c1e98fdd0fc10f4e14884bd09ca005c9e982910fba1b0cbb984e5002e3b5423491670a2e014402d922d22fa3b54723855507a5145e27286c316b9004676a80370022117a272c2910c6a18dc00b978903661b2c369877b0d865dcc2df92610c6a14445a18fd10a2a286427284b8802f167400b43d383661f243b7877b0efa1d9c73d8e471d7a4d1c1e944d983663b543199460889b10fc55d4291a5ce1dbc3b387e3289206cc76a846928322baa0d9c2911cb206ca148c44d052206cca518e6d1d8d11360d9829102de12f426c80170b5506ce26c844d2c0e06ca287c2a9072d06ce22681b30a1e1f94b0286428a1f11342a381b38a1e1dbc3bd877d0ece20ac28b81b3089a13643b786cb0ece49843f1838900121a5c5d7450f889a143c3b787670a861f8a2a3c3d9230d150e22684d90d8648b4a8d899b00b51136148877d0a861f942268009155e190a2a1c29101f213649cf444d89b208ba148c4d90da61dec22685bf0522578c4eb805a8a6f154c091444d89b248b422645339c321f8a28bce831cee069c70e44d989b23b5423486d30d8613e43bd85bf0ece200c28844d989b218ac26c85332946145c4d1453389b214dc29986d30ef616fcaf189d72f2514de31584d88a672b2c28bc6d30ef616fc2ce861f0d961b0c9309773253a08ec28884850a2a12e2287c46b12c1136626c876f0ece18b4a8089d90fbd13663619773245a1dbc31986350ece1f7c3f184bf24ea148c28841b39d76145c70581b31cc5122603580650a6d11ae00e8067025106de26c8e65036e3a02219d199000e0efc3e28ab085833d4c160900886ff0d7c8cc837f077d05ee0be817b18dd0f3698e8abe86ff1f14b27839a86eb11541dc972a86831de408a96fe86433db445141d39df207740e98f7c861729241e142f79c4e3ba2148d12d1c6909ae1df94410509090ea3184928447080c8e681dd03de3bda101c6a91dc106fe0bf8b7c83772e845bf41adacc6200a0d4c7630ee25c4c40141a181b25be406b418fa0d606b4806414780ee01eca2940ad805e0152036c1a90ad101663e383c4803f1dfca9b4009803e01b402c80090b3a08a4056400980120164063c0f9273d02b60a587b90af218742bd804f18aa1d62036c059003e052c16480ad00125124140801f00b200240b891ed02960f8c153944901e251dc50d806900da) (q (ReplayFast.packedGroup 6 0x436c79c86470cce071c3d78939039a07c44448f9c86670c8c22d862b21ae436407c861f02d612bc199957d234e546482a83a31cbe12b42ba869121b50cce86c832308b618ac86b855d02ae3e74abe90550b6e5d0c0da89ed1e710ca627995008647436431590d70c3e435425281c11fda55f407c90d90c3e18ac86b90d5094a07047f68225026215e42ae90550b6e512c1e985c3175a2cd44a08896844b073419941c18aba3ae42a880ff2952089469c905503e2071c7ce88711e71000e83c80f50c5a070482a810320f206e486c85b706463ce400180871ee50c8e82a90d90b6e41e40dc81311d7213bc27f94370a4614541918bbd00aa1212191c20f041a3aac19183290e7513fe30f907903724154a55907901be539c7ce44ef8c3e1564493885310d6087a1d1c55921ae153c86983a3272640a486c862d0af255f4a7e90551e720f862db81b5010e218a1d1c6d701ea41e4abe905503ce4362112c5511791086e82a81c18382082631190d8838306e411281c109fe06e40e084ef21b2082410d902902960e8a104c15909de12f40e08175041206e407a8571074640a4b3289970ac2212c86a886d009e087406d841107c23c1a2b8c00f1d721564b3290290ada15c41af86ca89ff520c7f644efa1ae189c10b82908823037c53e8f9c87470e9c1d594e509de433a104c371038206e407a8209219e086c814841107460eaca7284efa16a3e74195830d15a90e8e528856f07563edcab583a323fa2b22208c1c1230e3fb410b90d70c4e15443168cde852318b44c7421b8382461c7f680f529263fb40ac81b910aa214c425886b26ee3e0486c868d00063e7479c80932a2d08261b890d90382461c31181c1074e40a47f68159037203d475c949328da214c7c0886b043a1a3400180db1f3a3ce4a7384ef297907060dc80f5218a057c0e0821b06e20a4410482071f3a40a486c868d10d6214ca4989f11fda03f409642918372089607a8aba84370704862815f037203d410b8abb0412081c7ce902921b21a34311886d15e2212c316899729463fb20e0d0c5037203d410b8abb0382086c10290d91f3a188c06f8af10c5a05a4578897102964eac11285a1050e368210dc1b903822b6486790c502be03d4814931f1fda46641df93db0f8a10441c890a1294a0a4445282cd10de086c8cf80db1bc63ce2208d0c9000e5b9c14e87412d96105412f88210d463dac86d41c1a18a0dc40e090c906ee5a7a0e1c41115bd07061b881b901ea085c55d90c528c63fb41bc90a1038243643118af10c5a05a44b8814b275638cc2d095d714e23684129842a838306e407a90292926214c1df886b073e087c94189e08373085c3a881c30356070486490551e7213fc0dc837128c506e6a628109121e4e4c81480f516d20e440dc90a089ff085c3a884ff0daf4e4c81444ff842e1d440d5905503864324a628009072242841b881c11e7206e41fb84ff21b2188c4158062837343148678291059a578a07ac0f52052076c86c40f5839a43640ef81d503c23e7482a90cf272603d408783a701263fb4862819907ee271c864837715b103d675c93930eea06e205bceb901ea13cc05b46a1a1b2188466f43c781fe0f1c1bc97048d3f0abc509468d8c4624422fbc6d70bed15f60048ad88a6716743dc853314c21da42be868c8a671a7c350859d0a661874525862c8a67266c3dc859d0a65267e2ce862c933716744bd48ef88762bf2447c5510b250c4618884c911de223a4c9c59d00a926267f1889c91ff109c8ec88fe879b0f3448f497b80963f624bbc3eb073125d65b5926925ce1a7c9e94973928208ea13cd66d009e09e24b4d3072e22255a3c2c7850f525ac24b1c9b70fb125860fe960887630d7c9738b6b14020ec24add3352361254e004806306be59e2169c4c905a517162e28b3d0f5a2d8a4a0c0092626018a472c1cd11ca2b2a0e5c1cb0386582a3d5c7ab1f7513c615f8a0289d713c427586d29273055c07f891f0aa2527249ac6110c26364a491cbcd2235190ea948ae50c8632a2490c60d1c1923cea7490f291ab23cc44948cf95de1a5e2e98aea8b43168457e460d8c1a1a5c6844381a5460e023a9d103211a076c817468d8a5614a446a460d8c26183467d45178a2e233a242c7530d1a1d4c242860b0c262e5236ac6fb0da9241e4838b930c122e8a48ec757210e4922156c7bb055a570a486c1592a25241e30686111acd24168f495852bd9240e9c98e2e91ff109c47bd3b90e0a0af49938e8d13fa01dc1528d3e82ff05f40bf8b6e91e749e427b46958a82146c29487c7283615ec24c81430d291a36242868c91cb56b471748dda4a60ca444148d587ba1f9a469c8cd09ed233e67d861719b1231e07792669187184c047c60f173d0046008808e868300441a04677802219da345c0110d15196e008865a9183004479148b78022272a459c011138522c60088e7c915700446e248a380225b7244ec01129dd226e00895fc9133004479842df80220b7a17ac01105e9011e0088046911b00444bb488b8022387a441c011184122060088db88977004425d487780225bfa43ac01116612076008881c90e30044a8542dd80220b72297c0110a5d215e0089368909f00444ef4847802225d2415c01112d10fae00883ea816f004405b43e780220f9a125c011049520a6008954a8fcb) (ReplayFast.packedGroup 6 0x25c42f385ed0bde337c2918a2c8093012402584f682570124025820d0445013650f801d009a006c095819900ca019c11582238092012c7178982825725c416c8008809b25c4026892900110136494806700ca01a4035804d02565a4ca28412b92e20134033801d0256019411580490096088c4c1404d80ce00744b8812b00ca08ac00d804d133a50bc1fb917706f90136033801d02561bdc026804b00d20f8c1b383c50ec613341fb8804899b01944b8806704560df4033806500d201aca288699084e101a257ca550b7d120e38688de88cf26a42ef898c883744646af9116882f18b4032841b082e200c6c68184882f019c035841688370194035868f2ee650846c68530882f3ebc2d74411ae061ea44ad43ff8c3618446f943d1977a2efc3418bba85474bd48fb82a30f861ca4b2b81390b3e36821e6d2f523ee0a8c4bd81431b410e3e1a88edf0005083e1c7820e86cb003c1b286ca85771c1c15d86d286531c1c3b34303940a2b9a16ac797117509be2e185c10d9e5c7a10fc41703872bec20b81c3082e2b6210dd07d20ae0754871420996fe173c5be41b995fa2bbc35b8ade834f0d4400141a595e22dfc0e98dcf08ce3e420b3c97d11c904e690486fe823706ac75040b9a26a000a05bccaf29722d2c3088b20810b534c00b9166801b01149384003841241e4001800c807f05bca5d919b1119000e0429079043602e47ce808520f202dc79c80e302ce20e401f90d7023640a40a981cd0006040c0d3841b09c21d2c86a83ff296102de05b803f21ae046c1379028816f04e442e88d1007e435c0429079023640a40a98003016e434c25486270b2d059e42a8139807e435c0429079023640a40a981cd027100fe0429079023640a405c8f9d043e073453e816f02ea3fb486280ff2926216c42a88531152212c4358303007e24ac85090c92b163ce204bc0ef0e96133428586f9012d046e16a90d9010a41e4001811b02ce038c79c80b7034a435cbb7862519bd06960429079043e05a42084167837202e47ce820520aa021483c81a502cd06e605c8f9d040a4154436884b03724d0486b41b981723e7410f816914f902e60429079043602e40428179041a4e4c04290791fda05e47e180df039a396c04281791f8607340448fed020221ac42f81870b6e43620b3c1cd1cb5021604290d88147002456a4085810a396486b408582ce40a40e680030aba0f3482a81fb03fa3e740dc816b02e23fb448f885510b220e442280851e721a841948f80810b087c0e68003010a0374a7989cd09f60c1454884e101460dfc00441b9879a4154abe81b8879b059c814855d039a059c81481030076215442580032c0e4d047f641b983fa433c0fd8f9d02ce40a42ae8583043e3fb407f80f90372020473a897b216a0cac18689c0875f0dc41e6421f843e08261048003131d01be04584ed099a1d5c037421f843e41e21d1c7b90fc102de0018e07259e1c8c05b4139827209be2ae90d8843f000c47541b99fda128425e84b70962435c869976f21aa057422b84fd0ab6120c464884b024214dc1b8800882cf000c07ac16516910036001822e8017041c9db40038016000c86b815d001a3fb2001c00b0c5641e40af90c5000640a40ac8fed1d720ebc1f5400b874641e410d826f0c3e0e8c83c80f50372436400581671f3a000c10f902884df187c1d1907901ea06e486c800b02ce3e742db817904dd059e06f8eeb1221002e0b390d721b216dc0bc83a320f206e407a80032052187c005826f1f3a022448884fd10d6435442f93bd01fa061a137c0ef171a2b0a005c0032052002c10fc14b000640a40b390d7074605a453e828701de12f4025821f07ba0baa10fc16721ae0e8c83c81b901ea000c81481690c3e431410f886f114a0f443e482ea801713ec0b390d721b216dc0bc83a320f206e407a80032052187c7ce82110112244427e886b21aa217c43e856f1d52061c32e83b7074e002c85a832104dd0e8e0b3862b21ad0d5ea1680c282cf000c814816705ab4e4c7f6424f897e37620b3c5830c5a093c2c180032052012c30f90d91c3203e486d84ad02ce1564a54907120a9059e86d84ad01f2000c814861f25fa41540d89341020216dca5488490ab6217c86a84b102ce07340ff818701123e720b3c167284a00a41d78f3a849f093c9a0905505aa03e40019029066707e49a942d58b0618b2127c5830c5a431416a8f390aa2187c42888d10b32436c4268879000640a40b280f1066612fc5258dd9050e0aa485a90a1008a0de41279499266618ec86982cd09e655d2199d0c505aa3ce400190290aa2187c42888d111da212442f805d111e156497e90550362040430f90d90b6e17c427094e71c863e7216ac5510c3e21444688599109621b4476884d10f220f4001902905aa017407180dd111e41e47ce855903fe3c3c86c855b21a90b5686d84bf038e000c814861f074641e40b280f914960ccc6ec90d90552415485a85b7214217c4a4485f306f2093c27382d506ad0e8e07a821c8667059407c94048647018c11d95410011003636b8003801a000a112ce39043907064b9822a801b187c07c862b21b2435c0ab855d0646434c2a784a90382397c7f69055044a26c4006857309c2139ca808f388647436431590d70aba187c75c832308b60ccc7f6855126ea070482a84ad0652)))) (q (q (ReplayFast.packedGroup 6 0x3ee457c4005add6109c06280851a82508427080130e6a148403880a7090a084c5658e5112fa059c8b580ab05e602bc27989bb2d1206fc823905f1ef6405c82690531aba054c00290512522419c1e885d50069084eb7580a7084e102c06440a780e2021429086d12dd6109c20580c51a825084270810d0e1a004c0048a190b8a20344ac88fd014e06e656a85430371032e2a8946c814f1cd4382844f08ce1184108834503ee032c3cf8edb04ba545c17e4071810a148436896eb084e102c0628d4128421384086870d00261cd43fa817900e20674194800914321714406895911fa064456a846103ee1e7c76d84f3014d07de5a9965d0dc22bca053c7050d9e13e4213819d089e1cd4a108009039a01c4368861f09c20b343fa961b0f3e572425582fd2a1a097420b814f027e084c107875901fa2bd4747813310aa214c41c886b014e0874794418d84ae21a46178273225d0316b7580c523b106060c0850515b903162138d41018a102ca1084e1021a004c0c682bb081600240fb85d50d6e2de215dc009187e1ea43868c6f16fa0d6cb6d418d801231246828405031a0aea202cb87087a31e215dd7a312aa44e43228c78831b24d45ce40c5884e102c6a0942109c2043400980c5086e0634bd187d9168e183c58e418d886e06e456a844f0191031604284e1021a50842138d410026496494180c5220616142be8af915d60606bc68af2818b1dac3b18a19016e052c5da822901890216270810d00261cd415d842d179e2bc4b498d410e0a1fd42688405286e16fcad084cd0a9213c44d28181045e161454389e3010a26ba0c0d5a103020632266c76324b106468ab8ade8303064426684ef030110b66a0800905765a4c21696eb033910b627080131a82002411794370bee2b2c27080131a820024a1b85f7045e0aecb49916b1f2206fc83442bb8e6a1384009870f085a5bac6a08009045e00242fb819d15963d7c097418d89a250dcad0850b031a13c415d8733185e0bcc12b84f9295a26ba387c4e10026043421382bd06ce101c899920b1cd608bc4c7970910161c3c2078fb315aa1d2e05f8ae8821b5bac086472992fa240c56541c983923da2086c10d15f9082629d86310f662382009c0130a2a1fd41048427057a0d9c8dd8407045e263c6a0970922de4ee49a780ab0eea066c08784f70e1d082600994210a2a35041048009085b2bc4b7594548767172457542098fea1e8c11784550766263c10491410b52278a104c22f211a067482e820904323542104c209157506e64aa913915be10b456c40c983722aea009cd410026109c15e91bb11ee1c14009842714f5004e57380130e6a1c143fa800928921ca43cc879f28ee51e4acb918301921d2c15c95b90f2a1ed40ce874e8e9711541d991cc81930024a3c91830eea4d84064845503a62dd2394c00900261c143fa87290eea032422a8b750e964d848c181d28e971dd407894790f76074c1a3c781150d0326398889b068e51fc064472980260024a2487050e520ae43988795033a1d2c1be40c98e6203223a5c17123065774075947f2e551ca6004870508aa0ecc8e691832ee651e2207c60725111016b7492f88027004c6a08c3680271c14009842714f632d457385d51971004e0098ae7081e319a009ccc70e1a1ca41b8870515ce319c6618009080a2dd40098cb68e530dc438687a915ce319c004835b2db62dd238ac3a5000d1c3e5be85c916f11bfe681861317090ece1d98dd5171509de13b972a8df30a747b046d78ec61dac06246c986ce1de41e2823d00d11aae1af800f2b5a53fc44e46a187aa096c00346998f8e22c234ac16524551a3666e819d02fe415a24ac0ef11310f36810806a866f17c47fc41a7866e069a151c49505460f342bc44ab895641dc0728f288ccf1b4436480ef0de9191eaf094bb0a924d42313c42522dd0d9638188a3286d006e00d836489e3006c27845f380361a520cfc01b033d17c600d894e8bbf006c54045a180362aaa2ccc01b10650d2e00d834a8b2f006c79245738036222a2b8c01b1b41158600d89f88ab7006c4cc4039803600e229bc01b14f10e8600d83a08a17006c53840998036026227fc01b0fc913be00d8a6a899b006c53444898036299a235c01b14c9014600d805088cf006c38a4417803622b21eec01b14990b6600d8942846b006ca5a41c1803624b2095c01b1489033e00d8a408103006c51a406b803628ca034c01b1461019e00d83dc80cb006c3f5404f803628a2026c01b144d012e00d8a22805b006c01640498036020200ec8eb273a1aaa00dc06700ca013c11a801d009a013c24487030096006c4c080492bb625ec4d0802f1009013e00e8417009618ac4bd404b8092260c00e801b12e2019c03280690012187caa08062803b0b6400e861f003625c4027804b2bb618ac2bc823a80d308d4aed401b809a01a4244801b12e200240079259003b263c4b8801d0bce298a00ec5e112e1006e02680690912033c024801d003606647908b7f07ee5c24233406985b204ac067897100ce0194034806b0382309c1fb846b102d070630f804d12e20194035819300c656242a0913f0a6104ae067806700ca58a2067c97100ce0194027804b0256033c30f862b0af20702067c0cf02550f8e38782d685b301244c1422386ce0f12024c04900ce0194a8a404d809a) (ReplayFast.packedGroup 6 0x2ca1295ad02263fdc2e0814d8aa20c42005d2fd20b2029487a90f7039a07fc7d18089001641647fb81010a9a4d042db9526814b18ac05241078fb6215a052cb99014a4bf40b2814d03fe041c9db8ff6820f4e3c82c81011f4602240e690f71e8606bc14640a5a5fa41640b290f71d96041c7fb823305c21aaca7a8f4300523e8c0f580a529e613ec27e88f2814b3d0c7d180dd00a606bc01388431082029441c90dd291245cc166826105a10b8697e905904663d0c04381071fee06bc07e90f7039a07fc7d1828d81ba2bc457685fd0bea0d5a119c1450465029601983cb02b6029441784a10b55029686e828d052e0a6c149824d2176432487c90a5014a43b2136d3931fed00f6078803c84cb12cc3ee87d70756215c2319524849b43741498265214908e69c98d5681d33fdc30f8281294d02ce0a788eb0091022e98b82cd011603a476580b305c20bc485285071d5619341828349063643e4542887f217643b48798239049a21cc13642dd9d96039c06f90c91f46539ca5b870709da0b8428383171d55099686e8ecb051a0a5c14d90bb219243e4a8784ba835706ac9b5905882c30eac85d4121894a12a4879845b21d9029607e864b08d20a9476580f70ab643d425481211fee5aa405290dd02e20e9434f90e921e60eb43c0877b20b240b42af81e5075e1652090c16b025502962ad90f502c20f2c25480fd004200a411e91a508d20a947658ff70b2e5aa4a228265059a0ba416e863b1e86139c23888bd118a20ec42880a502423e8c00490868707115c251846e86a713cca734341897a18ac702433f8f6e1f0c2d74329a9624ebc2af84868633075455d43118b6e3372162ccef0c32344a15fd39307d615ea15dc9151a210ace7978af6855b002461d8c2d16f109ee30d8617167909ceba7965a84bb2bac0fb85e915f5095eb438af483ef095c57c81f715d245bc12e41f782ee2ba40fb879f04bb2bccb128aea83ef095c57c41778816095c57484c515f205dc0fb92a310622bd440c8aec83ef2ba412b840b02ee07dcbb68aee83ef18244188aec82ef1fd457e81770c1e185430d8aef15da2aec285854113a905de57c8afd0f5213143728db1090625640bb88fd2cba19e433f81f684af1e6412b880282ef3cbc56a930102ee2b7a12bc25715e2177457542578dfa2bcc39a8ae90e0a2b4412b8aeb08da1384b4a8799100e187c57e896f12d60974bd2853101b603e431685d1002e2bbc57692652b421854a518497220e43448478fff08fe0cfc22f425d897e4a3c5308af515da19ec30a911084af1c1439a93a30e5e084e797800284072c7c2288b5a83ef4e1457a41bf821a2d2a0dcc549005902be34180ae83234c041f888fe831b10e4264861103061d7c3ad874d0eaa1d741f9418195d2120457a417d86920ae422796d3073e5cda0b3c835126e2ae2086cceb0baa2bf200cc01919ca2bac66e810d0b9e337a086ccdd0a46203a053c5231f0a3a54565407ba056577200cc4190032564c57580a719c21e7c92c86fd0f3e002400c8735120a112c086401999d6059c66e8019014e338439a8aeb00121bf43cf87f506ce01ec067818119ce2f7c5bc8c0b0f8a1ea4373861302fa0acc21f86cb1d5e39a429c82690cf20c44a648cc88303033c6738bdf16f2302c67187a90dce10fc34d407b86ce4c2422183352b0a572c03d91f3293e0efc8cd83c08033029c67080190e6a4c2408640198dfa1e640b387f5284245bc48283fb07f2062c45582ad005600620b3c62719c2029e0538ceb0e5e054e39a810d86a2000c067c2c517bd03260048aea814f1b840538ce70f521e1c34180c91172249447c8641019e30ec1248bde819f10941b08ab68193339c3d486e117be0ce418c80c5187610941b095af136e5bf2062c6830f0e1c34057c2490921029e66e9421196a17645754085a01607147aa4071adda10f4433404b8dee125201ac19705b1004e10181f51f0900168ec80050e0a1fd403886d30096109cb758877022e06740a283410f5e4e9404284e1002614942908035014e1f1c33b86ef07922ed4067841704f659e2053c0850a4201c4270810d2842004c06296eb000a029c0258705084e1fd45758179081635043868a190b8a20344ac88fd03222b5423080af0f3e07da038c4e1021a004c06296eb000a029c025842702f2102c15c80708097138400980c52dd6001405384270816054c02582b9057e555cb1e80c88097054c0428d410f8e13a44e48005018a508427080130e6a1c143fa86d3099e134c02584ef0a42059c20b859f028618742bc96352d4a06348e095970ce5059e1398ef082a713840098085018a04346a080052dd6029c50c870d284217144068153084e102c3fa803502ce0ae40dc41678a42138438287f50da613ac8c790992016059c82f855515d5059e889810102b21554a59930d1ea1054e994862c815f1cd436984eb098650f40c08b53163a2ce42e68b58814f109c6a087f5001206740538485006a3942053c7c709d2124c01ac2e50e750016b758427018a350400287c7006a00240ce85c6806b0014b758427081603140428d4109c2043400980c92842109c205803506a6113c56a857d15be5b9457c4035884e102c0bc80350a420e0c038cad515d22b7c7428aee806b14940bc814b2842109c205859f030a1b5c56f844f15aa)) (q (ReplayFast.packedGroup 6 0xce012800b1f9200dc01290f5001640b40068ff701fe0544029805700660a1c02f8593136223a4425812306e200e47b481710b2900e60e680430071017e01290f5001a037a021c00b00be40b2019c03700a6009487a800b205a00347fb81510066010c2a8864880bf43dcb4c81e703e603ac82c95bd21d1015e01b8053001640b40068ff701fe00cc86e8765004a43d4005902d001a3fdc0a8824d2d52164c10588e680a7009487a800b205a00347fb80ff02a2017c25484ad024243b487c88170be2437409b885b10aa22a44258053113e2afc2c783ce80a7399c1404037804a43d40068ff7006e1544005902d001a1cf47fb4037804a002c7e44025806e009402990850116187c005902d001a3fdc0a8822500a6003440b4037806e014e315802480730034765877500e5009600680251cb2205a012d559004a15640068ff7001640b484280371c7600e40298f4309e60332029c00b205a00347fb80ff02a22b5c09a4039804a1564005902d001a3fdc07f8151006e04d4429886b210a00e425e805312563d0a029c1d71c6100e66d480250ab245bc25e800d1fee002c81685b3259205cc0ba80372cca227c1b8839f26e2016201bd085001640b40ed90f6804b00340129559102d009687b8341210a188c578400d801a00e4005902d004a079c87b4025801640b4081800d01f2009401b862b097a02cc0994037801640b487a8fc90075009601290f51cb20032012c85510c200947d1805321da12a42a78037001640b430f8e5f21ed00de45f88611d9600dc7a194b729ce01bc270838321e500de005902d020600da029c00b205a040c1a98f43006f021c0da81870b6e43da012c00b205a040c00680f902d6022401b805701ba03847a190c90256014c87684b709e6545c0249325028e0094337847480a700340b5812b21f2216c4548855001640b402990bb013a43cc25880652a56437204ec65f0651014e00680f902d6002c81680431d963a4414f84b121e6115c194881f0cba08dc142831d062a1cec40e40378112002c816815710b2211442a8103001a03e40b58043292e0c1402990c9025643e498790a5054a012425b84b121da43cc01b84570652027440f865d217608dc1424053801640b40ab8845001a03e40b5804327e242ec12790f9095a0a64987949910ca42948768e091e8501160f383e0807355f482c400da10a3b2c87b800d0c3e189487a84bd108d00364c78291001640b4842808b001a1564a51811b20b10036842808b052243dc0b7800b205a4214765812929460fac0149059001a43cc0d58932801b12cc19f97888017002c029829102d20294ab78053001a00e42d28cde8073068c0298161014a002c8428ecb00720eac3ee80670fb60f6485d90f901b609948b58045051e43cc7fb84a70066243201cc7bb0f92068c0298161001a0294005908521ba18e48648039001e1e6c8b58cdf1fee022c092949b113e04045638f1d20b100e60b4803880a7002c412400d8016421487b8623131e057487a816100a6057487a800b210a022c00683bd034605845b5916b1fee056410e886b10da20fc42581070186116c066c55521d9030e9de81a3014a0534a74978904f2020c06680c31f45041e00590851fee05645b587bb09660294765802901fa04440899525023e2a84083839f113d0036879800b210a022c0ae90f5034605840b480a52ade014c87c84a7001a05647fb8b6b22d5014e0b480a52ade1f240d1800b00a642120d1c0a50016421487b81cd03aa52ec82c400d82ba43d40b0800b210a08744378169014a55bc3e4800b210a0034029d5030256437431c8002801b43e45b5916b1fee00cc707800d00a50586052800b047252ec78e832282bb002c2c1829081bf15447fb40a58016421487b80df014a43d431296e321ee002c84280a521ea189406f8cde81c7038c16e8f4281bf002c31680a58016421487b8169014a052c06f810f02ba5aac0f09087119a43a48d79133034505760058169014a2aea06fc00b210a43dc82c91a103aa16dc56140a5a10a06ac40b408b81ce038c06f80a521923d0c7d18515011505360ae814d029605820a6c00b0c5a05320b0d3930016205c0ae84fb21ee15bc87984fd1f46231c92980ef171a497c05b415d829a002c31693930016205c0ae908521ee52ec18c905882bb002c9c984fb21ee05741028fa309fa43cc40b84b1093a125c95195a1143105760e6814d0c3e002c84293931fee056427d90591aae0404052821d293621ac42f8ff720b204040058d5721ee15542db90ed030e020c04395171e8505364c7815d029a4e4c00590f70bfa180c40b93ab167905760a6939309f6002c87b815d0c0a205c55d415d801643dc5bf8a5f12365aaa0a6c4fb0016421487b814b029a43d43128b7f2d5607840ea861b21d24164735925f1a2505360a584fb21ee3b2c2b790f309fa3e8c25e852e814b3b2c07380e301be43247a18fa329ce3aac27684f5062d014e0b090dc8017014c34a814b0015014e0058559014a43d40b2814d20b207e4abe810f23363fdc01e803302ba15447a1828100a632d427390ed096e4fca029c61f09c2105c28a8521050e2b8c0298fa32a46037441d896d0c9243b425684a5024211dc87c90f30d2212620a6c00b21ee029487a826d02f246840a6400b814a43d487b92fd20b2) (q (ReplayFast.packedGroup 6 0x1fec1f29099026e04f4697974b1c42036a09ed09923a2184c2df8d05136e33fa09bcd2b07ea1bfa073c00b052e0dc41f282cd01ce04dc6948cc10686225445a85ef084104de0af8371057a1dcc20084370f4e04dc8e88d2f1442289468e86db0f8e20b42c58cfa826f04dc68d8cbd0bde2bca09bc95912160dc44db8a151a5a284445386852b5104d65c58b81170a258c5c3412f80a6049c15e81050ee25b34a0887fb1c421a8c7b590e4824f0be4a08839f057a04143b9840708025b3475b8127055212d435692d3024a07f48654127859a504415e96cd00a6041417c839f0642049c3e2812e824f0af4b6681050ee6101c7e2972d2872049c3168ab2820b014c17c9411020a04d41cf916b044504d617c810500a60af47e280651d82582412a813306c21fec4bb89db2afa18b2099d15b2b420b62082c053057a5b3475b941105f20b344e3839f020a1a8c145812f9ed6000c00590e51eae403409780e5038a056c9b6813c825f002c1bb900c82572d4c5ab8d26824b18b46b04053857a504417c8241080e100402980f92b79014ea0882bd05f209042008407074e014c90591331d66234c55d412383963da2090d60d1c9e3d640ed8636821737f40ca915b28161fecad085bf005a1da43b88255021604841178eb2824315040908b2316062cea090d40b15762bc4ad084790c023d5480587432225047e0ce93050ef1046eab68de2820f037c083411184864a1207fc06325065a5427996eb033a03fa083d009038e06c47a9953120c903fe16085511e2206d47e640e9ab7a101a071c30315f5019e0718523196a03fc2718693020e175c66e80670fce169c2d280e90a563a42083c68f01c633a207fc68f01c603fc67440678a5614a403340ff81c6148c65a851b2aee1abc2998b2b16662c8c58884c526ad03a6b9484ae81c7148c347975881bf1544ba940cdacfe2d92061c681157502e625b8472816b074c1088aba8043008401387c7029102ce19294a0800b001421540a5961a09745af409f86a202e203bc077250a01dc0118e1b013d01de70d95e30046090a031c015196a5bac00a8cb50e06202401180190856008c0048019033a1fd4031916b28de4a143ba8e2f16f1018e0118009002a32d4a108cdd0b9e263c00c817f033a1c0c40492830fea388c7e6800d2196583c0e3868d1e3e1dd417682f3046a3df42918003209e059407086ad06f240648358c5318921a2403b40158bd6018c3828809002a0b9427087f51d2a004436781ad12790056031870510064a0c404842700460024059961d00fe0674052876b0ed21d8cbb98493001a432cb0783df149644fca4685bf0af63a5c36784972ae619c400a40b38bd617649328cdc814b1384011946f28c604bc09680751f69018e270802300c6085c0528063042e124c0318217250a008ca3140a5ab76027e35c8e2280c71384110809f00c60294b628e22814b008c35c8f2c80c7008ca37809f0bb217ac66e92650bd6138499292830046002414090cb08f600342f285350a263c447a783df14963d4c58a8f19095215740f98bc8806703e48c1401f803e16fa011c0330046003c40186f72d3a33042f58ce480675a740118949004600cc30f800f10061b1cb7384252d3a3504bb591af00c602945ed8c67196e331c5db8b74814b008c6a082212dce1094019861f0046003c40186c7235e018cbb582590bd6336c5bc89a719d5008eb4e8ae7019a5b9c00781771a82200c37b80dd084a4a0c3fa8af315d602cc57e80b515f2008c05240b58e1a257cafb843707161612059cd41001e200c37b872f01b900ce05980c300470d7c00788030dee5a746a096e725061fd43dd83d916d64b9c1f58033155e484459382632326008c01383c5016a259c450849301bb0d44159800281b71a8c84d40c38166003c40186f72d3a350406e80df089e030c06d85cb15e1037e1a880030566179460840dd8166003c40186f72d3a350457380db089e0d44551800281b75b9c212969d1a8208bc061819d2ae24a12061c22f001e200c37b969d1056030c4c740b3801e200c37b96e7084a5a743fa80b301b6052c41586990a8a135410740db931e1fd49418d41014a003c40186f72d3a135406140cd801e200c37b8af68167263c3fa92831a82029400788030dee5b9c212969d045e02cc0ce882b01873b344c840b3845e02cc4c881a48167003c11787f50166388c55d8af11f2205a406188b10ada2272061d69d0352172a059c22f2d3a1fd49c983eb1f2206a40dd40a58f764b9c1f58b9a813b1bc488784a32229022e06b87230de9022685e90cd06123e92022c171008901de0aa83c680e705ec6a8404d88460e8201ac04d006900fe103803e80df002420e40658ff610a202fc6d90ccd01761b58027021e0c2a02bc7b70ca5014e0b68aa8808b05ccbc740438ec62f1a01cc50d1106199c28340378eda1ddc2bd40338f72005c3f1402581d607fc9a9400d80ee560a005c0330016038c842400b806600dc02e802521ea002c816800d1fee03fc0a890f71f925a6401d885d11a218844474037804a43d4005902d001a3fdc07f8ecb006e21c43ba9059039a3f2401d885510964d0201bc02521ea002c8168f4321ee3f2401b81fb008a416201bc03300ba009487a800d001640b47fb80ff1f9203a41174033804a43d4019862121ed) (ReplayFast.packedGroup 6 0x4408181a90f5206ac0d6c25d15cd004694196eb0e0a200c3b4913f1012109c2059773020606a43d481ab15ce2b7c2c28af715e6004457441ab802a319c4428cb283532be400a8cc2802318bc375861b00224bba0d2c06315d5031656d8ad316522cbc0628b2c83471fd4381959a82fb2bf400a96eb198d004637b87f505620adc56a891d06922594392804b0a520044b6992312321034e94187f5034a06a4b75832d1276008c205842b070a4994004857d03461c140698179161e2d541ad971b164207dc375862f09861b3c5b0852b113605f456a871d1ab506a668481a5834a0cb4011800915dd0696011800915de002494187f52dd624ec56c8adf15ce102c1c2842b24ca0d6c5798769100205e431786eb227e16fc57481f709861b3c38c8af728f614ac15b889b02fa2b520d1c00915bd067e39a83510425061e0b280da822b0b240b140fb822a03ea0bfc6190c2633b20bdc051130a16fa04ccbe717ae2f8c5ec83732f1a5bdc3098bd50206182c3078be101322f720bbccdd19d60ab45754175af465c0c202416392420024719408f811e0ffc6c288c31b29023e5e0808f17a5058615a84c90fde4fb4894923b12aa1a1a055c4d10e0e02acb0d41158efe0da408a848882b305648868555200d05662a8815882bf10ac005415d81d62b8c780415b82b6375c84c415b83e6078481141598a9e40020aac02313cd03ee3e383e6811303ec044415186c22a0a0a4d32928de18b2092c56d0d3103be15a835b0c5e1e2c3d487ef1d4a4fdc48485bb23b5034e3b4913f037d0206a3780d280fb2c1412e8b44805b1374016405f84ce002a01fc05f2bd600fc8dd84450b5a0b1c0408125066e07e4219405f80fa0d8408181492266017c4ca84f7074e56b44e3405f81de49e402f8406829303e48c182cb138d022e3fd908701de1f54045407d82920d8403e803f0ff61f1c43a83dd245635820a7c3611356101a0a4c149088a46720a4c00f08d503ee7c48f97060e3e6a040c36101f6053c1a7407d801e11ac03a807d06c2003c3fd919d080e44cc0408151059205243e385690e2a271c36487411c261cfcb6696d9232505461b0807d00ea0164040d19d074e058c4e3403f807e49a41b0803f073205d41ce82a70a6d00fe0b781510a6e0d840b78155007e3fe4157850e807f02048998361080e23343fd919d007e08b427b810280b3052402c415785420a741cb4155829e15820a8c7bb0ff60faa040c445259a528c222919d0da250fc95684bd06c2003c1cc839d02ea067c153804907ba29f413180f929e216c47848080829f0aac54c414d82de35820a4c3d507ae012209ecf6515e1018657c854315aa161421b83cb15e60524adc8061027a2bd20a4c54315aa0ae421b83492e6e4f04134869d15e9051e20a8146827b1c4c3d494030f9e11f449f89130cc609a48fe87930279051e218800a827b0604576413786561ce456a40018952000209ad3931c4500f608781f9007a4bf2099c009020504be00485d51751049e0b8809a821716a426c410382062dd45bc85eb1575001638180051011040e5bc810316fe178455d41038206049c5c58b7902162ddc5c487ed25462e0c39787c1270e573c5b39219086e2db45c2812f13264b9c5b4835b25da22bc2e982d516fa56245bd412f97122e1c0d983e28217049c9cd8b8a8207040c2918b8482072de40818b8b2eda042a081d283170250845c38b7902062df428a8b770c1e1412093c10316f2042e5be85d51575040eac4810b020614545bb410b96f2245c5c4410396f618543d88b790e0650845c385a30f12148c5c284592e062e044ab879f11c623ecb7092d12bd21f3414d849f1575032ebac80e719d100ee01d8227131e05ac06581030c423c32065c1030076089c0b281b115e2188478b80cb020700ec113812702f205940b581731e2a3c2c0d8946d0aaa3d341e985c319f9032e09381b1019500ee093817902d600ec7018aba8077049c0b58173025e049c08581030aba00ec42a884b02d64d04788410b824e05940b5810b157504be78581b11575049e0b28f1903ce3d5208fced12656520418f86fb1051042e0d88efe820b3f340e38f1e81c306d40d88f1081b71f1c99c83c2813b186c6844017802e1f6c08f409b8012596a037cf35038e3fa2032c33d0015010615e95872aa20102029c90719b901063fd82bd009a5404ac781fd045e03c411581730e76053cae0957d001a1c1ca3883fd10e244cc02083c50f8a14542918732808344cc3fd873b138e5374046839f013608f41dc866d0cd2462c029848f0082047c24280030ca2438c7d98557076a4484070809d2355014e32a8132809b0be4a088ec100ca0af47e2805301b604146fe819522b6502c3fd85bf0ed21dc408581330a82262402685a704a601bc1ef8a7d09ed041615e80651f8a1442061cd7901861abc2a340e9960a2c3c57f82d31611039ebac873680df2aec037800a81b7014c06d87e705f2504415e812501f20904074840081b7014c15e96cd1f8a3b04a0882f9055212fc35387b701b6358417c8ec1057a3f14b66805328220aa425f86a70f6e18b406dc4bf0552554c2f885df0fc655244dc85bf2771014eaa88053057a04143b98401080e049c0978445138e10dc3d3877105fe1b7c17c82472d9a3f140328ec12822000c073957d026a))))) (q (q (q (ReplayFast.packedGroup 6 0x39bc04e8ae901324ffc3cf8af2813b1fd4396913f0a9247fc1b24099800a39bc5758aed0c021eb42c487c107961e2c57493ff25022bcc57a87270ac6068c4578901056218a404c9201119624dc3e686790826592204cc13103b2073c537925b15bd01f600292368097016457b804900fa0124390807100b21f2400293fb0b521f04397915315aa2ba405f911d0e421fd40258fb080fb1f249fd858c80e32aec02cc05902050186002920680b3001411783710bc2173c2f280590e52018466e8cb528c65c247c284272bc50186002822f0e52067465a946309a23e142df8117150d016630085e50b9e178466e8cb52b12336a024c0490bc2018a024cafd0206012402c860706e20014117833d08560184568895115bd018610c908080b3040c002822f081e1e2c081860700921614983895522722b7c1ad870528aa2bac02c840b101101663d4876107da14e40bc85dd22962b9a024c103000a08bc20780590206181c3d48aeb15de01844ab88fb00e246c457686790ad21e7c57986830cfa2bdc0248af5017615dc5744071800a1f242ac810a80c34bc4919804880b316d400cc5c90031012656a833515e900ae0028af0802b086c1d38892800b0184002804924b21d8c8a98059004651bc8ec840b0f06204400a8ad925065db4951881b2432148429294710d4604acb5293ab157601c4015847702b2014c03e407180b2001400a80231022012492c876325464eac006960f2506486409586a328de2b64a46820080c318ac02cc04900b249643b191d9000a5db4772881a80930124941969500c201c203ec015000a5db466e8b1100322b845918b2f030614fc264835b0f5a16f2038c01500ee2baa032c25d196901860028811000a4e6c00a80052eda01849fd8aeb00fa06b42e88b0880c30014ab780792e9e5da40c24059a4b21d8c28a92830a4650843818015000a1fd4951881b02561a8c9d588dd1aea2aea024c0230291005600a93fd00090056002976d009200546a08009033a016466e81491c46026c0b980ff00ed0056024802300290126002976d00b2064439781a6802b10ac0324005800a043400a806115f200142da804900321744011806115b24a0c5798ae70a2a148c5748af70c1e5e32030c0050b6a01242ea8018809300140248adf00b317540314049834a4a0c0028023002a012402c87051012102c08680710a7a175456c8af90f5224c44578957249a040c57c87a906b61e0c3b587630ec2262cbca843700c22b5457483c3028a1682038c0710baa2bca038c06316510166002810d000a01640388c6b18ee148c2e88c6680e301640248783002a008c941870d18e631e461980af17b1016601180050b6a05dc02c9283002a0264011800500e215f4206815e80e31c3408186130d6e01c40ba879d1b76310a02cc09900b2005404e8cd50a36349a04ec023000a4a0c3d4809d19ca146c664409d8a7a0274291851b0ba232ca04ecd17188e334c224851506a9026602c8015004600142da928317da2f7c5ee80990a362faa02cc01500460014941805917da16d45ef80990ba22fac2918bda80b3016404e80232506310a04ec0150046016462487a9056a1c6400284c90fe218bc376890912b20e542be810280b30ad438c80050992183c00a80230fe24a0c2068059087a10ec04e80a70c5e09242b280ef11ea236c0998ce7110e174428086a505b5029e0118005250604bc579409da5061bb437386f3197a148c68b4059881a1c6430793ed00b248ec376895d102a1ea468c40598e320582024c0230292008c00285b500b20064024405980b218ac01188030e0a49640029571047e17445734059a5064964b4a805900ef037c756910e80b3200c38296c3002a008c9418ceb00c60312024c17718d50056a108049002a2b9a024c01515d617440024015a84200142da801511ad00460088048808b08a42ef8011817a0162002c01115de004400a8005284232e2002c01101a6011494180050046029c28a852100ee18ac093800d0d5a040c6828ccd013a4482002c0230022340c0028aef014f005465c404580464a0c06980110a46146c66e9695008a18ac0a496c30a520034525861d090a4a2a022d6f12d861da43b192830a465a5400880d3008a029c3fa82bf2ae2124c06e8b04814f18b4022859f07ba14a428d85230dee004406987f511fe0d2c053891d0e4a237413b40a7833a115492981d3016a00545c740458c5a1a3c28d801101a61214175816f014e2bba008c0d302fa011400896f12dd6568405c810724ca14acad0862b230617ccb7896c30ed61d8c97e80230a6a0f0a083d571004603740888ae681bb55c437b8023002a1fa455d842b011603742738efd03ba07447a483f71e3d03767d481dd03a243f41fb9060808b05f406996eb0022008c02280dd0292124cadd926481bb011494196eb0022008c55d8aeb01ba2bdc57381ad228224ec316853529765a545798aed08da1864818908f03b243ea06ed647035a2bda022d26500224a0cb7590cb004651bc23d810715d618ac55d800d2196577c94180450d5a056406e93850255011601187992ee636a40aa86c10a6a01149df91c915aa0acc21f8fea808b05c402241078046018c04d8173020d01166df804480235bac011801115b2005461b4011add61c144018769227e2024213840b2ee6) (ReplayFast.packedGroup 6 0xdfc37c8ea683df5514205877505ed04ce076804c8223440c7d981ef20750386070938681871abc06181110bd604ca0fcc2a906d90266315809883ef187c2ef859b0349059e0b38aea83c74e1c070844700c502661178b012d1e0f64164809883bb1b3436c93cc83b70a9c1c641c389ca3a4c24d41a3838620ac0024187824e061c04d418d8126066c087815b82b61d4a0c0c61f001220ac0d2414f85920692073c14d0f1a037a035c2bd0ff61a640a7825500d5030600783a9074a0f32031c06315d902ae0d1898e80c7063456f813f15fa076c56a806317fe2b42031c18d15fa04fc03185ff0c2a2bc45748aeb0bd21454573406383ba2bbc0ed8ad515be04fc0c68afd0f622a744aa9139130e2b6438d88ef0156018c31786310e9a1d7435a8af315ea45fc205866f04be403c0bc86790b322be41e58dcc8157068c5784063827e039c0ee8aef03b62b5456f813f031a2bf43d88a9d12aa44e44c38ad9104e255c47d88e311de018c41188f10ffe1b8c0bc8af315ee591c5448aeb01822be2031d5a1027e102c3fe851503b62b5456f813f031a2bf43d88a9d12aa44e44c38ad912ae238c3f98aeb0a7624bc1ac80630f761f1457c818116e1018e3fc80630496006c12f80aa83bb1a5c09f41db827e233c0fb8af103b6078c04e41db827e07dc57887f903b6027439884d70e9207720fbc7f9027e07dc0ed873109ae2bac04e87492eb9076e57b818d15fa04fc56f8ae9035a47744aa88272a5a2b640ed8ad1267a2baa0edd1dd12b2244ca998af514fe5ea40ed41f78a46032a0f1c13f0f7a07762f18ae6831b06349fe8af6831b04fc9d58abb15be1b8c3978ad52736494c57481ad0c2e063405f8aef254625e40c08faa83b7425c57941d9905648da060c6e90dc63dfc2c386790cde2d445838b1922961854060877112d22d3a066c0cd1665075e57c81d59a7a03ea0e8ce2f07ee048a0e7c8d3112502ee00580bb2a620a020e2c1c524da10220d8c0df0322002a02dc7f90e4a1bec3ab82b90692247426d84dd210e0cbc02d827d003503fe0d880ff0015072e4b092ac81e341a481d81e31f6502c62e080c8812302d471180f1016202442e18158838f1b1436c82fa838b0b0c957406180c22bc209cc2a3027106e614485b90881023e3f185f10fbd006e3fc81b900350016002808e81c7001407140cb800a032a061c0050185070e0028d78819b001406640e7800a039a0ddc0050405029600280a4836b001415d41b3800a1aa20d8c005043d06be002827e835700142fc41a9800a18fa0d2c0050475068e00289e08323001420f4185800a3d6a0c1c005159905f60028dfa82ef00147994175800a100a0b8c00509bd059e002976282c3001444b415f800a44d20acc0050a2105560028d1a829b00142184149800a33120a3c005183505160028b3a827f001457d4133800a372a098c0051a4504be0028cd68257001467c411d800a34c2088c0051ac904360028d28821700146254107800a33a2082c0050f4903fe002842e812f355c1a38eb280d3151c13d8b2080c30734030405b8eda00e41ba4047874e56b4795402d87b2025c12a80ff1e56108c03481051182011c02d95770059016e3dd800f1fc64f6a016c00508aa1d5c016805a808f025c034835f027e28042278453008d01a603492e6805b11942a4802c81ff025c1c8897481df05ac0a64097a5ce0f641af839b02de01a625e85aa808f0d7c3dd83d9078a2a2437d800f04b603bc3a08f370e3e251cbbe80ff1e560cc417184551cb215d408280470da6025c034820c820b00143fc805a81ff12cc9e940fb800a34b2077c3692ca1038638b862b24864a8c3df80f9219651c4b5240df800a10d206ec0050971034e2ed830e81930014bc940bb881602ea062c0051a0d02ee7138e13102d02d60708104815f050409a40a795fe097458d409f811a0fdc026409d800a051a04cc005001210bc0e1800a80fb001404f4071813a2f6201cc03911b9018e1b188b680c318143e94049931e16a44c84023845e265200cc44d15f9001600c800500462b641f78c4080571eec5cd8a010ef9006600c802b009200146878d2f00c22be2015d283005501861b88009045e103c081402b8d1e0dc43cc87f5110200aa02cc2c50c02181c67d402b800a0dc40158009045e1e6492c83710012040c02c82191fbe04740314059800a32ea024c019000a204457c84c71a1d00aea1080051cdd00661b88005009200240158059131e2b7c97d801915dd01661b880490012001457883710f160124015835b01921fcc004957b00b21efc90c800915ee06b42e4958915dd0166abd800506ba2ba457685fd0412095a015c049000a0dc40048af128aa00ac1b8804900120164ac48dde80b300ac1b8804900122bf402483710012001457687c9021500ae1b88049001200aa025c0fb2bc10126002898f00fa012c02c8049013201c403080590766328a04ec33918050186024807d00c20164025873515de0014ac492430a59018603885fb00c10266ac49243035901f602c8aed00b22bac3e4804900b201c402587ad000a163403e878b0fa224fc47e89371196026430080550a762b7c3f9835b1dc6059a04cc6010e6a2bac8b287c106ce111c959938315a22ba40c089ad0dce0acc700407d80fa01640028aed0f5a162402580710092)) (q (ReplayFast.packedGroup 6 0x1ae02e821100ba01ac28a80e280d7017400c84430086040c023851500d618b40e780af047d01ae165827701220fdc020405fa1322b2c95e805e80bb010c00c8443246e135c1178103039e591c13f85be805f00bc6b0404d836a2bc201ec3f70ff61dd4099401980860d9c15e8409007a0c1400c88cd00450066026803d060a0d9c15e84090086040c00c806b0f8e0a8c02e80890d7e066a044c06b22820132035c01906ce0af4204804300d6020ea5d862c80d70064021815b02050066026803d060a00641b38043008e583c006809b02ca0f0c1358771227e5742026c0470086573c00c803d020601340358517087e440a011c023020501ae0818367060a07144ca87c72c1e026c0a183c2809b573c08e95cf0b22006201ec019007a051c00c82bd0d66102cae780430206011c19a804d0cae176c04180890cca01ac4bf809f8c363332044c657066a040c0d980510ace363c4a6894b128a244c47d912501121ea4b8196d10a2e19ac66840899a42335430d92328107011c026865700860cd415e86b308161fec04181b3130a159c70b894d11fa2f3436140838086006402685db066a0af4359840b00d634041448d04809b00643fd804d0f46020c2ec8148810701343988043066a0af435981030ff6020c06289850f2a385c16f839302fa084c882911b03c207cc84d80252079020e15e824f01890136ae78043008e01340358335018a014407d8d8f0206042c09781310f16186c6d8867f12b2255c53f891311f61984095404d80321754083403dab9e00f4026811c80d7010c3fd8260809b573c9a48018807b573c60e804302f5006615e86b308160d9c20495cf008600f40cb804d003205ec56a4019860a006406c824f15fa04fc3c28af8809b00f4ae7804302062654865800d009a00640ff8ad4809b26548818fa703e2292c817403d80860d9c15e840923d2573c023804d2c1e432c01e80930e8a4efc01281c302e61394319841b15d900f6021804d001a011cb078367057a1024ac295cf059a01ac07b92fd026e027c01e810f016e066c0418088813f04e4b9d82848113000c87191031f663d5414b8e4a80d7040c1e187c70c660442026c043020626540218367057a10240c681028087085415e91df02f246ec2058047001211141648fc700860b9c0268ad527822bf457c8af515da3f1c577813f057a46ec20584450bae1eac573823b0481013602380090b8a01ac0268aec80d7011c0b1404d95fa1c6c06a86b1027e195ca144043808e002416485c5057a477c0bc91bb081611147e3857d008609a4035804d0146027c57680e90e220222074c26509862bf406ac71b101a25548f880d4813f1714384809f0452089c57681bf101a25644aa891323e2209c0dd86570a4e1ac406ad43115dd027e38485c501132bf44068955104e3a2c09f404d808601ac13482bd23be062c0bc91bb0816011c004844505923f1c2be95ab0506022404f804d0e1208b406a80e90d762bf2074c95912aa244c4138e8b0375035667b81451cae2cf2026c2bd0ae64b84a73826705fa1c04026409f843a0c7412e857301d232da044c18b23961cc402782ef0d1501ae0238fc70229010e02382c91f8e058c90182bd23be062c1b38245008e11148dd87fb07ca010c11282410486028c035821f01aa4304881830d1f6501ae12082671d560222021c1cd2182440c855804300060c1c0dc40438012010c03587c506f62872035c2390099010e3b1837b008501365a982132235011e211804703960134ad395dd02d6271a026c4230082011e0238423057a58248ce80ed2376040c27b83a72726271a023c2bd08464674b04809f009a44cc8dd806b291e040c02384f680f301e40ef428b8352018a144c70b05ad0556004809d0256047407d85ff0b1211640aa866f0cf21044083428787ee00fa00fc01f0339025e50687690ee2025a009c013239909fe08787690096358213ec165013509ce0f581f1202108860b9809a819b1e840664071820609cc13e8445044201c4001427d889e040a13dc82b00c509ce1f2809c821b1cd413940bd8e6a02f202dc05b021901f639a807c84f34ff4086402d805a0432053c735014d09de39a9600834f1cd40d340e98e6a03a201fc03f0219019e033810c8117022c08640a58e6a0292136c7352bbd099eb69810c836706cc08642658daa0432131c735071d007639a801c84c3247408642598e6a135212bc7350a11094e39a8aa2849f22cc086424d8e6a5e12124c9470219091e410810c848713fc0864241ae6e043211dca5b021908e639a95c8846f0f74086415f8e6a057a119ca2b021908b6392810c84531c8c08642278e3e0432112c6fb0219088e39a873284431cd41a8421f869a043210ec3490219086e291810c842f1cd435642138e6a1a8a108c51b0219028e95680a2828f4fa40a3420b95363f5a104c44702eb0d9c0ba42078c0a1402102c14f12a5023e315808e80d7108c03541ff9f9605ea0edc34504ed05b60b681da83bf073446a410d821a339205ec35f001e1fe40ff8b6b0f7623041ec92e708aa1d1c1e2854909820facb1580bd1ede1a9a086caf70bda043200ac1cd002a49b427b83a720fa438c0ef8f9e8103073404040d781ae38ba101c45b0c9d03de07b83328403003c0ffc7bb27b64b9c0928988830f16740c3862c83f7) (q (ReplayFast.packedGroup 6 0x19c000810304f2011c01980ff08aa3cac02d814c8067005414381b0800b0134002803b007203fc05e809c800b00ec07f800f009a00e4002805500662a2a01dc035009a001400092fd003e2b8c08195cf009e00eca80957d008e0fdc0058517010900ee01a803b0071013e01a8039003e06b401dc03b254d0136002801f051606a4ae795d7281659c412e80a5014e019421b840b196e2c3c3c786151025011e0888ba51f4e07c48174039800a00d400f804300024bf401c8047001a432c019957d009900ce0198034809b027407f835f000201fc753825f042e0e0407f835f02061154b1585171245011e0028043006a000497e8039008e007c086404781fe0d7c01a92a70ee200cc1e14039800a010c00a8039254e014403e81530bda067a01cc005008600d400f81ad002a09b400181ff00fa17bc1294005806a20ac00c882b2b12007c002934a806b00d44cf804f006b010c01a801f118e000201ac0350072040a01ac0350096083201cc4f7006b010c0418000803f4e6c01c8053009a00d4108804700f2007c13b80032afa040c0eb8455002a0fdc0d8826304ea033c79580992d81007e01a821100720134029807904ee000c02392fd2afa145426b851d0c56568405c80772306033c00a801e8073014c28c8731009a00d410880470ff2568489f81ff0a9203fcbc38199059e00e404e4053806a013e4158018809b011c025c181032609ec07f4047a27a0004021c1811f96018a01ad647006a010c0e0913f07b6295201ac0430b4a169c02580ff008e568401a404b8086528c02181c1227e1dfc5574043808618b2023c51d0ae237640fc4043a27e00ee3b48771011d00e615c872b2a66563411893850916076c22e8216806306740254025833a000200cc04701fd001613e81ac8003010c0258103000a00040f381eb2cb605947b84001809600040b293932196003411a8e0302ce50dc06540018002040c002903b03ca440a000c00101e2040a000c04b00321dd4aa28e03000a012c00c877501d608ac01d808700620094ad995451e26003408f80ab0c3e438c001900b207600e414b80e50aa202840008271167e444c1019116804b012c1ef9118800b41a402590cb001a292c0128005009602ac08181e3009a20ac064404d8c6a591c0344005809602ac081804d286e034c00280e10a2a014c06e861702c1001628a8004809b0564357826f2c8e068c06640258156040c07f8209004a013400a80c9286e4d2cb2380c300d1013606f819104e63dd2012c0ff06ce4c24104804d0096003405580eb2b664c8c068822b012a05cc20380df002a1eec1e280b305462484aa48024809b01340ba80fe809b012c0818b412b6603ac115817301b60efcaa2938700320d7c7958ea703f6466411e9309064e1dc40a6802502320bd40278484804b4d440ae401980ba39e4012804d0ff21fdc0258103003238dc0d5817f269100663fd80ff0eee040caee822b01d6006471281f11c9901763fd87f90fee012c3218eef0ff2040c0bf8e372cb50096025810300ba3b3c73c81e903ca38ac0128e5c80bb012c081805d03da07ac0f38e55004a38a202ec04b020639cc0f981f51c9a0094712404d8ff61fe43fb810315de2bf403986131cf1012e081856b015618b405581030086074c717804d01fe012c08180431c5e578408980b0809b05a4007812507762272025c59d008f00540d840438192421c2e140198676003c2bf83b703b9005600a805d0032110cae780430206011c02583f7009a01ac02f8613013d017e02380432b9e0064221805d002a012c1fb8e6b009a017cb96953e80bf040c02f916b09ed01ae0d7800a809b040c56a80b715fa2ba4975895911b248d4577404b809600540b3404b802a017400c84432b9e010c08180470ff6012c026809b02ca03c40698004809b0064021810300ba1fec0238443009604d4717404b8eea24640d0837c802b0064221804d15aa017402181030e960d9c15e8015080e01340238ad90096017400c84430086040c1f280750cb201aca3c83a701ad01ae1b382bd080e08942da83e5011601ac7be407595b216d4b0789191efa0b2c035c2cd288e3d8c7ca810105e60b9c77e8f3d000657d441b8188802b0064221804d15aa011c56c805d0086040c1fb8e6b002a583cb96800b15d202fc7b183771f3d00560239463003201742218e6b07ee013456a804715b2010c081801500160ddc3a58f6280c3124c8b581d0809b0d9c02382bd00c2101c0ca806b008e013400c804b043601d2030c04700860064221805d02e20184a1b807480c30224081404d80ba006422195cf0086040c023822f009a0244005404bab9e010c0818047009608bc03080a3015f002c026c04d081e06ba051c04b008e0184021822f00ba00642218103012305c4044c6591c45018602595cf00ba006422189cf086e010c0818ad515e201840d68afd0f222ec411189591122236457480bf040e1af435885030626132c23e82690cf219d2035c12d102d012e02e80430206011c0259437010202440d6404bab42017400c84430086040c1fb8e6b032a00d403580410c5a012c27b404184ee0102035c769254e3774082405d80d6135c8d782bd00d6093c02e80190886010c023807904ee01040b8964680f3040c316864700f101d604d816b00ea02449b083f70501) (ReplayFast.packedGroup 5 0x82a003c003084620ac01240038006187c0d2814b00120d7c01086990a8a001c2bc862d09620112003c0070006187c0a7814d034a002401086990a8a00740a5800506be166c2cf80450022083c0138ea7018202a424940278006187c0d2800900421a642a2814b029e0d7c2cd8045000e053400e82f30925008600480070006187c0d2814f029a00740a5835f006e00841cd818304b607dc24940218006187c0d2814b006e0024003814f029a007404c8e49037a3a2200ec2cd02961f1c2ac835f001e0dc40e6839107120174b209679003a00dc0b7859b025200a401380fd052a548476b8e611d363afc779813b052618f442d887b04a100761f5876f0c59000e00e82c9088a00241d8801d0092008400e84450012001c211939d11d6575c1268003030a472c12b401d801200bc9ce805b003a3814973401d80120d7c003802f009a00ac0a6802100861f1400e866f00b64e749ca804b11d6013c1c38a4b04b2095c3d181d503f62f343e581fd031d013e0638ea6809b581c017404b8eda010e01788eb273a001c004835f01f2292cb03939f2332060c0fe80b4805f0084003802f0086263c02a80208087012c003800906be0f64021402bad76060a010c0210012001c015814d009a07f41af80f92c0e4e7c0c180b4809b03d41af93db01f2581c9cf919903f60e6c3e2825f048d00ae22295d7246d008601084452bae0b2400487fb001e00ac02687bb07b2154c11986dd0a950136010804985920122015c0210592001c0048049088a108c3fd835f005500860038009029a00840ec802c80430024010804f00990086003800906be358401080438306124a010c4bd24ed001e010800906be001c1cc80c7102d0086004835f000e008400483990132205a010c61f034a052c004835f000e0e741cc82a70af218b425885de800f014c30f81a5000e00849db862c800f014c003861f00120d7c0b78043040a055c11b404380a6187c0d287c707d6528c04c81b6800f014c30f81a50f8e052c02e814f00120d7c04e86a10086001c12583d70d8a1b6401b81c7060203cc539404380a6010c30f81a50f8e052c02e800906be05b410296410e820a8c246862d2946147c036405d8af2213c2c040438c3e06940a5800906be003c0e683d925ca0e8cab182052c82010c14a4055a756015202dc1d9001101562f3815480a7581c025c04b009f263c6fa8eee8097581c004804b009b358442786992c45012e00487bb07d64b9a021c255047a01c41df403b800200140ce4039824a52ea01ac0af0067032409f813d000b001402591a1008500160028035003e000400690cb15c655f407c8a4b2306)))) (q (q (ReplayFast.packedGroup 4 0x3c00c8443002a040c316803902b5005600495cf000a003c22180070006040c00690cb2a6218ac07c8a4b0596460c58a80db0c19003e003807d0bb6069a003c003001e005c0078007000600ec89980150082019a00ac0030022003c01d82bd000e563c002803d002a0dbc0818061028207240904015800600440038a0d0cb5003e0078007000608bc00d80350205003e007800300222834460800300222834003801d0cb6005200ec003045e0044003809701de4daa00dc0030022001c08187c12aa203fcb0e807f033a0cec00d8005011a024c11781232726025a00bc015007500460018000800f001c00a80030076001c007c01501fe000c081822f131e00c410c840f10564264300800f0f8233ea007c001141a00c407f800f02061e04458978704fe13da003c011000e000c00080172b9e0fdc01080230126066c084801c8047000c01140218006001c008801700020fdcae784230206020400ec003000228341178103132a1dd402c8f84802f08bc07f803125ce00b405680bc802300440038003000200ec1fb92fd0846049c55e4011800e1eec0018009000200141fb862d2976005c55e4009800600ea003c003000e03fc004800107ee061a004d237000e0fa40048003045e040c4ca815b0eea000c1178aa68013150407f83f72296) (ReplayFast.packedGroup 3 0xc0078013012652dc936801f0336045c08480e71d65003e00180090f76004401d8007088644cc06f80e727b601449c9800e8027000c008803b000e040c00c80170236004a00bc0030022005c01d40198006004401d9393002f00140074015800e057c2f680ce8013000c0048000802707444fa400f8006040c0078493028227d409083f70391003e00394b709250026004801308860fdc00780070006040c00a803f2bc6233403040158012004c00383f7000a000c16580ba8027003c0018103002600541088ae3008d005600190cb001a292a009c003000e040c10895e3118e004c9c989f4801f00140048003141a)) (q (ReplayFast.packedGroup 2 0x5dc0ad4009800600040018a0d272600141178103001607bc27b40058022003cabe80050022001c0018009141a003406f81770401003600880032b0a001c0079531001a00243dd803b06ce44cc934807b0442049c13e819100de0f141428013002a0922009c057224e019cb5480ce801f004400487bb000e) (q (ReplayFast.packedGroup 1 0x240018005045e205a000c003000a08bc003810301be05343fd800102ee056c01c8d608013001c00480df07120534001839102a2001411781030002) (ReplayFast.packedGroup 0 0x330002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31882 : (runProg 6 (evenMask 217) (s31882,get4 s31882 0) p31882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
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
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h91 h96 h104 h106 h111 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s31882 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3202,Z7150,(R u1 Z8 1)⟩,⟨Z737,(R (R Z4442 u32 32) u96 96),Z737,Z737⟩,⟨Z1495,(R (R Z5195 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2408,Z5869,Z2408,Z2408⟩⟩,⟨⟨(R u68 Z174 68),Z3501,(R Z7450 u111 111),(R u68 Z174 68)⟩,⟨(R u91 Z958 91),Z4630,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1782,(R Z5522 u106 106),Z1782,Z1782⟩,⟨Z2672,Z6312,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z392 1),Z3760,(R (R Z7790 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1127,(R (R Z4839 u78 78) u106 106),Z1127,Z1127⟩,⟨(R Z2001 u40 40),(R (R Z5627 u32 32) u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u117 Z2786 117),Z6733,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z614,(R (R Z4070 u32 32) u96 96),Z614,Z614⟩,⟨Z1315,(R (R Z4985 u32 32) u96 96),Z1315,Z1315⟩,⟨(R Z2241 u111 111),Z5728,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2945 121),Z6934,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3323,Z7200,(R u65 Z28 65)⟩,⟨(R Z782 u32 32),(R (R Z4465 u32 32) u96 96),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1521 u32 32),Z5267,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨(R u46 Z2455 46),(R (R Z6026 u64 64) u128 128),(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨Z249,Z3581,(R (R Z7511 u64 64) u128 128),Z249⟩,⟨(R u68 Z1004 68),Z4690,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,Z5551,Z1818,Z1818⟩,⟨Z2710,Z6412,Z2710,Z2710⟩⟩,⟨⟨Z462,Z3826,Z462,Z462⟩,⟨Z1165,(R Z4858 u78 78),Z1165,Z1165⟩,⟨(R u104 Z2067 104),(R (R Z5644 u32 32) u96 96),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u117 Z2834 117),Z6779,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z650 u78 78),Z4108,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u91 Z1368 91),Z5011,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2276,(R Z5761 u106 106),Z2276,Z2276⟩,⟨(R u121 Z2979 121),(R Z6998 u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3384,Z7297,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z845 65),Z4518,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1574 u27 27) u32 32),(R (R Z5345 u32 32) u96 96),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2582,Z6142,Z2582,Z2582⟩⟩,⟨⟨Z302,Z3635,(R (R (R Z7631 u64 64) u111 111) u128 128),Z302⟩,⟨(R u117 Z1062 117),(R Z4742 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1864 68),(R (R Z5594 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),Z6544,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z526,Z3866,Z526,Z526⟩,⟨(R Z1203 u32 32),(R Z4877 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 Z2121 121),(R Z5670 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u104 Z2897 104),Z6846,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u46 Z667 46),Z4220,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u91 Z1389 91),Z5034,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z5782 u106 106),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7053,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3443,(R (R Z7376 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z911,(R Z4582 u106 106),Z911,Z911⟩,⟨(R u65 Z1698 65),Z5394,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R (R Z6232 u64 64) u128 128),Z2634,Z2634⟩⟩,⟨⟨(R u4 Z340 4),Z3718,(R Z7730 u111 111),(R u4 Z340 4)⟩,⟨Z1105,(R (R Z4816 u78 78) u106 106),Z1105,Z1105⟩,⟨Z1924,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1924,Z1924⟩,⟨(R u53 Z2754 53),(R (R Z6652 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3935 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1268 121),(R Z4900 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z5702,Z2207,Z2207⟩,⟨(R u57 Z2929 57),(R Z6898 u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z715,(R (R Z4372 u32 32) u96 96),Z715,Z715⟩,⟨Z1436,(R (R Z5118 u32 32) u96 96),Z1436,Z1436⟩,⟨(R u46 Z2361 46),Z5816,(R u46 Z2361 46),(R u46 Z2361 46)⟩,⟨(R Z3100 u128 128),Z7083,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3208 u110 110) u128 128),(R (R Z7166 u64 64) u128 128),(R u1 Z14 1)⟩,⟨Z745,(R (R Z4450 u32 32) u96 96),Z745,Z745⟩,⟨Z1499,(R (R Z5236 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2412,Z5966,Z2412,Z2412⟩⟩,⟨⟨(R u1 Z186 1),Z3530,(R Z7458 u111 111),(R u1 Z186 1)⟩,⟨(R u4 Z973 4),Z4640,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1796,Z5529,Z1796,Z1796⟩,⟨Z2683,(R (R Z6348 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z418 65),Z3778,Z7801,(R u65 Z418 65)⟩,⟨Z1135,(R Z4845 u78 78),Z1135,Z1135⟩,⟨(R u104 Z2009 104),(R (R Z5631 u32 32) u96 96),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2806,Z6740,Z2806,Z2806⟩⟩,⟨⟨Z624,Z4080,Z624,Z624⟩,⟨Z1326,(R (R Z4989 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2248,Z5737,Z2248,Z2248⟩,⟨(R u57 Z2949 57),Z6944,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3337,(R (R Z7237 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z793,Z4470,Z793,Z793⟩,⟨Z1544,Z5288,Z1544,Z1544⟩,⟨(R (R Z2479 u40 40) u64 64),Z6068,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩⟩,⟨⟨Z257,Z3586,(R (R Z7545 u64 64) u128 128),Z257⟩,⟨(R u68 Z1012 68),Z4706,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z5565,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2716,(R Z6438 u111 111),Z2716,Z2716⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3830,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1175,(R (R Z4862 u78 78) u106 106),Z1175,Z1175⟩,⟨(R u104 Z2073 104),(R (R Z5648 u32 32) u96 96),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u117 Z2844 117),(R Z6790 u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z655,Z4116,Z655,Z655⟩,⟨(R u91 Z1374 91),(R Z5015 u106 106),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2289 u106 106),(R Z5766 u106 106),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3000 57),(R (R Z7015 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3412,Z7305,(R u68 (R u65 Z115 65) 68)⟩,⟨Z882,Z4530,Z882,Z882⟩,⟨Z1593,(R (R Z5349 u32 32) u96 96),Z1593,Z1593⟩,⟨Z2600,(R (R Z6168 u64 64) u128 128),Z2600,Z2600⟩⟩,⟨⟨Z317,Z3644,(R (R Z7651 u64 64) u128 128),Z317⟩,⟨(R u117 Z1069 117),(R Z4746 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1885 53),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2741 117),(R (R Z6566 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3875,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1212,(R Z4881 u78 78),Z1212,Z1212⟩,⟨(R u121 Z2128 121),Z5678,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2907 u128 128),(R (R Z6855 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u46 Z671 46),(R (R Z4262 u32 32) u96 96),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨(R u91 Z1393 91),Z5041,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u46 Z2349 46),(R Z5787 u106 106),(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨Z3052,(R Z7065 u111 111),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3465,(R (R (R Z7396 u64 64) u111 111) u128 128),(R u68 Z162 68)⟩,⟨Z917,Z4592,Z917,Z917⟩,⟨Z1712,(R (R Z5510 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2646,Z6242,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z361 68),Z3726,(R (R Z7740 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1114,(R (R (R Z4827 u32 32) u78 78) u96 96),Z1114,Z1114⟩,⟨(R Z1947 u40 40),(R (R (R Z5615 u32 32) u96 96) u106 106),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u53 Z2758 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3994 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4939 u32 32) u96 96),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2215,(R Z5709 u106 106),Z2215,Z2215⟩,⟨(R u121 Z2933 121),Z6907,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z719,Z4408,Z719,Z719⟩,⟨Z1450,(R (R Z5122 u32 32) u96 96),Z1450,Z1450⟩,⟨(R u46 Z2365 46),Z5828,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R Z3104 u128 128),Z7108,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3234 u64 64),Z7178,(R u1 Z18 1)⟩,⟨(R Z755 u111 111),(R (R Z4457 u32 32) u96 96),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1507,(R (R Z5240 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2416,Z5981,Z2416,Z2416⟩⟩,⟨⟨(R u65 Z208 65),Z3540,(R (R Z7467 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u4 Z982 4),Z4652,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1803,Z5534,Z1803,Z1803⟩,⟨Z2696,Z6366,Z2696,Z2696⟩⟩,⟨⟨(R u65 Z427 65),Z3787,(R Z7815 u111 111),(R u65 Z427 65)⟩,⟨Z1153,(R (R Z4849 u78 78) u106 106),Z1153,Z1153⟩,⟨Z2022,(R (R Z5636 u32 32) u96 96),Z2022,Z2022⟩,⟨(R u53 Z2810 53),(R (R Z6747 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z640,Z4088,Z640,Z640⟩,⟨Z1331,Z5000,Z1331,Z1331⟩,⟨Z2258,Z5748,Z2258,Z2258⟩,⟨(R u57 Z2953 57),Z6952,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3355,(R Z7269 u111 111),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R Z808 u78 78) u96 96),Z4482,(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5310,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6100 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z276 u78 78),Z3594,(R Z7575 u111 111),(R Z276 u78 78)⟩,⟨Z1023,Z4727,Z1023,Z1023⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5584,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2724 53),Z6466,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z493,Z3839,Z493,Z493⟩,⟨Z1179,(R (R Z4866 u78 78) u106 106),Z1179,Z1179⟩,⟨(R u104 Z2079 104),(R (R Z5652 u32 32) u96 96),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u117 Z2848 117),Z6797,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u46 Z659 46),(R (R Z4140 u32 32) u96 96),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u91 Z1378 91),Z5023,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2293,(R Z5772 u106 106),Z2293,Z2293⟩,⟨(R u57 Z3011 57),(R (R Z7030 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3420,(R Z7329 u111 111),(R u4 Z144 4)⟩,⟨Z890,Z4546,Z890,Z890⟩,⟨(R u91 Z1597 91),(R Z5374 u106 106),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2606,Z6182,Z2606,Z2606⟩⟩,⟨⟨Z328,Z3661,(R Z7664 u111 111),Z328⟩,⟨Z1088,(R (R (R Z4755 u32 32) u78 78) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1905 117),(R (R Z5603 u32 32) u96 96),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2745 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3880,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1230 u96 96),(R Z4890 u78 78),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u46 Z2149 46),Z5685,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2918 57),(R Z6866 u111 111),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z707,(R Z4275 u106 106),Z707,Z707⟩,⟨(R (R Z1419 u27 27) u32 32),Z5049,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u46 Z2353 46),Z5794,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R Z3075 u64 64),Z7070,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3472,Z7402,(R u68 Z166 68)⟩,⟨(R Z942 u27 27),Z4610,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1738,(R (R Z5514 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2660,Z6258,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z371 68),Z3737,(R Z7751 u111 111),(R u68 Z371 68)⟩,⟨Z1118,(R (R (R Z4831 u32 32) u78 78) u96 96),Z1118,Z1118⟩,⟨(R u104 Z1962 104),(R (R Z5619 u32 32) u96 96),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u53 Z2762 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1288,Z4977,Z1288,Z1288⟩,⟨Z2225,Z5717,Z2225,Z2225⟩,⟨(R u121 Z2937 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z723,(R (R Z4426 u32 32) u96 96),Z723,Z723⟩,⟨Z1472,(R (R Z5126 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u46 Z2370 46),Z5836,(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7128,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3259 u128 128),(R (R Z7187 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z762,(R (R Z4461 u32 32) u96 96),Z762,Z762⟩,⟨Z1517,(R (R Z5244 u32 32) u96 96),Z1517,Z1517⟩,⟨Z2420,Z5994,Z2420,Z2420⟩⟩,⟨⟨(R u65 Z218 65),Z3548,(R (R (R Z7487 u64 64) u111 111) u128 128),(R u65 Z218 65)⟩,⟨(R u4 Z989 4),Z4674,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,(R Z5543 u106 106),Z1814,Z1814⟩,⟨Z2701,(R (R Z6398 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨Z436,Z3806,(R (R (R Z7847 u64 64) u111 111) u128 128),Z436⟩,⟨Z1160,(R Z4853 u78 78),Z1160,Z1160⟩,⟨(R u104 Z2061 104),(R (R Z5640 u32 32) u96 96),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u53 Z2820 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z646 u78 78),Z4098,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1337,Z5005,Z1337,Z1337⟩,⟨Z2268,(R Z5757 u106 106),Z2268,Z2268⟩,⟨(R u121 Z2973 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3373,(R Z7290 u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u1 Z814 1),Z4506,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1567,(R (R Z5341 u32 32) u96 96),Z1567,Z1567⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6118,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z281,Z3611,(R (R Z7587 u64 64) u128 128),Z281⟩,⟨(R u117 Z1053 117),(R Z4737 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1859 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2729 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z518 u27 27),Z3859,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1186,(R Z4873 u78 78),Z1186,Z1186⟩,⟨Z2083,(R Z5665 u106 106),Z2083,Z2083⟩,⟨(R Z2881 u64 64),(R (R Z6828 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z663,Z4166,Z663,Z663⟩,⟨(R u91 Z1385 91),Z5029,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2306,(R Z5777 u106 106),Z2306,Z2306⟩,⟨(R u121 Z3028 121),Z7038,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3427,(R (R Z7361 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z899,(R Z4558 u106 106),Z899,Z899⟩,⟨(R u1 Z1666 1),(R Z5381 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2610,Z6214,Z2610,Z2610⟩⟩,⟨⟨Z333,Z3684,(R (R (R Z7686 u64 64) u111 111) u128 128),Z333⟩,⟨Z1100,(R (R (R Z4786 u32 32) u78 78) u96 96),Z1100,Z1100⟩,⟨(R u117 Z1913 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2750 117),Z6634,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3884,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1235,(R Z4895 u78 78),Z1235,Z1235⟩,⟨Z2189,Z5696,Z2189,Z2189⟩,⟨(R u57 Z2922 57),Z6884,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z711,Z4306,Z711,Z711⟩,⟨(R u91 Z1424 91),(R (R Z5102 u32 32) u96 96),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2357 46),Z5802,(R u46 Z2357 46),(R u46 Z2357 46)⟩,⟨Z3092,Z7074,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3493,(R (R Z7433 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z950,Z4622,Z950,Z950⟩,⟨(R Z1763 u106 106),(R (R Z5518 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2666,(R Z6284 u111 111),Z2666,Z2666⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3749,(R (R Z7768 u64 64) u128 128),(R u104 (R u68 Z378 68) 104)⟩,⟨Z1123,(R (R (R Z4835 u32 32) u78 78) u96 96),Z1123,Z1123⟩,⟨(R Z1975 u110 110),(R (R Z5623 u32 32) u96 96),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2782 117),Z6717,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z599,(R Z4042 u78 78),Z599,Z599⟩,⟨Z1302,(R (R (R Z4981 u32 32) u96 96) u106 106),Z1302,Z1302⟩,⟨(R Z2237 u111 111),Z5723,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2941 121),Z6924,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z732,(R (R Z4434 u32 32) u96 96),Z732,Z732⟩,⟨Z1479,(R Z5153 u106 106),Z1479,Z1479⟩,⟨Z2404,Z5858,Z2404,Z2404⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7137,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3205 u110 110) u128 128),(R (R Z7151 u64 64) u128 128),(R u1 Z11 1)⟩,⟨Z739,(R (R Z4444 u32 32) u96 96),Z739,Z739⟩,⟨Z1496,(R (R Z5222 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2409,Z5954,Z2409,Z2409⟩⟩,⟨⟨Z175,Z3503,Z7451,Z175⟩,⟨(R u91 Z961 91),Z4634,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1787,Z5523,Z1787,Z1787⟩,⟨Z2677,(R Z6338 u111 111),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z398 1),Z3763,(R (R (R Z7795 u64 64) u111 111) u128 128),(R u1 Z398 1)⟩,⟨Z1128,(R Z4840 u78 78),Z1128,Z1128⟩,⟨(R Z2002 u40 40),(R (R Z5628 u32 32) u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u117 Z2787 117),Z6734,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z615,(R (R Z4072 u32 32) u96 96),Z615,Z615⟩,⟨Z1316,(R (R Z4986 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2242,Z5729,Z2242,Z2242⟩,⟨Z2946,Z6937,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3325,(R (R Z7201 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z783 u32 32),(R (R Z4466 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1531,(R Z5273 u106 106),Z1531,Z1531⟩,⟨(R u46 Z2458 46),(R (R Z6028 u64 64) u128 128),(R u46 Z2458 46),(R u46 Z2458 46)⟩⟩,⟨⟨Z250,Z3582,Z7520,Z250⟩,⟨(R u68 Z1006 68),Z4692,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),Z5557,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2713,Z6414,Z2713,Z2713⟩⟩,⟨⟨Z464,Z3827,Z464,Z464⟩,⟨Z1169,(R (R Z4859 u78 78) u106 106),Z1169,Z1169⟩,⟨(R u104 Z2070 104),(R (R Z5645 u32 32) u96 96),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u117 Z2835 117),Z6781,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z651,Z4110,Z651,Z651⟩,⟨(R u91 Z1370 91),(R Z5012 u106 106),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2278,(R Z5762 u106 106),Z2278,Z2278⟩,⟨(R u121 Z2981 121),(R (R Z7000 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3385,Z7298,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z849 65),Z4522,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u91 Z1590 91),(R (R Z5346 u32 32) u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2584,(R Z6158 u111 111),Z2584,Z2584⟩⟩,⟨⟨Z303,Z3637,Z7641,Z303⟩,⟨(R u117 Z1064 117),(R Z4743 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,(R (R Z5595 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u117 Z2738 117),(R Z6557 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3868,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R Z1208 u32 32),(R Z4878 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2123 121),(R Z5671 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2898,(R (R Z6847 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R u46 Z668 46),Z4228,(R u46 Z668 46),(R u46 Z668 46)⟩,⟨(R u91 Z1390 91),Z5035,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5783 u106 106),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨(R u121 Z3039 121),Z7056,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3445,(R Z7380 u111 111),(R u68 Z159 68)⟩,⟨Z913,(R Z4584 u106 106),Z913,Z913⟩,⟨(R u65 Z1700 65),Z5406,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z6234,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z345 4),Z3719,(R (R (R Z7731 u64 64) u111 111) u128 128),(R u4 Z345 4)⟩,⟨Z1107,(R Z4824 u78 78),Z1107,Z1107⟩,⟨(R u46 Z1929 46),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u53 Z2755 53),(R Z6677 u111 111),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3939,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u121 Z1270 121),(R Z4902 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z5704,Z2210,Z2210⟩,⟨(R u121 Z2930 121),(R (R Z6900 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z716,Z4374,Z716,Z716⟩,⟨(R Z1446 u96 96),(R (R Z5119 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u46 Z2362 46),Z5821,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R Z3101 u128 128),Z7086,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3211,(R (R (R Z7171 u64 64) u111 111) u128 128),(R u1 Z15 1)⟩,⟨Z748,(R (R Z4452 u32 32) u96 96),Z748,Z748⟩,⟨Z1500,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1500,Z1500⟩,⟨Z2413,Z5970,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z202 65),Z3531,Z7459,(R u65 Z202 65)⟩,⟨(R u4 Z976 4),Z4642,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1797,Z5530,Z1797,Z1797⟩,⟨Z2684,Z6350,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z421 65),Z3780,(R (R Z7802 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1137,(R Z4846 u78 78),Z1137,Z1137⟩,⟨(R u104 Z2010 104),(R (R Z5632 u32 32) u96 96),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u53 Z2807 53),Z6743,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z637,(R Z4082 u106 106),Z637,Z637⟩,⟨Z1327,(R (R Z4990 u32 32) u96 96),Z1327,Z1327⟩,⟨Z2250,Z5740,Z2250,Z2250⟩,⟨(R u57 Z2950 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3341,(R Z7254 u111 111),(R u65 Z33 65)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4474 u106 106),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5289,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u104 Z2498 104),(R Z6092 u111 111),(R u104 Z2498 104),(R u104 Z2498 104)⟩⟩,⟨⟨Z264,Z3589,(R (R (R Z7565 u64 64) u111 111) u128 128),Z264⟩,⟨(R u68 Z1013 68),Z4718,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z5572,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2717,Z6442,Z2717,Z2717⟩⟩,⟨⟨(R Z490 u106 106),Z3833,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1176,(R (R Z4863 u78 78) u106 106),Z1176,Z1176⟩,⟨(R u104 Z2076 104),(R (R Z5649 u32 32) u96 96),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u117 Z2845 117),Z6791,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u46 Z656 46),Z4118,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u91 Z1375 91),(R Z5019 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2290 u106 106),(R Z5767 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3001 57),(R Z7019 u111 111),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3413,(R (R Z7306 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z885,Z4534,Z885,Z885⟩,⟨Z1594,(R (R Z5350 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2601,Z6170,Z2601,Z2601⟩⟩,⟨⟨Z321,Z3647,Z7655,Z321⟩,⟨Z1070,(R Z4748 u78 78),Z1070,Z1070⟩,⟨Z1893,(R (R Z5599 u32 32) u96 96),Z1893,Z1893⟩,⟨(R u117 Z2742 117),(R (R Z6568 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u91 Z538 91),Z3876,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1221,(R Z4882 u78 78),Z1221,Z1221⟩,⟨(R Z2131 u106 106),Z5680,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2914 57),Z6856,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u46 Z672 46),(R (R Z4264 u32 32) u96 96),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1394,Z5042,Z1394,Z1394⟩,⟨(R u46 Z2350 46),(R Z5788 u106 106),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨Z3072,Z7066,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3469,(R (R Z7397 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R Z938 u27 27),Z4594,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1720,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1720,Z1720⟩,⟨Z2649,Z6246,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z365 68),Z3729,(R Z7745 u111 111),(R u68 Z365 68)⟩,⟨Z1115,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z1115,Z1115⟩,⟨(R u104 Z1951 104),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u53 Z2759 53),(R Z6702 u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4946,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2217,(R Z5713 u106 106),Z2217,Z2217⟩,⟨(R u121 Z2934 121),Z6909,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z720,Z4416,Z720,Z720⟩,⟨Z1469,(R (R Z5123 u32 32) u96 96),Z1469,Z1469⟩,⟨(R u46 Z2366 46),Z5829,(R u46 Z2366 46),(R u46 Z2366 46)⟩,⟨Z3105,Z7109,Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3235 u64 64),Z7180,(R u65 Z20 65)⟩,⟨(R Z756 u111 111),(R (R Z4458 u32 32) u96 96),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1508,(R (R Z5241 u32 32) u96 96),Z1508,Z1508⟩,⟨Z2417,Z5982,Z2417,Z2417⟩⟩,⟨⟨(R u65 Z212 65),Z3545,(R Z7480 u111 111),(R u65 Z212 65)⟩,⟨(R u4 Z984 4),Z4668,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,Z5538,Z1805,Z1805⟩,⟨Z2697,Z6374,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z428 65),Z3789,(R (R (R Z7816 u64 64) u111 111) u128 128),(R u65 Z428 65)⟩,⟨Z1155,(R Z4850 u78 78),Z1155,Z1155⟩,⟨(R Z2029 u111 111),(R (R Z5637 u32 32) u96 96),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u53 Z2817 53),Z6749,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z641,Z4092,Z641,Z641⟩,⟨Z1334,(R Z5002 u106 106),Z1334,Z1334⟩,⟨Z2264,Z5751,Z2264,Z2264⟩,⟨(R u57 Z2954 57),Z6957,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3357,Z7270,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z809 u96 96),Z4486,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1551 u78 78),(R (R Z5327 u32 32) u96 96),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6102,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z277,Z3596,Z7576,Z277⟩,⟨(R u53 Z1027 53),Z4730,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),(R (R Z5587 u32 32) u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),(R Z6482 u111 111),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3841,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1180,(R (R Z4867 u78 78) u106 106),Z1180,Z1180⟩,⟨(R u104 Z2080 104),Z5655,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2857,(R (R Z6805 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z660,Z4142,Z660,Z660⟩,⟨(R u91 Z1379 91),Z5025,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2294 u106 106),(R Z5774 u106 106),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3013 57),(R (R (R Z7035 u64 64) u111 111) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3422,(R Z7340 u111 111),(R u4 Z145 4)⟩,⟨Z891,Z4550,Z891,Z891⟩,⟨(R u91 Z1598 91),(R Z5378 u106 106),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2607,Z6186,Z2607,Z2607⟩⟩,⟨⟨Z329,Z3675,(R (R Z7666 u64 64) u128 128),Z329⟩,⟨Z1090,(R (R Z4758 u78 78) u106 106),Z1090,Z1090⟩,⟨(R u117 Z1907 117),(R (R Z5604 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),Z6602,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3881,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1232 u96 96),(R Z4891 u78 78),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2151,Z5686,Z2151,Z2151⟩,⟨(R u57 Z2919 57),(R (R Z6877 u64 64) u128 128),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z708,Z4278,Z708,Z708⟩,⟨(R Z1420 u32 32),Z5056,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u46 Z2354 46),Z5795,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨Z3076,Z7071,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3488,(R (R Z7410 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u91 Z945 91),Z4614,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R Z1760 u106 106),(R (R Z5515 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2661,Z6260,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z372 68),Z3738,(R (R Z7753 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1119,(R (R (R Z4832 u32 32) u78 78) u96 96),Z1119,Z1119⟩,⟨(R u104 Z1963 104),(R (R Z5620 u32 32) u96 96),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2763 53),(R (R Z6712 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4006 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1290,Z4978,Z1290,Z1290⟩,⟨Z2230,Z5718,Z2230,Z2230⟩,⟨(R u121 Z2938 121),Z6917,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z724,(R (R Z4428 u32 32) u96 96),Z724,Z724⟩,⟨Z1473,Z5129,Z1473,Z1473⟩,⟨(R u46 Z2371 46),Z5837,(R u46 Z2371 46),(R u46 Z2371 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7134 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3260 u111 111) u128 128),Z7191,(R u65 Z24 65)⟩,⟨(R Z779 u32 32),(R (R Z4462 u32 32) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1518,(R (R Z5245 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2421,Z6002,Z2421,Z2421⟩⟩,⟨⟨(R u65 Z219 65),Z3550,(R (R Z7488 u64 64) u128 128),(R u65 Z219 65)⟩,⟨(R u4 Z990 4),Z4676,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,(R Z5547 u106 106),Z1815,Z1815⟩,⟨Z2703,(R (R Z6400 u64 64) u128 128),Z2703,Z2703⟩⟩,⟨⟨Z440,Z3808,(R (R (R Z7852 u64 64) u111 111) u128 128),Z440⟩,⟨Z1161,(R Z4855 u78 78),Z1161,Z1161⟩,⟨(R u104 Z2064 104),(R (R Z5641 u32 32) u96 96),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u53 Z2821 53),(R Z6776 u111 111),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z647 u78 78),Z4100,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1338,Z5008,Z1338,Z1338⟩,⟨Z2273,(R Z5758 u106 106),Z2273,Z2273⟩,⟨(R u121 Z2974 121),(R Z6979 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3375,(R (R (R Z7291 u64 64) u111 111) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u1 Z819 1),Z4510,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1568,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1568,Z1568⟩,⟨Z2560,Z6122,Z2560,Z2560⟩⟩,⟨⟨Z289,Z3613,(R (R Z7596 u64 64) u128 128),Z289⟩,⟨(R u117 Z1056 117),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1860 68),(R (R Z5591 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),Z6494,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z519 u27 27),Z3860,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1189,(R Z4874 u78 78),Z1189,Z1189⟩,⟨(R u57 Z2086 57),(R Z5666 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2883 u40 40) u64 64),(R (R Z6838 u64 64) u128 128),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z664,Z4186,Z664,Z664⟩,⟨(R u91 Z1386 91),Z5030,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2308,(R Z5779 u106 106),Z2308,Z2308⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7042,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3428,(R Z7367 u111 111),(R u4 Z153 4)⟩,⟨Z901,(R Z4566 u106 106),Z901,Z901⟩,⟨(R u65 Z1689 65),Z5391,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2611,(R Z6222 u111 111),Z2611,Z2611⟩⟩,⟨⟨Z334,Z3686,(R (R Z7687 u64 64) u128 128),Z334⟩,⟨Z1101,(R (R Z4789 u78 78) u106 106),Z1101,Z1101⟩,⟨(R u117 Z1914 117),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2751 117),(R Z6642 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3885,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u57 Z1242 57),(R Z4896 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z5698,Z2194,Z2194⟩,⟨(R u57 Z2926 57),Z6885,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z712,Z4308,Z712,Z712⟩,⟨(R u91 Z1429 91),(R (R Z5115 u32 32) u96 96),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 Z2358 46),Z5804,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3094,(R Z7079 u111 111),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3495,Z7434,(R u68 Z171 68)⟩,⟨(R u91 Z952 91),Z4624,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1764 u106 106),(R (R Z5519 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2667,Z6286,Z2667,Z2667⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3756,(R Z7773 u111 111),(R u104 (R u68 Z379 68) 104)⟩,⟨Z1124,(R (R (R Z4836 u32 32) u78 78) u96 96),Z1124,Z1124⟩,⟨Z1977,(R (R Z5624 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2783 117),Z6719,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z602,(R Z4046 u78 78),Z602,Z602⟩,⟨Z1305,(R (R Z4982 u32 32) u96 96),Z1305,Z1305⟩,⟨(R Z2238 u111 111),Z5724,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2942 121),(R Z6929 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z733,(R (R Z4436 u32 32) u96 96),Z733,Z733⟩,⟨Z1481,(R Z5155 u106 106),Z1481,Z1481⟩,⟨Z2405,Z5860,Z2405,Z2405⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7143,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3206 u128 128),Z7156,(R u1 Z12 1)⟩,⟨Z742,(R (R Z4446 u32 32) u96 96),Z742,Z742⟩,⟨Z1497,Z5233,Z1497,Z1497⟩,⟨Z2410,Z5958,Z2410,Z2410⟩⟩,⟨⟨(R u1 Z176 1),Z3505,(R (R Z7452 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z966,Z4636,Z966,Z966⟩,⟨Z1788,Z5524,Z1788,Z1788⟩,⟨Z2678,(R Z6340 u111 111),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z401 1),Z3775,(R (R Z7796 u64 64) u128 128),(R u1 Z401 1)⟩,⟨Z1129,(R Z4841 u78 78),Z1129,Z1129⟩,⟨Z2003,(R (R Z5629 u32 32) u96 96),Z2003,Z2003⟩,⟨(R u117 Z2788 117),Z6736,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z619,Z4074,Z619,Z619⟩,⟨Z1319,(R (R Z4987 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2243,Z5730,Z2243,Z2243⟩,⟨(R u57 Z2947 57),Z6938,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3327,(R (R Z7214 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R Z784 u32 32),(R (R Z4467 u32 32) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1533,(R Z5275 u106 106),Z1533,Z1533⟩,⟨Z2461,Z6040,Z2461,Z2461⟩⟩,⟨⟨Z251,Z3583,(R (R Z7530 u64 64) u128 128),Z251⟩,⟨(R u68 Z1008 68),Z4694,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),Z5562,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2714,Z6418,Z2714,Z2714⟩⟩,⟨⟨Z466,Z3828,Z466,Z466⟩,⟨Z1172,(R (R Z4860 u78 78) u106 106),Z1172,Z1172⟩,⟨(R u104 Z2071 104),(R (R Z5646 u32 32) u96 96),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u117 Z2836 117),Z6783,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z653,Z4112,Z653,Z653⟩,⟨(R u91 Z1372 91),(R Z5013 u106 106),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2285,(R Z5764 u106 106),Z2285,Z2285⟩,⟨(R Z2998 u106 106),(R Z7006 u111 111),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3386,Z7299,(R u4 (R u1 Z91 1) 4)⟩,⟨Z859,Z4524,Z859,Z859⟩,⟨(R u91 Z1591 91),(R (R Z5347 u32 32) u96 96),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2585,Z6162,Z2585,Z2585⟩⟩,⟨⟨Z315,Z3641,(R (R Z7642 u64 64) u128 128),Z315⟩,⟨(R u117 Z1065 117),(R Z4744 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1874 53),(R (R Z5596 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2739 117),Z6562,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u91 Z531 91),Z3873,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1209,(R Z4879 u78 78),Z1209,Z1209⟩,⟨(R u121 Z2125 121),Z5672,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u104 Z2901 104),Z6848,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z669,Z4243,Z669,Z669⟩,⟨(R u91 Z1391 91),Z5036,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2346 u110 110),(R Z5784 u106 106),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7058,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3446,(R (R Z7391 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z914,(R Z4586 u106 106),Z914,Z914⟩,⟨(R u65 Z1703 65),Z5410,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2639,Z6236,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z346 4),Z3721,(R (R Z7732 u64 64) u128 128),(R u4 Z346 4)⟩,⟨Z1110,(R Z4825 u78 78),Z1110,Z1110⟩,⟨(R u46 Z1933 46),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2756 53),(R Z6678 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3963,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1271 121),(R Z4903 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,Z5707,Z2212,Z2212⟩,⟨(R u121 Z2931 121),Z6901,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z717,Z4376,Z717,Z717⟩,⟨Z1447,(R (R Z5120 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u46 Z2363 46),Z5822,(R u46 Z2363 46),(R u46 Z2363 46)⟩,⟨Z3102,(R (R Z7094 u64 64) u128 128),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3232 u64 64),(R (R Z7172 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R Z753 u111 111),(R (R Z4454 u32 32) u96 96),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1505,(R (R Z5238 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2414,Z5974,Z2414,Z2414⟩⟩,⟨⟨(R u65 Z206 65),Z3534,(R (R Z7460 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u4 Z978 4),Z4644,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1799,Z5531,Z1799,Z1799⟩,⟨Z2693,Z6358,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z422 65),Z3783,Z7810,(R u65 Z422 65)⟩,⟨Z1146,(R Z4847 u78 78),Z1146,Z1146⟩,⟨(R u104 Z2013 104),(R (R Z5634 u32 32) u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u53 Z2808 53),(R Z6745 u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z638,(R Z4084 u106 106),Z638,Z638⟩,⟨Z1328,(R Z4992 u106 106),Z1328,Z1328⟩,⟨Z2254,Z5745,Z2254,Z2254⟩,⟨(R u57 Z2951 57),Z6946,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3351,(R (R Z7256 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z806 u78 78),(R Z4476 u106 106),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1548 u96 96),Z5290,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),Z6094,(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z270,Z3591,(R (R Z7566 u64 64) u128 128),Z270⟩,⟨(R u68 Z1015 68),Z4720,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z5579,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2718,(R (R Z6446 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3835,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1177,(R (R Z4864 u78 78) u106 106),Z1177,Z1177⟩,⟨(R u104 Z2077 104),(R (R Z5650 u32 32) u96 96),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u117 Z2846 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z657,Z4120,Z657,Z657⟩,⟨(R u91 Z1376 91),Z5021,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2291 u106 106),(R Z5768 u106 106),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3002 57),(R (R Z7021 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3417,(R Z7317 u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨Z887,Z4538,Z887,Z887⟩,⟨Z1595,(R (R Z5351 u32 32) u96 96),Z1595,Z1595⟩,⟨Z2602,Z6172,Z2602,Z2602⟩⟩,⟨⟨Z322,Z3649,(R Z7657 u111 111),Z322⟩,⟨Z1076,(R Z4749 u78 78),Z1076,Z1076⟩,⟨(R u117 Z1900 117),(R (R Z5600 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2743 117),(R Z6590 u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z541,Z3877,Z541,Z541⟩,⟨Z1224,(R Z4887 u78 78),Z1224,Z1224⟩,⟨Z2138,Z5681,Z2138,Z2138⟩,⟨(R u57 Z2916 57),Z6858,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z705,Z4266,Z705,Z705⟩,⟨(R (R Z1415 u27 27) u32 32),Z5044,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u46 Z2351 46),Z5789,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R Z3073 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3470,Z7400,(R u68 Z164 68)⟩,⟨Z940,Z4598,Z940,Z940⟩,⟨Z1729,(R (R Z5512 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2658,Z6254,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z366 68),Z3732,(R (R Z7747 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1116,(R (R (R Z4829 u32 32) u78 78) u96 96),Z1116,Z1116⟩,⟨(R u104 Z1954 104),(R (R Z5617 u32 32) u96 96),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2760 53),(R (R (R Z6706 u64 64) u111 111) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u121 Z1279 121),(R (R Z4966 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2219,(R Z5715 u106 106),Z2219,Z2219⟩,⟨(R u121 Z2935 121),Z6910,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z721,(R (R Z4422 u32 32) u96 96),Z721,Z721⟩,⟨Z1470,(R (R Z5124 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u46 Z2367 46),Z5830,(R u46 Z2367 46),(R u46 Z2367 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7117 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3237,Z7181,(R u65 Z21 65)⟩,⟨(R Z757 u111 111),(R (R Z4459 u32 32) u96 96),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1509,(R (R Z5242 u32 32) u96 96),Z1509,Z1509⟩,⟨Z2418,Z5986,Z2418,Z2418⟩⟩,⟨⟨(R u65 Z213 65),Z3546,(R (R Z7482 u64 64) u128 128),(R u65 Z213 65)⟩,⟨(R u4 Z986 4),Z4670,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,Z5540,Z1808,Z1808⟩,⟨Z2699,(R Z6390 u111 111),Z2699,Z2699⟩⟩,⟨⟨(R u65 Z430 65),Z3801,(R (R Z7826 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1156,(R Z4851 u78 78),Z1156,Z1156⟩,⟨(R u104 Z2058 104),(R (R Z5638 u32 32) u96 96),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u53 Z2818 53),Z6759,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z644,Z4094,Z644,Z644⟩,⟨Z1335,Z5003,Z1335,Z1335⟩,⟨Z2266,Z5752,Z2266,Z2266⟩,⟨(R u57 Z2955 57),(R (R Z6958 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3359,(R (R Z7271 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z810 u78 78) u96 96),Z4490,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5328,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6110,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z279 u78 78),Z3599,(R (R Z7577 u64 64) u128 128),(R Z279 u78 78)⟩,⟨(R u53 Z1032 53),Z4732,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1854 68),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2726 53),Z6486,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z515,Z3854,Z515,Z515⟩,⟨Z1181,(R Z4868 u78 78),Z1181,Z1181⟩,⟨(R u104 Z2081 104),Z5660,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2859,Z6819,Z2859,Z2859⟩⟩,⟨⟨(R u46 Z661 46),Z4146,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u91 Z1381 91),Z5027,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2295,(R Z5775 u106 106),Z2295,Z2295⟩,⟨(R u121 Z3026 121),(R (R Z7036 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3424,(R (R Z7342 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z895,(R Z4554 u106 106),Z895,Z895⟩,⟨(R Z1603 u96 96),(R Z5379 u106 106),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2608,Z6200,Z2608,Z2608⟩⟩,⟨⟨Z330,Z3682,(R (R Z7672 u64 64) u128 128),Z330⟩,⟨Z1093,(R (R (R Z4771 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨(R u117 Z1909 117),(R (R Z5605 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2748 117),(R (R Z6626 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3882,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1233 u96 96),(R Z4893 u78 78),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u46 Z2154 46),Z5693,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2920 57),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z709,Z4291,Z709,Z709⟩,⟨(R u91 Z1422 91),(R (R Z5060 u32 32) u96 96),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2355 46),Z5800,(R u46 Z2355 46),(R u46 Z2355 46)⟩,⟨Z3086,Z7072,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3489,Z7424,(R u68 Z168 68)⟩,⟨Z947,Z4616,Z947,Z947⟩,⟨Z1761,(R (R Z5516 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2663,Z6266,Z2663,Z2663⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3739,(R (R Z7762 u64 64) u128 128),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1120,(R (R (R Z4833 u32 32) u78 78) u96 96),Z1120,Z1120⟩,⟨(R u104 Z1966 104),(R (R Z5621 u32 32) u96 96),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u117 Z2780 117),Z6713,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4014 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1299,(R (R Z4979 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2235,Z5721,Z2235,Z2235⟩,⟨(R u121 Z2939 121),Z6922,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z725,(R (R (R Z4430 u32 32) u96 96) u106 106),Z725,Z725⟩,⟨Z1475,Z5136,Z1475,Z1475⟩,⟨Z2402,Z5852,Z2402,Z2402⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7135,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3263 u111 111),Z7194,(R u65 Z25 65)⟩,⟨Z780,(R (R Z4463 u32 32) u96 96),Z780,Z780⟩,⟨Z1519,(R (R Z5246 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2422,(R Z6018 u111 111),Z2422,Z2422⟩⟩,⟨⟨Z225,Z3560,Z7501,Z225⟩,⟨(R u68 Z999 68),Z4683,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,(R Z5549 u106 106),Z1816,Z1816⟩,⟨Z2706,Z6402,Z2706,Z2706⟩⟩,⟨⟨Z459,Z3809,Z459,Z459⟩,⟨Z1162,(R Z4856 u78 78),Z1162,Z1162⟩,⟨(R u104 Z2065 104),(R (R Z5642 u32 32) u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u53 Z2822 53),Z6777,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R Z648 u78 78),Z4102,(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z1339,Z5009,Z1339,Z1339⟩,⟨Z2274,(R Z5759 u106 106),Z2274,Z2274⟩,⟨(R u121 Z2976 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3376,(R (R Z7292 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u65 Z840 65),(R Z4514 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1569,(R (R Z5343 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2576,Z6126,Z2576,Z2576⟩⟩,⟨⟨Z295,Z3620,(R Z7602 u111 111),Z295⟩,⟨(R u117 Z1058 117),(R Z4740 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R Z5592 u32 32) u96 96),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2735 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z523,Z3861,Z523,Z523⟩,⟨Z1192,(R Z4875 u78 78),Z1192,Z1192⟩,⟨(R u57 Z2089 57),(R Z5668 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u104 Z2891 104),Z6839,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4202 u32 32) u96 96),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u91 Z1387 91),Z5032,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2321,(R Z5780 u106 106),Z2321,Z2321⟩,⟨(R u121 Z3036 121),(R Z7050 u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3430,(R (R Z7369 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z903,(R Z4576 u106 106),Z903,Z903⟩,⟨(R u65 Z1692 65),Z5392,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z6224 u111 111),Z2613,Z2613⟩⟩,⟨⟨(R u4 Z335 4),Z3710,(R (R Z7696 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1103,(R Z4793 u78 78),Z1103,Z1103⟩,⟨(R u117 Z1917 117),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2752 117),Z6646,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3886,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1256 u27 27),(R Z4898 u78 78),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2196,Z5699,Z2196,Z2196⟩,⟨(R u57 Z2927 57),Z6886,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z713,Z4310,Z713,Z713⟩,⟨(R u91 Z1430 91),(R (R Z5116 u32 32) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 Z2359 46),Z5809,(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨Z3098,Z7080,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3498,(R (R Z7443 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u91 Z954 91),Z4626,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1765,(R (R Z5520 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2668,(R (R Z6292 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨Z387,Z3757,(R (R Z7775 u64 64) u128 128),Z387⟩,⟨Z1125,(R (R (R Z4837 u32 32) u78 78) u96 96),Z1125,Z1125⟩,⟨Z1995,(R (R Z5625 u32 32) u96 96),Z1995,Z1995⟩,⟨(R u117 Z2784 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z603,Z4058,Z603,Z603⟩,⟨Z1310,(R (R Z4983 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2239,Z5725,Z2239,Z2239⟩,⟨(R u121 Z2943 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z734,(R (R Z4438 u32 32) u96 96),Z734,Z734⟩,⟨Z1485,(R Z5156 u106 106),Z1485,Z1485⟩,⟨Z2406,Z5864,Z2406,Z2406⟩,⟨(R u46 Z3177 46),(R (R Z7144 u64 64) u128 128),(R u46 Z3177 46),(R u46 Z3177 46)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z3207 u110 110) u128 128),Z7165,(R u1 Z13 1)⟩,⟨Z743,(R (R Z4448 u32 32) u96 96),Z743,Z743⟩,⟨Z1498,(R (R Z5235 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2411,Z5962,Z2411,Z2411⟩⟩,⟨⟨(R u1 Z180 1),Z3527,Z7453,(R u1 Z180 1)⟩,⟨Z970,Z4638,Z970,Z970⟩,⟨Z1789,Z5528,Z1789,Z1789⟩,⟨Z2681,(R (R Z6346 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z415 65),Z3776,(R Z7800 u111 111),(R u65 Z415 65)⟩,⟨Z1134,(R Z4843 u78 78),Z1134,Z1134⟩,⟨(R u104 Z2007 104),(R (R Z5630 u32 32) u96 96),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2789 117),Z6739,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z621,Z4078,Z621,Z621⟩,⟨Z1325,(R (R Z4988 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2245,Z5731,Z2245,Z2245⟩,⟨(R u57 Z2948 57),(R Z6943 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3331,(R Z7224 u111 111),(R u65 Z31 65)⟩,⟨Z791,(R (R Z4468 u32 32) u96 96),Z791,Z791⟩,⟨Z1535,Z5283,Z1535,Z1535⟩,⟨(R u46 Z2467 46),Z6054,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨Z254,Z3585,(R (R Z7538 u64 64) u128 128),Z254⟩,⟨(R u68 Z1010 68),Z4704,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z5564,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2715,Z6422,Z2715,Z2715⟩⟩,⟨⟨(R Z487 u78 78),Z3829,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1174,(R (R Z4861 u78 78) u106 106),Z1174,Z1174⟩,⟨(R u104 Z2072 104),(R (R Z5647 u32 32) u96 96),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u117 Z2843 117),Z6784,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z654,Z4114,Z654,Z654⟩,⟨(R u91 Z1373 91),(R Z5014 u106 106),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2287,(R Z5765 u106 106),Z2287,Z2287⟩,⟨Z2999,(R (R Z7008 u64 64) u128 128),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3388,(R Z7304 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z864,Z4526,Z864,Z864⟩,⟨(R u91 Z1592 91),(R (R Z5348 u32 32) u96 96),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2598,(R (R Z6166 u64 64) u128 128),Z2598,Z2598⟩⟩,⟨⟨Z316,Z3642,(R Z7649 u111 111),Z316⟩,⟨(R u117 Z1067 117),(R Z4745 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1879 53),(R (R Z5597 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2740 117),Z6564,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z532,Z3874,Z532,Z532⟩,⟨Z1211,(R Z4880 u78 78),Z1211,Z1211⟩,⟨(R u121 Z2126 121),Z5677,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u104 Z2904 104),Z6854,(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u46 Z670 46),Z4258,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u91 Z1392 91),Z5040,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2347 u111 111),(R Z5785 u106 106),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7060,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3462,(R Z7395 u111 111),(R u68 Z161 68)⟩,⟨Z916,Z4590,Z916,Z916⟩,⟨Z1706,(R (R Z5509 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2645,Z6238,Z2645,Z2645⟩⟩,⟨⟨(R u4 Z351 4),Z3725,(R Z7738 u111 111),(R u4 Z351 4)⟩,⟨Z1113,(R (R (R Z4826 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨(R u46 Z1942 46),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2757 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3974 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4924 u32 32) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2213,(R Z5708 u106 106),Z2213,Z2213⟩,⟨(R u121 Z2932 121),Z6902,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z718,Z4386,Z718,Z718⟩,⟨Z1448,(R (R Z5121 u32 32) u96 96),Z1448,Z1448⟩,⟨(R u46 Z2364 46),Z5823,(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨(R Z3103 u128 128),(R (R Z7106 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3233 u64 64),Z7173,(R u1 Z17 1)⟩,⟨(R Z754 u111 111),(R (R Z4456 u32 32) u96 96),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1506,(R (R Z5239 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2415,Z5978,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z207 65),Z3538,(R Z7465 u111 111),(R u65 Z207 65)⟩,⟨(R u4 Z980 4),Z4646,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1802,(R Z5532 u106 106),Z1802,Z1802⟩,⟨Z2694,Z6362,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z424 65),Z3784,(R (R Z7811 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1151,(R Z4848 u78 78),Z1151,Z1151⟩,⟨Z2016,(R (R Z5635 u32 32) u96 96),Z2016,Z2016⟩,⟨(R u53 Z2809 53),Z6746,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z639,Z4086,Z639,Z639⟩,⟨Z1330,Z4994,Z1330,Z1330⟩,⟨Z2256,Z5746,Z2256,Z2256⟩,⟨(R u57 Z2952 57),Z6949,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨Z35,Z3353,(R (R Z7264 u64 64) u128 128),Z35⟩,⟨(R (R Z807 u78 78) u96 96),Z4478,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5305,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6098 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z275 u78 78),Z3593,Z7567,(R Z275 u78 78)⟩,⟨(R u68 Z1016 68),Z4726,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),Z5582,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),(R (R Z6448 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3837,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1178,(R (R Z4865 u78 78) u106 106),Z1178,Z1178⟩,⟨(R u104 Z2078 104),(R (R Z5651 u32 32) u96 96),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u117 Z2847 117),Z6795,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z658,(R (R Z4138 u32 32) u96 96),Z658,Z658⟩,⟨(R u91 Z1377 91),Z5022,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R Z2292 u106 106),(R Z5770 u106 106),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 Z3010 57),(R Z7028 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3418,(R (R Z7319 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z888,Z4542,Z888,Z888⟩,⟨(R u91 Z1596 91),Z5355,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2605,Z6178,Z2605,Z2605⟩⟩,⟨⟨Z327,Z3651,(R (R Z7659 u64 64) u128 128),Z327⟩,⟨Z1087,(R Z4750 u78 78),Z1087,Z1087⟩,⟨(R u117 Z1903 117),(R (R Z5602 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2744 117),(R Z6592 u111 111),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z546,Z3879,Z546,Z546⟩,⟨(R Z1229 u96 96),(R Z4889 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u46 Z2147 46),Z5683,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2917 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z706,Z4270,Z706,Z706⟩,⟨(R Z1418 u27 27),Z5048,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u46 Z2352 46),Z5793,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨(R Z3074 u64 64),Z7068,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3471,Z7401,(R u68 Z165 68)⟩,⟨(R Z941 u27 27),Z4602,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1734,(R (R Z5513 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2659,Z6256,Z2659,Z2659⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3735,Z7749,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1117,(R (R (R Z4830 u32 32) u78 78) u96 96),Z1117,Z1117⟩,⟨Z1957,(R (R Z5618 u32 32) u96 96),Z1957,Z1957⟩,⟨(R u53 Z2761 53),(R (R (R Z6708 u64 64) u111 111) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u121 Z1280 121),(R Z4969 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R Z5716 u106 106),Z2224,Z2224⟩,⟨(R u121 Z2936 121),(R Z6914 u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z722,(R (R Z4424 u32 32) u96 96),Z722,Z722⟩,⟨Z1471,(R (R Z5125 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u46 Z2368 46),Z5835,(R u46 Z2368 46),(R u46 Z2368 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7127 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3258 u111 111) u128 128),(R Z7185 u111 111),(R u65 Z22 65)⟩,⟨Z758,(R (R Z4460 u32 32) u96 96),Z758,Z758⟩,⟨Z1510,(R (R Z5243 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2419,Z5990,Z2419,Z2419⟩⟩,⟨⟨(R u65 Z214 65),Z3547,(R Z7486 u111 111),(R u65 Z214 65)⟩,⟨(R u4 Z987 4),Z4672,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,(R Z5542 u106 106),Z1813,Z1813⟩,⟨Z2700,Z6394,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z431 65),Z3803,(R (R (R Z7831 u64 64) u111 111) u128 128),(R u65 Z431 65)⟩,⟨Z1158,(R Z4852 u78 78),Z1158,Z1158⟩,⟨(R u104 Z2059 104),(R (R Z5639 u32 32) u96 96),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u53 Z2819 53),(R Z6761 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z645,Z4096,Z645,Z645⟩,⟨Z1336,Z5004,Z1336,Z1336⟩,⟨Z2267,(R Z5753 u106 106),Z2267,Z2267⟩,⟨(R u57 Z2956 57),(R Z6968 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3372,(R Z7275 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨Z811,Z4494,Z811,Z811⟩,⟨Z1553,(R (R Z5340 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6114,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z280 u78 78),Z3610,Z7586,(R Z280 u78 78)⟩,⟨(R u53 Z1038 53),(R Z4735 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R Z5589 u32 32) u96 96),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2728 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z517 u27 27),Z3858,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1182,(R Z4871 u78 78),Z1182,Z1182⟩,⟨(R u104 Z2082 104),(R Z5664 u106 106),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z6826 u111 111),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u46 Z662 46),Z4154,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u91 Z1384 91),Z5028,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u46 Z2299 46),(R Z5776 u106 106),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z3027 121),Z7037,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3425,(R (R Z7352 u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z897,(R Z4556 u106 106),Z897,Z897⟩,⟨(R u1 Z1663 1),(R Z5380 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2609,Z6206,Z2609,Z2609⟩⟩,⟨⟨Z332,Z3683,(R (R Z7681 u64 64) u128 128),Z332⟩,⟨Z1098,(R Z4782 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1911 117),(R (R Z5606 u32 32) u96 96),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2749 117),(R (R Z6628 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3883,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1234 u96 96),(R Z4894 u78 78),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2160,Z5695,Z2160,Z2160⟩,⟨(R u57 Z2921 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z710,Z4303,Z710,Z710⟩,⟨(R u91 Z1423 91),(R (R Z5075 u32 32) u96 96),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2356 46),Z5801,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨Z3088,Z7073,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3491,(R Z7431 u111 111),(R u68 Z169 68)⟩,⟨(R u91 Z948 91),Z4618,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1762 u106 106),(R (R Z5517 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2665,(R Z6282 u111 111),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z377 68),Z3741,(R (R (R Z7767 u64 64) u111 111) u128 128),(R u68 Z377 68)⟩,⟨Z1122,(R (R (R Z4834 u32 32) u78 78) u96 96),Z1122,Z1122⟩,⟨Z1969,(R (R Z5622 u32 32) u96 96),Z1969,Z1969⟩,⟨(R u117 Z2781 117),Z6716,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z595,(R Z4018 u78 78),Z595,Z595⟩,⟨Z1300,(R (R Z4980 u32 32) u96 96),Z1300,Z1300⟩,⟨(R Z2236 u111 111),Z5722,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2940 121),Z6923,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z729,(R (R (R Z4432 u32 32) u96 96) u106 106),Z729,Z729⟩,⟨Z1476,(R Z5149 u106 106),Z1476,Z1476⟩,⟨Z2403,Z5855,Z2403,Z2403⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7136 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3319,(R Z7199 u111 111),(R u65 Z26 65)⟩,⟨(R Z781 u32 32),(R (R Z4464 u32 32) u96 96),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1520,Z5266,Z1520,Z1520⟩,⟨Z2454,Z6022,Z2454,Z2454⟩⟩,⟨⟨Z248,Z3563,Z7510,Z248⟩,⟨(R u68 Z1002 68),Z4688,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1817,(R Z5550 u106 106),Z1817,Z1817⟩,⟨Z2709,Z6410,Z2709,Z2709⟩⟩,⟨⟨Z461,Z3823,Z461,Z461⟩,⟨Z1163,(R Z4857 u78 78),Z1163,Z1163⟩,⟨(R u104 Z2066 104),(R (R Z5643 u32 32) u96 96),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u117 Z2833 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z649 u78 78),Z4106,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1340,Z5010,Z1340,Z1340⟩,⟨Z2275,(R Z5760 u106 106),Z2275,Z2275⟩,⟨(R u121 Z2977 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3382,Z7295,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u65 Z843 65),(R Z4516 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1573,(R (R Z5344 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2581,Z6130,Z2581,Z2581⟩⟩,⟨⟨Z301,Z3633,(R (R Z7604 u64 64) u128 128),Z301⟩,⟨(R u117 Z1059 117),(R (R Z4741 u78 78) u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R Z5593 u32 32) u96 96),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2736 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u91 Z525 91),Z3862,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨Z1195,(R Z4876 u78 78),Z1195,Z1195⟩,⟨(R u57 Z2095 57),(R Z5669 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u104 Z2895 104),(R Z6845 u111 111),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z666,(R (R Z4204 u32 32) u96 96),Z666,Z666⟩,⟨(R u91 Z1388 91),Z5033,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5781 u106 106),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨(R u121 Z3037 121),(R (R Z7052 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3441,(R Z7374 u111 111),(R u4 Z157 4)⟩,⟨Z908,(R Z4579 u106 106),Z908,Z908⟩,⟨(R u65 Z1694 65),Z5393,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z6226,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z339 4),Z3716,(R Z7702 u111 111),(R u4 Z339 4)⟩,⟨Z1104,(R (R (R Z4813 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨Z1919,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1919,Z1919⟩,⟨Z2753,(R (R Z6650 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z3923 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4899 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2198,Z5700,Z2198,Z2198⟩,⟨(R u57 Z2928 57),Z6889,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z714,(R (R Z4370 u32 32) u96 96),Z714,Z714⟩,⟨Z1435,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1435,Z1435⟩,⟨(R u46 Z2360 46),Z5815,(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R Z3099 u128 128),(R (R Z7081 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3500,Z7444,(R u68 Z173 68)⟩,⟨Z956,Z4628,Z956,Z956⟩,⟨Z1770,Z5521,Z1770,Z1770⟩,⟨Z2671,Z6310,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z389 1),Z3758,(R Z7788 u111 111),(R u1 Z389 1)⟩,⟨Z1126,(R Z4838 u78 78),Z1126,Z1126⟩,⟨(R Z1998 u40 40),(R (R Z5626 u32 32) u96 96),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2785 117),Z6731,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z609,Z4066,Z609,Z609⟩,⟨Z1313,(R (R Z4984 u32 32) u96 96),Z1313,Z1313⟩,⟨(R Z2240 u111 111),Z5727,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2944 121),Z6932,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z736,(R (R Z4440 u32 32) u96 96),Z736,Z736⟩,⟨Z1487,Z5170,Z1487,Z1487⟩,⟨Z2407,Z5866,Z2407,Z2407⟩,⟨(R Z3180 u64 64),(R Z7149 u111 111),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31882 ok31882)
