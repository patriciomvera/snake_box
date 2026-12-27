import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s27781 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3424613) (lf 90119) (lf 90119)) (node (lf 88255274414891845003001860) (lf 1117024657037197340) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412634141899923931268) (lf 8855473100950141190230) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803241) (lf 7674737332057157451802) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1138699) (lf 126452897726492) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 98967589650476) (lf 1433647) (lf 1433647)) (node (lf 114912858267791) (lf 7674566187574735667212) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389566517) (lf 7305757426680649449520) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812127763) (lf 14227767301) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447589) (lf 102266795671606) (lf 103916265447589) (lf 103916265447589)) (node (lf 14295916693) (lf 6936723447322287325198) (lf 14295916693) (lf 14295916693)) (lf 3260681)) (node (node (lf 85232590957988797898440714) (lf 125353386082394) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 104466155454618) (lf 126458065109076) (lf 104466155454618) (lf 104466155454618)) (node (lf 16913170636) (lf 5903651740395191353366) (lf 16913170636) (lf 16913170636)) (lf 3178809))) (node (node (node (lf 1335435) (lf 3482023) (lf 1335435) (lf 1335435)) (node (lf 127005875298467) (lf 1135007169977434142) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489772093574) (lf 828743701940862996) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194637) (lf 6789194540624220913696) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000834017453136398098436) (lf 139646903238686) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 105015105872015) (lf 139649520484396) (lf 105015105872015) (lf 105015105872015)) (node (lf 101553310987325458780586000) (lf 7969822179145682452492) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 66528440164409)) (node (node (lf 83418980732527781374738436) (lf 15436128358) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 93696104703966975552176150) (lf 112162668904506) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441649815) (lf 6493947549655459119124) (lf 119311441649815) (lf 119311441649815)) (lf 3277077)) (node (node (lf 33537050976269) (lf 102258473943068) (lf 33537050976269) (lf 33537050976269)) (node (lf 103916332548268) (lf 16643981402) (lf 103916332548268) (lf 103916332548268)) (node (lf 1843417) (lf 7231844335302459260950) (lf 1843417) (lf 1843417)) (lf 3178821))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (node (lf 11342766245) (lf 16912449566) (lf 11342766245) (lf 11342766245)) (node (lf 14027399365) (lf 5682263784414951669772) (lf 14027399365) (lf 14027399365)) (node (lf 2089135) (lf 7231979448788838760480) (lf 2089135) (lf 2089135))) (node (node (lf 113811198713999) (lf 954858787440328750) (lf 113811198713999) (lf 113811198713999)) (node (lf 1080961229026295952) (lf 123156980039726) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132506252353737) (lf 5682272792713718054926) (lf 132506252353737) (lf 132506252353737)) (lf 2072701)) (node (node (lf 118209782161559) (lf 927853682350473292) (lf 118209782161559) (lf 118209782161559)) (node (lf 66524279119913) (lf 8265105217603160948794) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709622509781) (lf 7674566191972782178324) (lf 123709622509781) (lf 123709622509781)) (lf 3522847)) (node (node (lf 10551816850933027127310) (lf 1008908577555300380) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 11732696719070564040734) (lf 139653412798566) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15571132612) (lf 6789122479731647971354) (lf 15571132612) (lf 15571132612)) (lf 3457359))) (node (node (node (lf 1106053) (lf 95666571690012) (lf 1106053) (lf 1106053)) (node (lf 59926672416781) (lf 963886874261880862) (lf 59926672416781) (lf 59926672416781)) (node (lf 12248998395249496195084) (lf 5903651734897633214476) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 958515) (lf 8560172045895129923620) (lf 958515) (lf 958515))) (node (node (lf 5436088337) (lf 1144013270459334708) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 113261777895476) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 7305604285601620901902) (lf 14295916691) (lf 14295916691)) (lf 8121098337)) (node (node (lf 5973155865) (lf 954876379626373198) (lf 5973155865) (lf 5973155865)) (node (lf 1116994424494424216) (lf 138552156323916) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 9150593986187843240088) (lf 8560081965106489327636) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3440941)) (node (node (lf 1335331) (lf 1008918473160097820) (lf 1335331) (lf 1335331)) (node (lf 115462010077379) (lf 1144026463994593356) (lf 115462010077379) (lf 115462010077379)) (node (lf 66527500755045) (lf 7969786158045244817434) (lf 66527500755045) (lf 66527500755045)) (lf 3211609)))) (node (node (node (node (lf 548875) (lf 3424615) (lf 548875) (lf 548875)) (node (lf 6641602578041397330052) (lf 11543085086) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 9150666047623862812768) (lf 1630279) (lf 1630279)) (node (lf 9150634525732254580904) (lf 6493992592248802672672) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 9597722763) (lf 95666571690014) (lf 9597722763) (lf 9597722763)) (node (lf 34637904994319) (lf 8264979109117012951084) (lf 34637904994319) (lf 34637904994319)) (node (lf 1695943) (lf 6936714439023520940044) (lf 1695943) (lf 1695943)) (node (lf 8523817079) (lf 7969849220534656024624) (lf 8523817079) (lf 8523817079))) (node (node (lf 14161191059) (lf 14362386518) (lf 14161191059) (lf 14161191059)) (node (lf 846777897163571348) (lf 113261912113206) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14295802005) (lf 7674638246268285353998) (lf 14295802005) (lf 14295802005)) (lf 3195149)) (node (node (lf 12483518602) (lf 136348368306266) (lf 12483518602) (lf 12483518602)) (node (lf 68723570860085) (lf 139652204838996) (lf 68723570860085) (lf 68723570860085)) (node (lf 17114521807) (lf 6936669408524805292054) (lf 17114521807) (lf 17114521807)) (lf 3309881))) (node (node (node (lf 1597603) (lf 3473779) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1135009369000722462) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286983) (lf 846773495223779376) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 7305703374689027883040) (lf 7315693613) (lf 7315693613))) (node (node (lf 774698310208405636) (lf 11543085061) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695688749) (lf 9298167914032467279916) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553901350691461164236816) (lf 8560145011103226118156) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 66527500640313)) (node (node (lf 954846693886673028) (lf 16107044871) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105015777091751) (lf 12482986042) (lf 105015777091751) (lf 105015777091751)) (node (lf 972895731106496662) (lf 7231817312605183361044) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211543)) (node (node (lf 10478020867438799912972) (lf 138546786844700) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 138551150149804) (lf 126458870415456) (lf 138551150149804) (lf 138551150149804)) (node (lf 15101272225) (lf 8560009908611962896406) (lf 15101272225) (lf 15101272225)) (lf 3342661))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (node (lf 12416524453) (lf 112156226453534) (lf 12416524453) (lf 12416524453)) (node (lf 15638077641) (lf 6493920523659648335884) (lf 15638077641) (lf 15638077641)) (node (lf 7584161873) (lf 8560145022098342395936) (lf 7584161873) (lf 7584161873))) (node (node (lf 7600842263877932630150) (lf 1144009971790233646) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959857203) (lf 136351119769646) (lf 3959857203) (lf 3959857203)) (node (lf 8855378520966094717072) (lf 7010438366023221690382) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 8523800639)) (node (node (lf 963870386017198214) (lf 963882479369502796) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11511308765289616048152) (lf 1080966172667232314) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930391) (lf 6936714443421567451156) (lf 136904298930391) (lf 136904298930391)) (lf 3277089)) (node (node (lf 53328528793629) (lf 13825064988) (lf 53328528793629) (lf 53328528793629)) (node (lf 105015844192430) (lf 138555109113976) (lf 105015844192430) (lf 105015844192430)) (node (lf 1892455) (lf 7305631313796454940698) (lf 1892455) (lf 1892455)) (lf 3244369))) (node (node (node (lf 1646727) (lf 102258473926661) (lf 1646727) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 1144031961552699422) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027432133) (lf 6936669403027247153164) (lf 14027432133) (lf 14027432133)) (node (lf 811091) (lf 8560081975002093977638) (lf 811091) (lf 811091))) (node (node (lf 11879456911) (lf 12483338298) (lf 11879456911) (lf 11879456911)) (node (lf 29140480991253) (lf 123157382692916) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 6125039686479826386958) (lf 1744981) (lf 1744981)) (lf 3162371)) (node (node (lf 14563877015) (lf 116557292978260) (lf 14563877015) (lf 14563877015)) (node (lf 94905178124558541550665754) (lf 13825163342) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1558312547387064394) (lf 7674692292762348781588) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3440943)) (node (node (lf 11208532131) (lf 1135020364117164060) (lf 11208532131) (lf 11208532131)) (node (lf 55531042021443) (lf 8855392031758801862734) (lf 55531042021443) (lf 55531042021443)) (node (lf 108807751488355205353373736) (lf 7674674281662374150170) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3342681)))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 918833285130780702) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 9372063007504822370404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 7674584212968361459744) (lf 893003) (lf 893003))) (node (node (lf 1155085) (lf 1105950) (lf 1155085) (lf 1155085)) (node (lf 11142112670088899674126) (lf 117659287601196) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 1712209) (lf 6789194529629104635916) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 7969930289725995352120) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 737287) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 12618104419557713788998) (lf 5682272796012252938260) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 3326221)) (node (node (lf 18143888236557) (lf 1080987064797626464) (lf 18143888236557) (lf 18143888236557)) (node (lf 33538661785629) (lf 131955757547606) (lf 33538661785629) (lf 33538661785629)) (node (lf 17047486670) (lf 7674539171474529533974) (lf 17047486670) (lf 17047486670)) (lf 3440955))) (node (node (node (lf 303109) (lf 3449251) (lf 303109) (lf 303109)) (node (lf 3825541159) (lf 14227767326) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 5460875833932270125068) (lf 7047028805) (lf 7047028805)) (node (lf 1974503) (lf 6936804522011184791584) (lf 1974503) (lf 1974503))) (node (node (lf 918828891648401540) (lf 963864887183458348) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524526737) (lf 8855256906177794457646) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912858316945) (lf 5682263785514463297550) (lf 114912858316945) (lf 114912858316945)) (lf 16712007864)) (node (node (lf 1237015) (lf 16644104312) (lf 1237015) (lf 1237015)) (node (lf 855785096552530086) (lf 131953878499386) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 48934106603545) (lf 8559982885914686996500) (lf 48934106603545) (lf 48934106603545)) (lf 3326231)) (node (node (lf 18144022421519) (lf 819750793317302300) (lf 18144022421519) (lf 18144022421519)) (node (lf 69823216705591) (lf 139653010145376) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 8560081966206000955414) (lf 827491) (lf 827491)) (lf 3342663))) (node (node (node (lf 335877) (lf 3539327) (lf 335877) (lf 335877)) (node (lf 15637881001) (lf 1117004865827602462) (lf 15637881001) (lf 15637881001)) (node (lf 5167996995) (lf 7231790286609372577804) (lf 5167996995) (lf 5167996995)) (node (lf 13577312604388730732592) (lf 8560226086891635212320) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1140973581) (lf 12080701492) (lf 1140973581) (lf 1140973581)) (node (lf 3959840787) (lf 9298086850338686091310) (lf 3959840787) (lf 3959840787)) (node (lf 1728595) (lf 8559964868217642598414) (lf 1728595) (lf 1728595)) (lf 8523849841)) (node (node (lf 2214797335) (lf 1026932874152804428) (lf 2214797335) (lf 2214797335)) (node (lf 136901614297241) (lf 116561923440716) (lf 136901614297241) (lf 136901614297241)) (node (lf 136904298930389) (lf 7010510426915794632724) (lf 136904298930389) (lf 136904298930389)) (lf 3260709)) (node (node (lf 10625756950164884619280) (lf 15033171996) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 139650796011694) (lf 8855365009061525962828) (lf 139650796011694) (lf 139650796011694)) (node (lf 13208400238163494748198) (lf 7010501423015074758682) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424597))) (node (node (node (lf 1646725) (lf 112159112134684) (lf 1646725) (lf 1646725)) (node (lf 97318390243469) (lf 139646433181726) (lf 97318390243469) (lf 97318390243469)) (node (lf 114362968211596) (lf 7969687071156861091852) (lf 114362968211596) (lf 114362968211596)) (node (lf 1728691) (lf 8560118003799113007142) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 1080966172666970117) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025196665124454420) (lf 136351522422836) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327403610133) (lf 7231844330904412749838) (lf 64327403610133) (lf 64327403610133)) (lf 3293443)) (node (node (lf 12416458905) (lf 1035944471588290644) (lf 12416458905) (lf 12416458905)) (node (lf 105016045559987) (lf 131955220676686) (lf 105016045559987) (lf 105016045559987)) (node (lf 12765696388194831515674) (lf 7674701299961603538964) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260721)) (node (node (lf 1351717) (lf 138546787336220) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 9298239990318203011150) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132506789404841) (lf 7674692296060883664922) (lf 132506789404841) (lf 132506789404841)) (lf 3473755)))) (node (node (node (node (lf 1138823) (lf 3506539) (lf 1138823) (lf 1138823)) (node (lf 88858040197222780681601030) (lf 1080962874132037662) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127007486173379) (lf 9372081032898448162936) (lf 127007486173379) (lf 127007486173379)) (node (lf 614443) (lf 7010510433512864399392) (lf 614443) (lf 614443))) (node (node (lf 42334217805837) (lf 125353386082334) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318524477583) (lf 126455380754476) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750412361) (lf 7674638245168773726220) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 8560262135479863541828) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004497941) (lf 15033171975) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339772698647) (lf 138550679928886) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 7674521155976508391444) (lf 119311441748167) (lf 119311441748167)) (lf 3293455)) (node (node (lf 33537051025421) (lf 1144046255808168048) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399665325) (lf 15033172058) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332287299617) (lf 6493974572352735019030) (lf 53332287299617) (lf 53332287299617)) (lf 3309887))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (node (lf 7046766629) (lf 15301640222) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 6493893502061884063756) (lf 13490512069) (lf 13490512069)) (node (lf 2089191) (lf 7010609512704666730528) (lf 2089191) (lf 2089191))) (node (node (lf 81604190059559036492267526) (lf 1116987274514333740) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 797232803100295312) (lf 113261375242286) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 132505178579145) (lf 6936642382528994508814) (lf 132505178579145) (lf 132505178579145)) (lf 1024123)) (node (node (lf 84023517438318590189256710) (lf 17046683653) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 855784546461073558) (lf 7822338323837052616762) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 103972048137830297584173080) (lf 6789122476433113088020) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (lf 3490077)) (node (node (lf 34636696870935) (lf 837769590141796380) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638307647519) (lf 139653278580836) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076773038304280644) (lf 8560226081394077073430) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490125))) (node (node (node (lf 335897) (lf 3342721) (lf 335897) (lf 335897)) (node (lf 1417261) (lf 1008919572671741982) (lf 1417261) (lf 1417261)) (node (lf 6107521035) (lf 5682272791614206427148) (lf 6107521035) (lf 6107521035)) (node (lf 132506722107568) (lf 7231916400593078714404) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 2214731789) (lf 1008905281503756340) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 5839151171) (lf 6789095451536813932558) (lf 5839151171) (lf 5839151171)) (lf 8523751521)) (node (node (lf 3825410069) (lf 1080976069681348684) (lf 3825410069) (lf 3825410069)) (node (lf 1116994424628740264) (lf 125358016593996) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 136904298930377) (lf 7010555462912068419604) (lf 136904298930377) (lf 136904298930377)) (lf 3227943)) (node (node (lf 15033704600) (lf 16643981340) (lf 15033704600) (lf 15033704600)) (node (lf 97322144410151951708749891) (lf 9371900864724097204300) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15503777959) (lf 6789194537325686030362) (lf 15503777959) (lf 15503777959)) (lf 3424599))) (node (node (node (lf 1384601) (lf 117656670355484) (lf 1384601) (lf 1384601)) (node (lf 96768634421388) (lf 1135039055815114782) (lf 96768634421388) (lf 96768634421388)) (node (lf 1504246261309063182) (lf 6493974566855176880140) (lf 1504246261309063182) (lf 1504246261309063182)) (node (lf 8121131093) (lf 7969822198936891752496) (lf 8121131093) (lf 8121131093))) (node (node (lf 7674638256168252850316) (lf 13691297868) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740181) (lf 9150503893848021368884) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564368595) (lf 8560009904213916385294) (lf 14564368595) (lf 14564368595)) (lf 3383707)) (node (node (lf 32437673631771) (lf 1144030862645379156) (lf 32437673631771) (lf 32437673631771)) (node (lf 104466222637234) (lf 117661971955796) (lf 104466222637234) (lf 104466222637234)) (node (lf 16980287693) (lf 8560172037099036901396) (lf 16980287693) (lf 16980287693)) (lf 3473717)) (node (node (lf 55528894308389) (lf 1035953265466703900) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111747289283) (lf 8855446078252865290324) (lf 117111747289283) (lf 117111747289283)) (node (lf 132506789388489) (lf 7674701303260138422298) (lf 132506789388489) (lf 132506789388489)) (lf 3408225))))) (node (node (node (node (node (lf 548871) (lf 3457381) (lf 548871) (lf 548871)) (node (lf 88255274414894044227608580) (lf 1135043453861691420) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8412670170696942895236) (lf 9298239994716249522262) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9150666052579048063176) (lf 7969930273233320935450) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1006739467) (lf 131950321729564) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349391) (lf 100067101294636) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712335) (lf 7969714092754625363980) (lf 1712335) (lf 1712335)) (node (lf 7852564565) (lf 7674692308155511570480) (lf 7852564565) (lf 7852564565))) (node (node (lf 10134659219) (lf 14228168788) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447573) (lf 8264979114614571089974) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564368581) (lf 7305658328797149446158) (lf 14564368581) (lf 14564368581)) (lf 3293449)) (node (node (lf 102264984453258) (lf 126452763508826) (lf 102264984453258) (lf 102264984453258)) (node (lf 1548349) (lf 131955623329876) (lf 1548349) (lf 1548349)) (node (lf 15101255887) (lf 6125012669280108625942) (lf 15101255887) (lf 15101255887)) (lf 3211577))) (node (node (node (lf 1597579) (lf 3359091) (lf 1597579) (lf 1597579)) (node (lf 6715398561535624495238) (lf 12482723870) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1646665) (lf 792718203456716826) (lf 1646665) (lf 1646665)) (node (lf 7584194605) (lf 6936768493214165762080) (lf 7584194605) (lf 7584194605))) (node (node (lf 112709673787531) (lf 139646432690183) (lf 112709673787531) (lf 112709673787531)) (node (lf 11745419407) (lf 7822338316140471222316) (lf 11745419407) (lf 11745419407)) (node (lf 101553901283135817486237712) (lf 7969840193544191967244) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 8121032793)) (node (node (lf 83418980840614172431630340) (lf 15436144742) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091763) (lf 113262180548666) (lf 105015777091763) (lf 105015777091763)) (node (lf 14430134471) (lf 6789095454835348815892) (lf 14430134471) (lf 14430134471)) (lf 3293461)) (node (node (lf 10478020867438799962132) (lf 245788) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1135011022429913260) (lf 16912449626) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1843409) (lf 7305631311597431685142) (lf 1843409) (lf 1843409)) (lf 3195205))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (node (lf 12416524455) (lf 17046683678) (lf 12416524455) (lf 12416524455)) (node (lf 14564270277) (lf 5903624713299868942348) (lf 14564270277) (lf 14564270277)) (node (lf 1695919) (lf 7305766425083811184672) (lf 1695919) (lf 1695919))) (node (node (lf 113811198697611) (lf 95666437832750) (lf 113811198697611) (lf 113811198697611)) (node (lf 1080961228892078224) (lf 125356003328046) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132506252353681) (lf 5903633721598635327502) (lf 132506252353681) (lf 132506252353681)) (lf 14020088513050675347516)) (node (node (lf 118209782145171) (lf 927853682484691020) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511025036863824265240) (lf 8855401027962940342330) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 119311441764553) (lf 7969714097152671875092) (lf 119311441764553) (lf 119311441764553)) (lf 3178785)) (node (node (lf 10551816850382935736334) (lf 1135009369000722460) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 105015911309487) (lf 136355548954736) (lf 105015911309487) (lf 105015911309487)) (node (lf 15571132580) (lf 6936696432321592819738) (lf 15571132580) (lf 15571132580)) (lf 3490127))) (node (node (node (lf 1187975) (lf 98959536390149) (lf 1187975) (lf 1187975)) (node (lf 59926403915789) (lf 1008922871206674462) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124497688531386380) (lf 6125012663782550487052) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974947) (lf 7969930278730879074340) (lf 974947) (lf 974947))) (node (node (lf 5436219409) (lf 12214902838) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 116560312827956) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 7674539167076483022862) (lf 14430134467) (lf 14430134467)) (lf 1729451534465302640)) (node (node (lf 10268893333) (lf 113258623877198) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 139651667968076) (lf 1531963) (lf 1531963)) (node (lf 9150562459341049888920) (lf 7010591491709087449108) (lf 9150562459341049888920) (lf 9150562459341049888920)) (lf 3457325)) (node (node (lf 2617548835) (lf 1144026463994478620) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 9298276018015710412876) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 8560081968405024210970) (lf 66528037642343) (lf 66528037642343)) (lf 3227993)))) (node (node (node (node (lf 286739) (lf 3457383) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 11677319198) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 47834058006599) (lf 9298240000213807661152) (lf 47834058006599) (lf 47834058006599)) (node (lf 9150666052579047833768) (lf 6936714450018637217824) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10403029131) (lf 98965106622494) (lf 10403029131) (lf 10403029131)) (node (lf 25841409253391) (lf 112161729380396) (lf 25841409253391) (lf 25841409253391)) (node (lf 13893165199) (lf 7010501415318493364236) (lf 13893165199) (lf 13893165199)) (node (lf 8121147495) (lf 7674728336952530599984) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403111059) (lf 14362402902) (lf 10403111059) (lf 10403111059)) (node (lf 828761849185206420) (lf 116560447045686) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 972894631594852500) (lf 6936804512115580141582) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244301)) (node (node (lf 102264984453258) (lf 139646903238746) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064438813) (lf 14362034262) (lf 33539064438813) (lf 33539064438813)) (node (lf 139653010866382) (lf 7010456384819777716246) (lf 139653010866382) (lf 139653010866382)) (lf 3326265))) (node (node (node (lf 7158066364012550996100) (lf 3506547) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1144016568389681182) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 846777891659677752) (lf 7047028807) (lf 7047028807)) (node (lf 8389501005) (lf 7674638256163890004000) (lf 8389501005) (lf 8389501005))) (node (node (lf 918813498284261508) (lf 11543814188) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 9372062976718496792620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912858317001) (lf 7969930265536739541004) (lf 114912858317001) (lf 114912858317001)) (lf 113643491687329514818043960)) (node (node (lf 7822230218758660702340) (lf 16107233392) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091735) (lf 123157785346106) (lf 105015777091735) (lf 105015777091735)) (node (lf 1777753) (lf 7305604288900155785236) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 18144022454295) (lf 139646432690204) (lf 18144022454295) (lf 18144022454295)) (node (lf 1564735) (lf 131956428636256) (lf 1564735) (lf 1564735)) (node (lf 15101272273) (lf 6936768487716607623190) (lf 15101272273) (lf 15101272273)) (lf 3162439))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 1008918473160097822) (lf 15637749925) (lf 15637749925)) (node (lf 15638143177) (lf 6789068428839538032652) (lf 15638143177) (lf 15638143177)) (node (lf 7584161841) (lf 7674737335355692335136) (lf 7584161841) (lf 7584161841))) (node (node (lf 927837190414786694) (lf 837768490630152197) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 3557187603) (lf 138550143057966) (lf 3557187603) (lf 3557187603)) (node (lf 8855446076609906966672) (lf 7231799294908138962958) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1720444884832141374)) (node (node (lf 963870385950048390) (lf 112159112249420) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974297) (lf 1135009369000984634) (lf 101717107974297) (lf 101717107974297)) (node (lf 123709622509721) (lf 7010501419716539875348) (lf 123709622509721) (lf 123709622509721)) (lf 3178789)) (node (node (lf 10625473221738958618640) (lf 14227767324) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1144019321196298414) (lf 139654620758136) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 57731273252903) (lf 7674566195271317061658) (lf 57731273252903) (lf 57731273252903)) (lf 3260753))) (node (node (node (lf 1187973) (lf 229381) (lf 1187973) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 123151745499166) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724033677) (lf 7010456379322219577356) (lf 114912724033677) (lf 114912724033677)) (node (lf 811059) (lf 6936804525309719674918) (lf 811059) (lf 811059))) (node (node (lf 14026940559) (lf 12483354682) (lf 14026940559) (lf 14026940559)) (node (lf 31339638464533) (lf 125356405981236) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972369429) (lf 6493974567954688507918) (lf 48933972369429) (lf 48933972369429)) (lf 3195139)) (node (node (lf 10805780629) (lf 1008922873689800788) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124558541550600218) (lf 123159127523406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1558312547387064346) (lf 7969840197942238478356) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3457327)) (node (node (lf 12013838499) (lf 1008922871206674460) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 9298113889528636407886) (lf 46734412161093) (lf 46734412161093)) (node (lf 132506789404901) (lf 7969822186842263846938) (lf 132506789404901) (lf 132506789404901)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 927840484519739422) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821732469624815622) (lf 9298240003512342544486) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 7969732118148251156512) (lf 892971) (lf 892971))) (node (node (lf 42333143932939) (lf 112159246352414) (lf 42333143932939) (lf 42333143932939)) (node (lf 11142112670088899641358) (lf 11543461932) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 53331750412365) (lf 6936768482219049484300) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800663) (lf 7969930293024530235454) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161240211) (lf 1106010) (lf 14161240211) (lf 14161240211)) (node (lf 31339772796951) (lf 126456051843126) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104419557713788950) (lf 5903633724897170210836) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3162383)) (node (node (lf 33537319477275) (lf 1035953267681312868) (lf 33537319477275) (lf 33537319477275)) (node (lf 68723570810925) (lf 136353804124246) (lf 68723570810925) (lf 68723570810925)) (node (lf 17047404750) (lf 7969687076654419230742) (lf 17047404750) (lf 17047404750)) (lf 3473723))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (node (lf 7046766631) (lf 14362001438) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 5682236762817187397644) (lf 5973352521) (lf 5973352521)) (node (lf 2089201) (lf 7010591498306157215776) (lf 2089201) (lf 2089201))) (node (node (lf 1171471) (lf 94566926204972) (lf 1171471) (lf 1171471)) (node (lf 132503030849709) (lf 102266258800686) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085573265) (lf 5903624714399380570126) (lf 123709085573265) (lf 123709085573265)) (lf 16711876792)) (node (node (lf 47830836387863) (lf 16912449541) (lf 47830836387863) (lf 47830836387863)) (node (lf 855785096552530070) (lf 136351925076026) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 66526963769431) (lf 6051252713483388846100) (lf 66526963769431) (lf 66526963769431)) (lf 3162395)) (node (node (lf 34636831121431) (lf 11677319196) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638576082975) (lf 126459138850916) (lf 34638576082975) (lf 34638576082975)) (node (lf 843875) (lf 7010609507207108591638) (lf 843875) (lf 843875)) (lf 3375437))) (node (node (node (lf 598021) (lf 3211649) (lf 598021) (lf 598021)) (node (lf 3154485291) (lf 1135019264605519902) (lf 3154485291) (lf 3154485291)) (node (lf 6107537483) (lf 7674512144379207122956) (lf 6107537483) (lf 6107537483)) (node (lf 16175145169) (lf 7010510435711887654948) (lf 16175145169) (lf 16175145169))) (node (node (lf 2214731791) (lf 918833288956182580) (lf 2214731791) (lf 2214731791)) (node (lf 12282405043) (lf 8855392014166615818286) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 5903651735997144842254) (lf 5839167571) (lf 5839167571)) (lf 8523849825)) (node (node (lf 3825410071) (lf 1026932874287022156) (lf 3825410071) (lf 3825410071)) (node (lf 136901614280873) (lf 117661435084876) (lf 136901614280873) (lf 136901614280873)) (node (lf 123709622493337) (lf 7674593213570546450452) (lf 123709622493337) (lf 123709622493337)) (lf 3309861)) (node (node (lf 10625756950164750401552) (lf 15301640220) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1144019321196298414) (lf 9298086866831360507980) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15638257863) (lf 6789149501329412243482) (lf 15638257863) (lf 15638257863)) (lf 3473749))) (node (node (node (lf 1253521) (lf 113258757996572) (lf 1253521) (lf 1253521)) (node (lf 103915728511117) (lf 1080987063388209182) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 8559982881516640485388) (lf 1695823) (lf 1695823)) (node (lf 1720498) (lf 7231979452087373643814) (lf 1720498) (lf 1720498))) (node (node (lf 11879587985) (lf 1116994971229945914) (lf 11879587985) (lf 11879587985)) (node (lf 93091568025198314593222676) (lf 138550545711156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544308436063486623812) (lf 7305631307199385174030) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3416479)) (node (node (lf 14563942553) (lf 1080980467727859796) (lf 14563942553) (lf 14563942553)) (node (lf 105016045559963) (lf 136353267253326) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101239501) (lf 8560145015501272629268) (lf 15101239501) (lf 15101239501)) (lf 3309873)) (node (node (lf 29140078338083) (lf 139646433181724) (lf 29140078338083) (lf 29140078338083)) (node (lf 97926681079912863791333380) (lf 9298276019115222040654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 7969840201240773361690) (lf 136904835915977) (lf 136904835915977)) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3539307) (lf 1204359) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 12214255646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 792710506875322380) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 13355992207900459745322) (lf 7674593220167616217120) (lf 13355992207900459745322) (lf 13355992207900459745322))) (node (node (lf 80999653353768227677749252) (lf 126450682544135) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015240155279) (lf 131952938975276) (lf 105015240155279) (lf 105015240155279)) (node (lf 62128917192783) (lf 8560081960708442816524) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986667575) (lf 8560226107782356140102) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 15033491552) (lf 46731190542357) (lf 46731190542357)) (node (lf 65424767508503) (lf 139650191573046) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 7969669061156398088212) (lf 119311441748119) (lf 119311441748119)) (lf 3178773)) (node (node (lf 18143888187405) (lf 1144050653720461432) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100906021045) (lf 15301640282) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510288929) (lf 6789122477532624715798) (lf 6510288929) (lf 6510288929)) (lf 3350935))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 3825606697) (lf 15435874334) (lf 3825606697) (lf 3825606697)) (node (lf 14027399367) (lf 7010402336126691033100) (lf 14027399367) (lf 14027399367)) (node (lf 1892559) (lf 7674692299359418548256) (lf 1892559) (lf 1892559))) (node (node (lf 81605370651179753903570950) (lf 11678031918) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 1080961229026328744) (lf 116559910174766) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 132506252353741) (lf 7010429358823966933006) (lf 132506252353741) (lf 132506252353741)) (lf 1040507)) (node (node (lf 84023517546404981246148614) (lf 17046741118) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 9150503897146556252218) (lf 1515577) (lf 1515577)) (node (lf 103972048106303450790821912) (lf 6936696429023057936404) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 3522845)) (node (node (lf 34636696870927) (lf 12214255644) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216672815) (lf 131956831289446) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280612) (lf 6051252716781923729434) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3539277))) (node (node (node (lf 598041) (lf 1105925) (lf 598041) (lf 598041)) (node (lf 24741897609229) (lf 1035941170838618142) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 5903633720499123699724) (lf 1679437) (lf 1679437)) (node (lf 974965) (lf 7674638258362913259556) (lf 974965) (lf 974965))) (node (node (lf 3288473613) (lf 1026919680013271092) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 102266661453876) (lf 12550856883) (lf 12550856883)) (node (lf 6107586627) (lf 6936669404126758780942) (lf 6107586627) (lf 6107586627)) (lf 8389599345)) (node (node (lf 5972893717) (lf 1117004866700378188) (lf 5972893717) (lf 5972893717)) (node (lf 1116994424628740248) (lf 126457528238156) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 136904298930329) (lf 7231916391796985692180) (lf 136904298930329) (lf 136904298930329)) (lf 3260711)) (node (node (lf 15033704592) (lf 16912449564) (lf 15033704592) (lf 15033704592)) (node (lf 13356277955) (lf 8855401037858544992332) (lf 13356277955) (lf 13356277955)) (node (lf 127558852591782) (lf 6936768489915630878746) (lf 127558852591782) (lf 127558852591782)) (lf 3473751))) (node (node (node (lf 1646745) (lf 9060433948) (lf 1646745) (lf 1646745)) (node (lf 103365905588364) (lf 1144046255204073502) (lf 103365905588364) (lf 103365905588364)) (node (lf 1504245711217672206) (lf 6789122472035066576908) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 8121131061) (lf 8560118009296671146032) (lf 8121131061) (lf 8121131061))) (node (node (lf 1204243) (lf 13691314252) (lf 1204243) (lf 1204243)) (node (lf 103915996995749) (lf 954862083089530932) (lf 103915996995749) (lf 103915996995749)) (node (lf 119311307530437) (lf 6125057700878335901710) (lf 119311307530437) (lf 119311307530437)) (lf 3178761)) (node (node (lf 50029859676187) (lf 117656670388310) (lf 50029859676187) (lf 50029859676187)) (node (lf 855787295844221082) (lf 14227816532) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15034122444) (lf 7674737328758622568468) (lf 15034122444) (lf 15034122444)) (lf 3506485)) (node (node (lf 55528894341157) (lf 1117018059967332380) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907840344261) (lf 9371954912317672259668) (lf 125907840344261) (lf 125907840344261)) (node (lf 136904835899593) (lf 7969849208440028119066) (lf 136904835899593) (lf 136904835899593)) (lf 3490145))))) (node (node (node (node (node (lf 155659) (lf 3506533) (lf 155659) (lf 155659)) (node (lf 125905692598437) (lf 1144050653250650140) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 9298276023513268551766) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9150666052579048063144) (lf 8560226083593100328986) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812045835) (lf 136348368306204) (lf 1812045835) (lf 1812045835)) (node (lf 34637904994343) (lf 8264961094718503436332) (lf 34637904994343) (lf 34637904994343)) (node (lf 14027448463) (lf 8560009903114404757516) (lf 14027448463) (lf 14027448463)) (node (lf 7852564533) (lf 7969840213335401267248) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403094675) (lf 14227767303) (lf 10403094675) (lf 10403094675)) (node (lf 103915996881045) (lf 9297996782744185028662) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368533) (lf 6936768483318561112078) (lf 14564368533) (lf 14564368533)) (lf 3326217)) (node (node (lf 10403070090) (lf 126452897726554) (lf 10403070090) (lf 10403070090)) (node (lf 33539064504365) (lf 136353669906516) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114603735) (lf 6493947550754970746902) (lf 17114603735) (lf 17114603735)) (lf 3227961))) (node (node (node (lf 1335443) (lf 3391859) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 954865381221548062) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 4899528773) (lf 936833391532834842) (lf 4899528773) (lf 4899528773)) (node (lf 8389501029) (lf 7010555469509138186272) (lf 8389501029) (lf 8389501029))) (node (node (lf 112711552835723) (lf 139647037456414) (lf 112711552835723) (lf 112711552835723)) (node (lf 855780697969049742) (lf 9150503889449974857772) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 101553901350691461298487312) (lf 7231979437793722482700) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 8121032761)) (node (node (lf 83418980840616371656237060) (lf 16107044869) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 101717107957927) (lf 116560715481146) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134423) (lf 6936669407425293664276) (lf 14430134423) (lf 14430134423)) (lf 3326229)) (node (node (lf 10478020867438799962124) (lf 123151745007644) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 138551150198964) (lf 17046683738) (lf 138551150198964) (lf 138551150198964)) (node (lf 1843361) (lf 7674566193072293806102) (lf 1843361) (lf 1843361)) (lf 3227973))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (node (lf 15637749927) (lf 927853678659469342) (lf 15637749927) (lf 15637749927)) (node (lf 15638012101) (lf 6051198665889813790732) (lf 15638012101) (lf 15638012101)) (node (lf 1974385) (lf 7674701306558673305632) (lf 1974385) (lf 1974385))) (node (node (lf 783705509597364358) (lf 1080959577006932014) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1466419) (lf 126455514972206) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966728) (lf 6124994650483552600078) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2072764)) (node (node (lf 819738705199775878) (lf 954875280114745420) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94300641405253634983526424) (lf 9298122885732774887482) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 136903762043093) (lf 8560009907512451268628) (lf 136903762043093) (lf 136903762043093)) (lf 3211553)) (node (node (lf 18144022470681) (lf 1144016568389681180) (lf 18144022470681) (lf 18144022470681)) (node (lf 140200551866551) (lf 138554572243056) (lf 140200551866551) (lf 140200551866551)) (node (lf 127558718357668) (lf 7010483408616565243930) (lf 127558718357668) (lf 127558718357668)) (lf 3178833))) (node (node (node (lf 1253511) (lf 98964972404764) (lf 1253511) (lf 1253511)) (node (lf 90671650296583557193433100) (lf 1080981565829988382) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124496039062568972) (lf 6493947545257412608012) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974931) (lf 6789194543922755797030) (lf 974931) (lf 974931))) (node (node (lf 9731956877) (lf 918834388602028086) (lf 9731956877) (lf 9731956877)) (node (lf 6863008549520194945170) (lf 117659824472116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14430134419) (lf 7969687072256372719630) (lf 14430134419) (lf 14430134419)) (lf 1729451534465302624)) (node (node (lf 10805780631) (lf 1008919575289135182) (lf 10805780631) (lf 10805780631)) (node (lf 34638576115755) (lf 116562057658446) (lf 34638576115755) (lf 34638576115755)) (node (lf 9150593986187843141784) (lf 7969822183543728963604) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3506477)) (node (node (lf 2885984291) (lf 1008919572671741980) (lf 2885984291) (lf 2885984291)) (node (lf 42336097181763) (lf 9372062994310682837068) (lf 42336097181763) (lf 42336097181763)) (node (lf 66528037642341) (lf 6936804518712649908250) (lf 66528037642341) (lf 66528037642341)) (lf 3277145)))) (node (node (node (node (lf 548899) (lf 3506535) (lf 548899) (lf 548899)) (node (lf 8412526037914533249156) (lf 918829986595848222) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 9372026976508780085344) (lf 56630687948871) (lf 56630687948871)) (node (lf 9150666052578913616040) (lf 7010501426313609642016) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403045515) (lf 245765) (lf 10403045515) (lf 10403045515)) (node (lf 34637770711055) (lf 113261241024556) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893165199) (lf 7231862344203410636812) (lf 13893165199) (lf 13893165199)) (node (lf 8121147479) (lf 7969876242132420296752) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 737285) (lf 12013723795) (lf 12013723795)) (node (lf 846776247694688404) (lf 117659958689846) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1761367) (lf 7969849201842958352398) (lf 1761367) (lf 1761367)) (lf 3260685)) (node (node (lf 102264984453258) (lf 139647037456474) (lf 102264984453258) (lf 102264984453258)) (node (lf 68723570860077) (lf 123159664394326) (lf 68723570860077) (lf 68723570860077)) (node (lf 15034138830) (lf 7231817313704694988822) (lf 15034138830) (lf 15034138830)) (lf 3359035))) (node (node (node (lf 106501) (lf 3252619) (lf 106501) (lf 106501)) (node (lf 2751782949) (lf 13690830878) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 972878681226281016) (lf 5436416069) (lf 5436416069)) (node (lf 8389500973) (lf 7969786161343779700768) (lf 8389500973) (lf 8389500973))) (node (node (lf 7527046280383705464964) (lf 918828890909671468) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124826914795094032) (lf 98967723868206) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085573325) (lf 8560226075896518934540) (lf 123709085573325) (lf 123709085573325)) (lf 136904835801273)) (node (node (lf 954862087049461892) (lf 16643981317) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107859607) (lf 125356808634426) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287348821) (lf 7674539170375017906196) (lf 53332287348821) (lf 53332287348821)) (lf 3277079)) (node (node (lf 18144022454287) (lf 11543085084) (lf 18144022454287) (lf 18144022454287)) (node (lf 34638576148527) (lf 136354475212896) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272225) (lf 7010555464011580047382) (lf 15101272225) (lf 15101272225)) (lf 3211591))) (node (node (node (lf 1630343) (lf 3473791) (lf 1630343) (lf 1630343)) (node (lf 12416589993) (lf 1035940071326973982) (lf 12416589993) (lf 12416589993)) (node (lf 8560262142083443769540) (lf 6936642381429482881036) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454063665) (lf 7969885240535582031904) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 927837190347636870) (lf 12080021509) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 3959873587) (lf 139649654702126) (lf 3959873587) (lf 3959873587)) (node (lf 8855446076609906933904) (lf 7305586271203111387150) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 2089151)) (node (node (lf 1253401) (lf 112159246467148) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 9298167921729048674362) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762043081) (lf 7231862348601457147924) (lf 136903762043081) (lf 136903762043081)) (lf 3195173)) (node (node (lf 87046200935750735069642768) (lf 14362001436) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139650796044470) (lf 139654889193596) (lf 139650796044470) (lf 139650796044470)) (node (lf 13208400238713586335814) (lf 7969714100451206758426) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3342673))) (node (node (node (lf 1253509) (lf 1089564) (lf 1253509) (lf 1253509)) (node (lf 90673421238059478307602444) (lf 131948912263198) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027432077) (lf 7305604284502109274124) (lf 14027432077) (lf 14027432077)) (node (lf 679987) (lf 7010591501604692099110) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 918836583665713157) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 126455917625396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327403610181) (lf 6936696425724523053070) (lf 64327403610181) (lf 64327403610181)) (lf 3227907)) (node (node (lf 12416393365) (lf 1026937272199315540) (lf 12416393365) (lf 12416393365)) (node (lf 94905178115550791936065562) (lf 125358150811726) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1558312547386998810) (lf 8560136008302017871892) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3211569)) (node (node (lf 12013854883) (lf 1144031961552699420) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 8486466157483194499150) (lf 55530505183301) (lf 55530505183301)) (node (lf 136904835916005) (lf 7010609509406131847194) (lf 136904835916005) (lf 136904835916005)) (lf 3391835)))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 963869282075574302) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768226848774) (lf 9298276032309361573990) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 811083) (lf 6494001599448057430048) (lf 811083) (lf 811083))) (node (node (lf 24740957921293) (lf 116557292929054) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142112669538808283150) (lf 123156845821996) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 62127843434573) (lf 7010555458514021908492) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800631) (lf 7969930296323065118788) (lf 8523800631) (lf 8523800631))) (node (node (lf 1220629) (lf 15033171973) (lf 1220629) (lf 1220629)) (node (lf 34638441930791) (lf 131953610063926) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419007622332438) (lf 6789077440436839301140) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3244303)) (node (node (lf 15944730714125) (lf 1144039658738401380) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 138552827412566) (lf 68723570810909) (lf 68723570810909)) (node (lf 1843297) (lf 8559982887014198624278) (lf 1843297) (lf 1843297)) (lf 3506491))) (node (node (node (lf 1155205) (lf 3219847) (lf 1155205) (lf 1155205)) (node (lf 3288670245) (lf 737310) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 5903597691702104670220) (lf 7047094345) (lf 7047094345)) (node (lf 1974479) (lf 7674674284960909033504) (lf 1974479) (lf 1974479))) (node (node (lf 43432789811215) (lf 1008900883457245228) (lf 43432789811215) (lf 43432789811215)) (node (lf 132503030833321) (lf 8855274920576303972398) (lf 132503030833321) (lf 132503030833321)) (node (lf 132505178595473) (lf 6124985643284297842702) (lf 132505178595473) (lf 132505178595473)) (lf 136904768684216)) (node (node (lf 47832447049751) (lf 16912523388) (lf 47832447049751) (lf 47832447049751)) (node (lf 828762948696850582) (lf 138550948364346) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 66526963769429) (lf 6125039689778361270292) (lf 66526963769429) (lf 66526963769429)) (lf 3375389)) (node (node (lf 34636831121423) (lf 12080021532) (lf 34636831121423) (lf 34636831121423)) (node (lf 69823216705583) (lf 131956697071716) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 7674701301061115166742) (lf 1876069) (lf 1876069)) (lf 3440973))) (node (node (node (lf 335889) (lf 3277185) (lf 335889) (lf 335889)) (node (lf 3959791659) (lf 963883575726948382) (lf 3959791659) (lf 3959791659)) (node (lf 6107553867) (lf 7969660049559096819724) (lf 6107553867) (lf 6107553867)) (node (lf 16175145137) (lf 6789194542823244169252) (lf 16175145137) (lf 16175145137))) (node (node (lf 3288473615) (lf 954862085975212084) (lf 3288473615) (lf 3288473615)) (node (lf 12550840499) (lf 8855473078959908634670) (lf 12550840499) (lf 12550840499)) (node (lf 6107603027) (lf 6125012664882062114830) (lf 6107603027) (lf 6107603027)) (lf 8523817073)) (node (node (lf 5972893719) (lf 1035940073407561804) (lf 5972893719) (lf 5972893719)) (node (lf 136901614280857) (lf 13690945612) (lf 136901614280857) (lf 136901614280857)) (node (lf 136903762026697) (lf 6789194534027151147028) (lf 136903762026697) (lf 136903762026697)) (lf 3162407)) (node (node (lf 10805772432) (lf 15435874332) (lf 10805772432) (lf 10805772432)) (node (lf 1597507) (lf 9371873843126332932172) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 7010510430214329516058) (lf 15638257831) (lf 15638257831)) (lf 3490133))) (node (node (node (lf 1384593) (lf 116557158711324) (lf 1384593) (lf 1384593)) (node (lf 103915460010125) (lf 1135030259721961502) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535523106831) (lf 6051252709085342334988) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389599349) (lf 7969849215037097885734) (lf 8389599349) (lf 8389599349))) (node (node (lf 14027071633) (lf 1144016568994218042) (lf 14027071633) (lf 14027071633)) (node (lf 103916265447603) (lf 139650057355316) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544308436063486623764) (lf 7674566188674247294990) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3449251)) (node (node (lf 14564139161) (lf 1117009264746889300) (lf 14564139161) (lf 14564139161)) (node (lf 103916399648923) (lf 138552290541646) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980386005) (lf 7674728321559367811092) (lf 16980386005) (lf 16980386005)) (lf 3375413)) (node (node (lf 55528357404707) (lf 1080987063388209180) (lf 55528357404707) (lf 55528357404707)) (node (lf 97926681115941660810297348) (lf 9298122900026426048596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915945) (lf 8560136011600552755226) (lf 136904835915945) (lf 136904835915945)) (lf 3539291)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 918834384642424862) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486430125394151096454) (lf 693635713119502356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584194661) (lf 7969741125347505913888) (lf 7584194661) (lf 7584194661))) (node (node (lf 81000833945388945089052676) (lf 126452897726494) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 136350985551916) (lf 12819243183) (lf 12819243183)) (node (lf 62128917192781) (lf 6936804511016068513804) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 8560262142076933308496) (lf 2039929) (lf 2039929))) (node (node (lf 46732801187861) (lf 15301640197) (lf 46732801187861) (lf 46732801187861)) (node (lf 93696104730989123407855654) (lf 7896134305132256542774) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564384967) (lf 5903651739295679725588) (lf 14564384967) (lf 14564384967)) (lf 3195157)) (node (node (lf 33537319477269) (lf 95660598870044) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100906021037) (lf 15435874394) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510223393) (lf 6936696430122569564182) (lf 6510223393) (lf 6510223393)) (lf 3547567))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (node (lf 7046832169) (lf 16107044894) (lf 7046832169) (lf 7046832169)) (node (lf 14564270279) (lf 7674485122781442850828) (lf 14564270279) (lf 14564270279)) (node (lf 1892527) (lf 7969840204539308245024) (lf 1892527) (lf 1892527))) (node (node (lf 81605370723237347941498886) (lf 11677319175) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 8855234388183685070992) (lf 117659421818926) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709085556881) (lf 7674512145478718750734) (lf 123709085556881) (lf 123709085556881)) (lf 1007707)) (node (node (lf 84023517546408279848181766) (lf 17046683655) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 31339772813353) (lf 7896134307331279798330) (lf 31339772813353) (lf 31339772813353)) (node (lf 103972048137830297584074776) (lf 7010483405318030360596) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3408159)) (node (node (lf 34636696838159) (lf 1144014369366392860) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216672799) (lf 136354877866086) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076771388835266596) (lf 6125039693076896153626) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3408207))) (node (node (node (lf 598057) (lf 94566925828124) (lf 598057) (lf 598057)) (node (lf 26941055082509) (lf 1080977167783411742) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 6124994649384040972300) (lf 44535388872717) (lf 44535388872717)) (node (lf 958563) (lf 8560081973902582349860) (lf 958563) (lf 958563))) (node (node (lf 5435957261) (lf 1080962875541815348) (lf 5435957261) (lf 5435957261)) (node (lf 12282388643) (lf 8264979113515059462196) (lf 12282388643) (lf 12282388643)) (node (lf 14430150867) (lf 7010456380421731205134) (lf 14430150867) (lf 14430150867)) (lf 8389599329)) (node (node (lf 3825475609) (lf 1144026464464650316) (lf 3825475609) (lf 3825475609)) (node (lf 9150418326558640242840) (lf 131955086458956) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 9150593986187843240136) (lf 7674638249566820237332) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3309863)) (node (node (lf 123156108083344) (lf 17046683676) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161584323) (lf 9371909871923351961676) (lf 14161584323) (lf 14161584323)) (node (lf 1908841) (lf 7010555466210603302938) (lf 1908841) (lf 1908841)) (lf 3490135))) (node (node (node (lf 1646761) (lf 123154228576284) (lf 1646761) (lf 1646761)) (node (lf 103365704188044) (lf 1135043453861691422) (lf 103365704188044) (lf 103365704188044)) (node (lf 14027448519) (lf 6936696424625011425292) (lf 14027448519) (lf 14027448519)) (node (lf 8389566565) (lf 7010609521500759752752) (lf 8389566565) (lf 8389566565))) (node (node (lf 1543675923) (lf 13825515598) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995733) (lf 9298122882434240004148) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307530389) (lf 7305649321597894688782) (lf 119311307530389) (lf 119311307530389)) (lf 3211529)) (node (node (lf 50031738724379) (lf 1080981567239487574) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466222637210) (lf 123159530176596) (lf 104466222637210) (lf 104466222637210)) (node (lf 16913268948) (lf 7969930269934786052116) (lf 16913268948) (lf 16913268948)) (lf 3424567)) (node (node (lf 88253503491431971867082756) (lf 1080990361923141660) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 9298194957620464107604) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835899561) (lf 7674728324857902694426) (lf 136904835899561) (lf 136904835899561)) (lf 3514795))))) (node (node (node (node (node (lf 286731) (lf 3408231) (lf 286731) (lf 286731)) (node (lf 125906229502117) (lf 1144052852273938460) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172896167501956) (lf 1144050653250650202) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 8855486620552901755048) (lf 8560262112390119358490) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812062219) (lf 139647037456412) (lf 1812062219) (lf 1812062219)) (node (lf 26941189316623) (lf 102266124582956) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027448463) (lf 6493992581253686394892) (lf 14027448463) (lf 14027448463)) (node (lf 7852433461) (lf 8560136023695180660784) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013707411) (lf 14228185172) (lf 12013707411) (lf 12013707411)) (node (lf 846777897163571364) (lf 112162400469046) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311307415701) (lf 7010555459613533536270) (lf 119311307415701) (lf 119311307415701)) (lf 3178765)) (node (node (lf 12483518610) (lf 131950321729626) (lf 12483518610) (lf 12483518610)) (node (lf 33539064504349) (lf 138552693194836) (lf 33539064504349) (lf 33539064504349)) (node (lf 17114603727) (lf 6789095455934860443670) (lf 17114603727) (lf 17114603727)) (lf 3277113))) (node (node (node (lf 1597587) (lf 3424627) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 1008908577555300382) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416071) (lf 846773493613166640) (lf 5436416071) (lf 5436416071)) (node (lf 7315693645) (lf 7231916398394055458848) (lf 7315693645) (lf 7315693645))) (node (node (lf 112711552868493) (lf 810742499852582956) (lf 112711552868493) (lf 112711552868493)) (node (lf 1450033) (lf 9371864818334892130348) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298454544) (lf 7674701295563557027852) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 8120901689)) (node (node (lf 810731505810817156) (lf 16107217008) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101717107957911) (lf 117660227125306) (lf 101717107957911) (lf 101717107957911)) (node (lf 14430036119) (lf 7010456383720266088468) (lf 14430036119) (lf 14430036119)) (lf 3162391)) (node (node (lf 10478020865789331144716) (lf 131948911771676) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 138551150198956) (lf 125359358771296) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101272273) (lf 7969714098252183502870) (lf 15101272273) (lf 15101272273)) (lf 3260741))) (node (node (node (lf 1171591) (lf 3383707) (lf 1171591) (lf 1171591)) (node (lf 11879653541) (lf 963882476215304222) (lf 11879653541) (lf 11879653541)) (node (lf 14564335817) (lf 6124985642184786214924) (lf 14564335817) (lf 14564335817)) (node (lf 7584194609) (lf 7969849211738563002400) (lf 7584194609) (lf 7584194609))) (node (node (lf 927820697673220230) (lf 1116988374025961518) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3691421747) (lf 131953073193006) (lf 3691421747) (lf 3691421747)) (node (lf 8265082710607389065360) (lf 6493929531958414721038) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2089087)) (node (node (lf 963853893275631750) (lf 954875280248963148) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511308765289750265880) (lf 1008908577555562554) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 119311441764505) (lf 6493992585651732906004) (lf 119311441764505) (lf 119311441764505)) (lf 3244321)) (node (node (lf 18144022470673) (lf 13690830876) (lf 18144022470673) (lf 18144022470673)) (node (lf 140200551866543) (lf 139654083887216) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369535652) (lf 7231844337501482516506) (lf 15369535652) (lf 15369535652)) (lf 3211601))) (node (node (node (lf 1384583) (lf 100064618266652) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 1135024762163740702) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531337228) (lf 6789095450437302304780) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 974899) (lf 6936768496512700645414) (lf 974899) (lf 974899))) (node (node (lf 10805715087) (lf 12482723845) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 12080332852) (lf 1482805) (lf 1482805)) (node (lf 963886882651390098) (lf 8559982882616152113166) (lf 963886882651390098) (lf 963886882651390098)) (lf 1729451534196801632)) (node (node (lf 12416393367) (lf 963886877416013908) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550665770) (lf 117661569302606) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150593986187708924056) (lf 7010609506107596963860) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3522861)) (node (node (lf 3422871587) (lf 1080977167783411740) (lf 3422871587) (lf 3422871587)) (node (lf 55530236715075) (lf 7896161339924160348238) (lf 55530236715075) (lf 55530236715075)) (node (lf 108807751456828358694338600) (lf 7010591495007622332442) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3293529)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 12080021534) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98530627489893313900199942) (lf 9372081019704308629600) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 7305649331493499338784) (lf 893027) (lf 893027))) (node (node (lf 84671925944459) (lf 1089566) (lf 84671925944459) (lf 84671925944459)) (node (lf 11142112670088899674150) (lf 116559775957036) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 1695887) (lf 7010510422517748121612) (lf 1695887) (lf 1695887)) (node (lf 8121147447) (lf 8560226095687728234544) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1089626) (lf 14161207443) (lf 14161207443)) (node (lf 846777897163456660) (lf 12214550582) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 48934106488855) (lf 8560226076996030562318) (lf 48934106488855) (lf 48934106488855)) (lf 3293453)) (node (node (lf 18143888236565) (lf 1026943869269082208) (lf 18143888236565) (lf 18143888236565)) (node (lf 68723570860061) (lf 126458199326806) (lf 68723570860061) (lf 68723570860061)) (node (lf 17047486678) (lf 7305604289999667413014) (lf 17047486678) (lf 17047486678)) (lf 3391803))) (node (node (node (lf 172037) (lf 3424633) (lf 172037) (lf 172037)) (node (lf 3288670247) (lf 13825064990) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1044942873944719428) (lf 5973286981) (lf 5973286981)) (node (lf 7315497005) (lf 8560081971703559094304) (lf 7315497005) (lf 7315497005))) (node (node (lf 918828891447050372) (lf 954857687928700972) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11216124826914660876304) (lf 100067235512366) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 132505178595533) (lf 5534689832924518449166) (lf 132505178595533) (lf 132505178595533)) (lf 16712007896)) (node (node (lf 954862087250813060) (lf 16644087928) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 100617327796375) (lf 126456320278586) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426882133) (lf 7969687075554907602964) (lf 66526426882133) (lf 66526426882133)) (lf 3293463)) (node (node (lf 34636831121435) (lf 1008900880973791260) (lf 34636831121435) (lf 34636831121435)) (node (lf 34638576148511) (lf 138553498501216) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101206689) (lf 7674638250666331865110) (lf 15101206689) (lf 15101206689)) (lf 3260743))) (node (node (node (lf 598023) (lf 3506559) (lf 598023) (lf 598023)) (node (lf 15637815465) (lf 1080976068271767582) (lf 15637815465) (lf 15637815465)) (node (lf 5302231115) (lf 7010429357724455305228) (lf 5302231115) (lf 5302231115)) (node (lf 7583965233) (lf 7969930276531855818784) (lf 7583965233) (lf 7583965233))) (node (node (lf 1187857) (lf 12080685108) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 7822338317239982850094) (lf 3959840803) (lf 3959840803)) (node (lf 8855446076609772716176) (lf 7674521152677973508110) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 8523849849)) (node (node (lf 1677910037) (lf 1008918475643289676) (lf 1677910037) (lf 1677910037)) (node (lf 136901614297257) (lf 113263388508236) (lf 136901614297257) (lf 136901614297257)) (node (lf 136903762043033) (lf 6789149498030877360148) (lf 136903762043033) (lf 136903762043033)) (lf 3227941)) (node (node (lf 10625756950164884652056) (lf 737308) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139650796044462) (lf 7896134317226884448332) (lf 139650796044462) (lf 139650796044462)) (node (lf 13208400238713586335782) (lf 8560009910810986151962) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3375445))) (node (node (node (lf 1384581) (lf 1105948) (lf 1384581) (lf 1384581)) (node (lf 103915728511141) (lf 138546787336222) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758931085) (lf 7674539165976971395084) (lf 13758931085) (lf 13758931085)) (node (lf 111830139851395718072385586) (lf 7674674288259443916838) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 1026922976333217797) (lf 11879456909) (lf 11879456909)) (node (lf 93091568025198314593337364) (lf 131953475846196) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972254741) (lf 7010483402019495477262) (lf 48933972254741) (lf 48933972254741)) (lf 3260675)) (node (node (lf 14563877013) (lf 1035944471454072916) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124557991190806554) (lf 126457662455886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12765696388194831515674) (lf 7231979442191768993812) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3244337)) (node (node (lf 97867676287139) (lf 123151745499164) (lf 97867676287139) (lf 97867676287139)) (node (lf 55531042086981) (lf 1135020364117262414) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803303) (lf 7305757414586021543962) (lf 136905372803303) (lf 136905372803303)) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 98962086723614) (lf 56628540203047) (lf 56628540203047)) (node (lf 118211393151171) (lf 9372063014101892137072) (lf 118211393151171) (lf 118211393151171)) (node (lf 811051) (lf 6789149504627947126816) (lf 811051) (lf 811051))) (node (node (lf 42333143965709) (lf 9060433950) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015240155303) (lf 125355869110316) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523155985) (lf 7231916387398939181068) (lf 44535523155985) (lf 44535523155985)) (node (lf 7986798679) (lf 8560226106682844512324) (lf 7986798679) (lf 7986798679))) (node (node (lf 29139004465171) (lf 15033475168) (lf 29139004465171) (lf 29139004465171)) (node (lf 34638441930775) (lf 136351656640566) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384979) (lf 7010438369321756573716) (lf 14564384979) (lf 14564384979)) (lf 3260687)) (node (node (lf 33537051025429) (lf 1080990363332509798) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570745373) (lf 139652339056726) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510288977) (lf 6125039690877872898070) (lf 6510288977) (lf 6510288977)) (lf 3522875))) (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (node (lf 3825541157) (lf 15033171998) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 6124958620587021942796) (lf 7047159881) (lf 7047159881)) (node (lf 1974447) (lf 7969822190140798730272) (lf 1974447) (lf 1974447))) (node (node (lf 43433863667727) (lf 1026915281966759980) (lf 43433863667727) (lf 43433863667727)) (node (lf 132503030833297) (lf 112161863598126) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085556937) (lf 6493920524759159963662) (lf 123709085556937) (lf 123709085556937)) (lf 136904768684216)) (node (node (lf 84022336846697872777953286) (lf 16912539772) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 855785096552431766) (lf 139650460008506) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 103971162662587912732344344) (lf 6493974571253223391252) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3440925)) (node (node (lf 17044242358287) (lf 954862082686615580) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705567) (lf 136354743648356) (lf 69823216705567) (lf 69823216705567)) (node (lf 57731139018789) (lf 7969849206241004863510) (lf 57731139018789) (lf 57731139018789)) (lf 3457357))) (node (node (node (lf 598033) (lf 3309953) (lf 598033) (lf 598033)) (node (lf 3959808043) (lf 113255738097694) (lf 3959808043) (lf 3959808043)) (node (lf 6107521091) (lf 8559955859918876213260) (lf 6107521091) (lf 6107521091)) (node (lf 132506789224625) (lf 6936768495413189017636) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957263) (lf 963869285229969460) (lf 5435957263) (lf 5435957263)) (node (lf 12148170915) (lf 9298239972726016966702) (lf 12148170915) (lf 12148170915)) (node (lf 6107619411) (lf 6493947546356924235790) (lf 6107619411) (lf 6107619411)) (lf 8523817057)) (node (node (lf 2214797333) (lf 1035940073541779532) (lf 2214797333) (lf 2214797333)) (node (lf 833265998702641304) (lf 123158993305676) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 136903762026649) (lf 6936768486617095995412) (lf 136903762026649) (lf 136903762026649)) (lf 3211559)) (node (node (lf 123156108083344) (lf 16107044892) (lf 123156108083344) (lf 123156108083344)) (node (lf 4765294659) (lf 9150539935839179931724) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 7674593216869081333786) (lf 128108608413863) (lf 128108608413863)) (lf 3408215))) (node (node (node (lf 1646737) (lf 116557292929052) (lf 1646737) (lf 1646737)) (node (lf 103365905588388) (lf 1135033558256893982) (lf 103365905588388) (lf 103365905588388)) (node (lf 1504246261309063238) (lf 6125039685380314759180) (lf 1504246261309063238) (lf 1504246261309063238)) (node (lf 8121131109) (lf 6936804530807277813808) (lf 8121131109) (lf 8121131109))) (node (node (lf 14027202705) (lf 13690830853) (lf 14027202705) (lf 14027202705)) (node (lf 101716973740197) (lf 7822338320538517733428) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308434414017740820) (lf 7969714093854136991758) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3514795)) (node (node (lf 1269787) (lf 1144030862511161428) (lf 1269787) (lf 1269787)) (node (lf 105015911276699) (lf 139651802185806) (lf 105015911276699) (lf 105015911276699)) (node (lf 16980385997) (lf 7969876226739257507860) (lf 16980385997) (lf 16980385997)) (lf 3424565)) (node (node (lf 55528357437477) (lf 1135030259721961500) (lf 55528357437477) (lf 55528357437477)) (node (lf 97926681115943860034904068) (lf 9371909876321398472788) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 136905372803301) (lf 7231979445490303877146) (lf 136905372803301) (lf 136905372803301)) (lf 3318163)))) (node (node (node (node (lf 1204363) (lf 3457393) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 927841584031383582) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466154191170060422) (lf 792714904921833492) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 8560036935707285307424) (lf 8389533805) (lf 8389533805))) (node (node (lf 81000834017446539126980612) (lf 136348502523934) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702671) (lf 138550008840236) (lf 11879702671) (lf 11879702671)) (node (lf 101553901350691461298487368) (lf 7010591487311040937996) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 8121147481)) (node (node (lf 83417800140907063963435012) (lf 15301910628) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 93696104730989123407855638) (lf 9298122883533751631926) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564384919) (lf 6125012668180596998164) (lf 14564384919) (lf 14564384919)) (lf 3227925)) (node (node (lf 33537319477261) (lf 100059182252060) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100905971885) (lf 16107044954) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401054597152) (lf 7010483406417541988374) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424579))) (node (node (node (lf 122887) (lf 3473789) (lf 122887) (lf 122887)) (node (lf 7046897705) (lf 16643981342) (lf 7046897705) (lf 7046897705)) (node (lf 15638012103) (lf 7969633027961332547596) (lf 15638012103) (lf 15638012103)) (node (lf 2089167) (lf 8560136014899087638560) (lf 2089167) (lf 2089167))) (node (node (lf 81605370723245044590043142) (lf 918829990421299246) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1080961229026328720) (lf 11677679662) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 132505178579089) (lf 7969660050658608447502) (lf 132505178579089) (lf 132505178579089)) (lf 1007675)) (node (node (lf 118207768879251) (lf 17046757502) (lf 118207768879251) (lf 118207768879251)) (node (lf 66524279136309) (lf 8855364999165921312826) (lf 66524279136309) (lf 66524279136309)) (node (lf 103972048137830297449857048) (lf 7231844334202947633172) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3490079)) (node (node (lf 10551816850933027127318) (lf 12482723868) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 69823216607263) (lf 138553901154406) (lf 69823216607263) (lf 69823216607263)) (node (lf 128108474179749) (lf 6493974574551758274586) (lf 128108474179749) (lf 128108474179749)) (lf 3440975))) (node (node (node (lf 79791760605869320014184452) (lf 95666437472284) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538393350157) (lf 1135020364117164062) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531386436) (lf 7010438364923710062604) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 958547) (lf 8560118002699601379364) (lf 958547) (lf 958547))) (node (node (lf 3288604689) (lf 1116991672560844852) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 112162266251316) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 7231817309306648477710) (lf 14295916739) (lf 14295916739)) (lf 8389533793)) (node (node (lf 5972959257) (lf 1144026464598868044) (lf 5972959257) (lf 5972959257)) (node (lf 1116994424628641944) (lf 136353133035596) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 8265118743802991411352) (lf 7969786154746709934100) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3375405)) (node (node (lf 123156108083344) (lf 927853678659469340) (lf 123156108083344) (lf 123156108083344)) (node (lf 14161600707) (lf 1117004865827717196) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 7674638252865355120666) (lf 62129454243941) (lf 62129454243941)) (lf 3178841))) (node (node (node (lf 7379454317793767374980) (lf 125353251864604) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 846773498580074636) (lf 95669054717996) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448519) (lf 7010483400919983849484) (lf 14027448519) (lf 14027448519)) (node (lf 8389566549) (lf 7231970450385677025328) (lf 8389566549) (lf 8389566549))) (node (node (lf 1812111379) (lf 13825531982) (lf 1812111379) (lf 1812111379)) (node (lf 99517816152213) (lf 9372062981116543303732) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916741) (lf 8560027918612425900046) (lf 14295916741) (lf 14295916741)) (lf 3227913)) (node (node (lf 50031738740763) (lf 125353251864666) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366643826842) (lf 125358553464916) (lf 103366643826842) (lf 103366643826842)) (node (lf 16913268940) (lf 8560226080294565445652) (lf 16913268940) (lf 16913268940)) (lf 3473719)) (node (node (lf 88255274378863047984037892) (lf 1117019159478976540) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7822338331541218279556) (lf 9372062998708729348180) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136905372803273) (lf 7969876230037792391194) (lf 136905372803273) (lf 136905372803273)) (lf 3375461))))))
set_option maxRecDepth 524288 in
private def p27781 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ae47ce46b5806a00e413e86b5108a22ec4368d7310052116319893a900700dc01a803919151ad61c186250b621a0435c83ab078a24ec36989170d8620fc41e8837104220c442388030eee21142dd86cb0cce1a4c1768909067615242ee86b48cab3144319893b006a00e413c886d0caa22ec6548d73877e223a6b7c4d70ad51f0641087c0995300dc01a8ca50b6e35cc654819b1c91329601b8035007635bc720819b1949314662885ef12420eac49a86250d021ae445d8f631db223a27b1c3ab0c4a1ae401a8039078a09f449d83831ec534fe42388450d9531f66348c7d032a370a634c18f033631a2628c3ab126a189434086b91a7e31447ce4f7589de3dd2628c03500720f1413e837310da314408e89030d5e15442a2858e98a300dc6288d45032234c269fc3ab126a189434086b91a7e3e7647488bb1db30e2412b82c906ce3b643c64d3f8b6e00d401c83c504fa0dcc49d886d1a7e047448186af0aa23e2269fc0370076314469f81911a513e6e2d781de9f331afc12b83ad06cd3e5e2d68f009a9701b403581d49917352c706819b19153e56176880310421de27c9c3a906f13e4601a803910030acc13c4761900220c43b04ecd8ed61e4a67fcecd0cdd33f601b80390ed30b4c67e42938d32085c3b4829299fb0d34185429b85360e0267dccfb19fe172c67e4f8f80d601bc15c4c51806e00d401d8c570b6e3142404c5490d5d1efe40488310f7d3e3616d83309f1717dc2e04f898da6245a7c3c82110053e162a8850a9f070ef4580474983a21f2c40e87488dff20b437f805e9f03129c7abcf5700bd3dfe50583b514451f8e0af87e29efb1f7c393c8330e4d3dee2a2857c8ab7156c03f47e38a7a1f8c4168f798e8e0742412c83b104a19ba7bbc1cd1ecf3d9c3954f759ee204847b9c7e10e3b20d438e4f71885e14fa7b7c74703a53db607e81389ed7156c261807e8efb20c43be48279062209c337471390661c4a7b4c7e31ecf20b43a34f218d2e144479085cc8f8f1f1c384c8350e113d9607a807e9ec71a447af4f618e1220d43944f5f8d863c343654f5d8a7e1c0602f87010fc93d5e7ab86fe9eb712a47acc7e31eaf20b43e44f558e2a1d3e416874e9ea703ac03f47f382ea01fa0c4c69309ae15ac3f987fd109e1b2a0c3c189003e061a2b8c36b1e9615c27a8c3390662042c0b381469e9f08d40fe4f4d8d7a0b340bf8eb90ad63d2e3cb879d0fe93d263f785150fb320c43ec47c38ffa1f0a769c6bf02fa3b4a7a3c79d0f2d3d163bf8f439042202a78dc6bf07623c6a7a0c6bf059a0ebc1b34f3f9d8e20da79ec6bf02fe15b279dc07d05853c8e2d98f229e7310342e64ec58c5e02647624f3781320fbc2324f35888a01fa799c4d70ad11cce41987329e631d2441cc70100bd1e1641687849027204c41d87bc8f131fdc3c4481789ae144a3fdc5d70c111be637c875e8fd7205c30d46f38de620e23c3c8470fd51bde03b807b03ad158637b87fa8abb017c3c3834889bf157403d8560857f137c270802a85770afc03a82ba9dff063c77f45d18b661742797c2450482170a408c6f91022186a3b2c7b90ffa1d92750c7f31d423b42796c6f70fe53cae41d87ec8997132c3f64f29804e06123dbc8210f6d3c9e3118495089e02642314f0d9e1a21123b4c5cf0ed23c96418880886b70d6c30d4f23881a1742790c80b10421f6a78fc0ef05813c7630d87f11042205a78dc2cd06cd3c6609a81c29e2f095c166836e9e2b15a42318f138fd6211c3d94f119c4a36b40d58ddc9e1f1fac786c847106d1dae410876a9e17088c31e82269e130d1c02f87878f0e1c0640e87009e0f0b7c339810f06653c161ed841c9e0700e412081e904190cae19583569e0303cc0ef40a9806a09cc0544eff82ae03fc08f81cf0e3a20d43a241078212041c3394efd80aa0144042809a9df70b541bc4ef9806e0b4c16f81269def145c3394ef59c9639342138e4e9c9710a42198e4a9de707a41054ef18b4e131a777ce4308563922776c105024d148e29186729dd705c40ea4ee9887611f42664ee7809a10fc03f4ee586ba17b41064ee38c96193c7284ee184e60b0a76fc2751db53b7618683569db700d4054476d8eda1d3641a874c83bb05c40ee47ab90661eaa25bc4b700fd1cf63c7883b0e793b6637c88370d853b5e35c878d0f2a1be437b88370fe615ac2b6865f0c221b0a76ac3b3016e0702761c6bf08a605f476186f90f1a1fac769c36d0cda15ba761c7350f663b0c0d246f583f60e4437a4ed18d761a541de86ca9d9f3b3c36188370df21e3441183670c2e19ba767c60f0c2619bc1b38ecd904e20c43c846f587de1a0c04c85b10b7a200437a87610f6a3ac430c84649d9701cc2af4ec98f72186c37b88189d8f211c3c644cb8de62122262c4c500ee132a762c493089e118a758c62f1d613ab62d886850c523ab2761c59d08c53b0616a830c9d7f1cac41687149d7b1aec1db8179071609541b54ebb88861aba75cc17f06dd3ade10383fd0b8d3ad64248eb390761e3a758c09904d53abe16483669d5b07ec2de4eab888a182a3e2c71310661f121adc83b10250d661ad807906b13aa6166836c9d4f1af426a85689d4b1af40bf836a9d47211c4224ea18dee213a0edc099034907660ec807303b53a7e227840d08ed181603980790585180e301807d0c09) (q (ReplayFast.packedGroup 6 0x3d0c3ec882708f611dc41885d10a2202dc05a84350466079c29886fd0eba08627dec5110fb21fba7ddc7730df93ee60b681269f6f381c2b64fb5876e1e5c3f64fb39b92143c6e64fb1811a03327d7c107024d0ab637e877305593c863138f209ea33d447544fad840e0c1a7d5c8491e563aa2703cf0f0d8537ae31686c28d4b37ac3528e069f5304ec39386ee83b707240ed4fa789e61f544024e9f89263a7a7d2c257071e1b0c79f836a9f4703ac0654f6d88aa3db47534fa18f821fc27cfc51d0ac93e7626b8f9388a615a27b6c7f10f8211e27b5c57908053d8e22a85689ea313cc7a7c7a90fdd3d360bd8f3988a615b2799c6fd0ee60aba790c3ef0b713c5e31286c29e2b093c3054ee581d2032a770c2530fd53b4e1ed841e9d9f140c2b14eb982ba3c22754c4531d4d36860228f628ae31afc2b84d6f8d7a3c52634c2491dc9216635c8ece90af09547c948478b663c82260c4c11ed520ee2298ed2906b0ebc7a6483390163d420c4c6bf03110a4e2d9829290631a5c79c482f8d7e3ae2416c6bb1b4120ae0ce8c6890071afc401482980823db2411c6bb1add208635e8f32903f00c47a7432b82ce0caa40ec3ad1e2d1ff60778ee086d71afc1b545b98b6216e208fc02f023d17362d985cc83ff00c40ff4201806208020fec03103f90fce01983f287e300cc1f843f580660fd204fc02d013d026e016809a813b00b404e40a1805a028209dc041027504e60208138827b010409e4137808204da091c02f024502e601f80b8817b00fc05e40bb807e02ea05fc03f017d086e021821a843b010c10e421980860862092c02f02490fde01983f6840700c4101421f8086087a090c02f02411f2e35f8ea8882301142084413808a104a207c045081d105602284148f3f211c3cf400f903a003a3d3c81d0f4d1d6e40e875a8ea320743a8470d903a1c323b8c81d0ee11c5e40e87168f5f20743e547a5903a1eba376c82d0dd91e7641687a48eb320b43ac472b905a1caa38fc82d0e3d1d9e3ce87668e831e743a0473b8f3a1cea3eec7fd0fb91f563fe87d48f731ff43dc473f8ffa1cfa39cc7fd0e711fae41087ea9037208440f43d990620f623e8c831105d1dde41887768f5320c43e8479b8f361ea23f4c79b0fd11f363cd87cc901f1e6c42c47b18f361ec23fbc7f7101d1e663fb87988ee71fdc3b9475d8fee1d723a9c7f70ea520663fb88568dd720d437547a3906a1e8a374c8330dd11d5641987548cdf20ac3374815905219ba3cfc8230cdd186e40d861a8e0b206430d4703902a186a1ecc79f07b1017e382805e8dfb1c0c02f46fb8dfa017a377c6fb00bd003e377800e8de31bc400746ed8dda003a375c6eb001d1e5e3cb879d10a21b2a3f6c3b702fe0da433686bb06d6186433386cb109220ec3f6856e86cf1afc1b3436f8d7e0dba1b4c6bf06d10db635f836c8d871ae436146cb8d761b2a2b6c6bd0ad915a635e85688ad71af42b5456f8d7a15ba2ddc5b10b7516f62d885bc8deb18bc37a4f0b80963c2a054c0ef01513c160268f049de709047794eed806e3bb2111c04b044508960258224844f012c1134229809608a220fc04d083d1076026841c8837013420d4421809a1082105c039041502be01a80ae815700d4055412d806e04b2094c0370251049e01b81268193011c06440cd808e03320a3c049028d052e024814a829301240a440cb808e032a062c0470189031e02380c6815b00d405640b1806a02c2095c037025505160248144825f00dc097420980720822107c039041d083601c820c880300ec20043ff80760ffa202c03b0809100e01d8402880f00ec2034f93871a3dd2409c8130c353dd60bf8ed71d491ba6374800e9ec7109c7c04f5f80be047c38e86fc9db32f1456582a9153d3aee20f83df0ce53abe62d8d13032a3602739c6731cdb138c272802a9ca7056c0198f749c2f399c73b83191b55382e2fb86ae9ba718a40fd82669b431a443654d73889e124c23c4c8b86a2322a6a7cebb0b81352e2a286b29a931374285455b82e6077a2acc5590ab534fe0b481670d6533ee2a7852899e31abc358817506ad32a627f867299170d3c03f480b8092012c19c478f99a630d40ca8cb28f1b33c46d081b71b8d1dfe00c801b030915562aa86ae8b9f16cc34c82170b9d1be637c878c80c318dc03047638c8224ea1e5c8210ec50e8e22a8ea680c324d401d8f8b006e018400a803900de0e8c42286c71916247c45d88e9119e16c412b83b519fa088c47183cb0c621a541668921042e39cc72985b70b9e201c405883b10421e3c3bf8f1b063a0e0c19d830e9917211435c803b1f16247c45d88cf0c4a19f467e8c8911c60e0c34a83bb1ebd322601b80391d8131466df8d37032a31e21d1c3a30c62211403682e700de0d5c0308015044600dc01c88bb11c624841dd821718a239b46a882eb1ca5314636383d09007095c75746b59b7a31dc0ca8d348cab374c6a7818f1c2d0e8e6a5803b1f16247c49a82e70caa18c435a83a3006e00d401c88ab072607ec7058c891a92066c43646b58d020b9c16d8633127622ac0fd86b507563e4a35ac6250d72248434888bb00de018400a82250b6201ac00880c5111e1ad42ee85bb1a7e1ffa35ac92100c2005c01c80710c6a23f420e80b719f5195649a86550d6a211440188bb076a23a2401c6250d02) (ReplayFast.packedGroup 6 0x109c2198e431c8e0f6c845c51d0835422604480e5018d421e124820aa10b06c40a8907d02021c543958138a107078c100821d0b6a17243044f3580763cd27c0c4330b3203847c050818b7e101a42cc2cd10b141fe06a80d31c5541f604380baa0f7038406b8cea9d1b10cc2168e8c894b00bc01980311a99127e24f8057094917a63fb85e89da710e476950798766095c76a873d06d541de3698bc4a0eb05bc097507388ea14520d4c099035141c65f48bc4a0ab0b6c82a506f8a5a047426984f4a0db03b4058506b8e3a1ca2834c08d0309419e1df86caa0cb06dc67750638eee0bba830c11d05dd06fe0df8b9ea0bf0e5c6f5505d89a640726f5c67f1bd5416e16d83c507010dee16d83c506f540d63139034a0b31c34390505780e60b0282ac3c30701414e2298464a0a3047427b504f9efa14ea826c7870e69412e08984e700460612821c39d0d891f1e3e3809e9fff042c0a34bf1830e37120f3c2571d4906fe0df8bc717e2079c3f787f51e5a1ea43bb873b109e3ffc2d0857713ae2d740bd857517061354821504987362bba823c39b0d89410e7688b1520862f0c34486cb0756411c1db8b30a08f0b6c1bc838307360e745778bdb1535410e359833b069a2bbc343811d09ee0f8c1f78bb520631b142e3838303e20bca7ffcbf1037e2f1c7ff858e83cf079c5c1857916ba3d344eb41e789aa079a7ffd0310af22d744eb845302f615b43fa8f2d1e8e213c82184dd1ffe411616d8672a0632e0c26a81e70fea3d1c8189043966241067e587eca0631fd439d90309fbb14ac7ee503197062eac81489d702f61b141c1839b034604745774c1395ae2bba5f8cbf10b422f140df8bc7182615cc4eb8b5d02f618ac229856d1e5a21044278fc915de40c43678bc2a0632f1c7688ad716293ffe7688b14982706fc5e38bc5170613543678bc317e216844eb817b0ad61fbc79687a90eee2104427867f178e1acc768833b162a0d3457783951f92047431282f309ee2ed4601c1f107c6171a5f8cbc5037e2f1c5f4c6d317552f6e04c811d034d2f461c387ec852b07ec34285ba83cf404c2b541bf837e0a540f38bc5166205fc3208ac70766095c5ed8b830af22f448184bdb84ae0ecc0bf84d50ad62f463fa8f471f963a92345c68b104d24a61d98257105d0a5614a81e7162a2cc40bf89290b4216142b98b5d17b6275c3158f2d071e21043618fc90cea2bbc5e18ad7869a1aca494c1e7166205fc31f8641158e0ecc5638bab16e240a47ff485785a60d34183429583ce24a44928b83166213540bf856b0fe21fd43b587c10e8218fc3208b71158e0ecc42b825702fe115405b90051daa11ec80781c3052a0384213822f055e05447dd426182fe0db20f3cb1503ce098416d863f178a15d433984dd0b1909861e282db0d7a190431c863f06f20e041c181771f622fa43f887f50f821cec56b839b073a2e0c5638bbb16e2275c3398aef15360aec2d98455016e044c08e8ee1025a069c1308cb695af2b5c6098bf10afa115405b858508f6103460141e7962a0f1416d86410c7218fc1c08177208216140f3857317a240c43f887c1158e2eec5b88b91016e103423d41e7925224945dd8b711722079c5c150418d82163481fc57d207b1374339503b82f640e626a856aa06f1544357503587de16f2819c207061940c65ed856d0b122f42817c4090a513d2622a847a97d315ac2b684d508aa2fa2600c3750ce506fe0df85850b0e18e44eb8bbb17222dc4600817b081a04d426b84551e9215b20dfc1bf077240b63208ac6a0571b745e141bf837e404e0bd89d6837f404c32081bea02715b422a856b09ae40aa0dfcbab158e1fd43a09029037e04d4809902b972216245b850298392275a813c4cb0ad940963b787850691400e1c7817d2005408e30a8568a02b1a043169014831305f40c44fc98d023f22810c38f203f3b5c3f6501d826a14bc289501b8c56381a80cc135081a1452600c6990d36300280bc16302893d160bf8ea10ad50c767a2831ca02b0e4c3614c178b661a644134c0d85aa0dea604cc090dba1b3c6064c09982e1b4c6044bdb8ada15ac22984d717b52f4622a845317a1404e1dc8ffea02309541c68f40a01f02dc1484db7835606bc6db500d8f3e20da798cf310395402e37f8714a0133d2c2b64fc58c2e3f12803c17f2005401622a80b708f1400e76b8368a00305a40a44fff88aa02dc2b681c10e821fd27fec07500f2075a7fdc6190add3fe60b8835e9fef05e41b44ff586e6061a7f9c673058a0da27f8c2070b8d3fbe03985669fdb09541b54feb85aa19ca7abcf5709453fa615f86729fcf1ce40d24fe58bda1aba7f1c17707013f8634388269fbf3e1c2dc4fdd8bba1aba0edc17b03b53cbe2f68f2e9fb73cb42b54fd5823a068a797c5db0c7a3cbc7ea82229fb307ac1044fd78d861f544204fd583d2170a7e9c3db08353f463db87d29f4b05e47d24fcf8cfa18943f88f2d1f0e21042dd86c303e20e0c18747dd8fba19ba7e6cf4b0fd93f2e1c186c485f3041c17c81269f930e543614fc787e21e6c02f4d4f8bf6353a1fdc3fb0b813f16796866e9ea30fbc7a84fc382163f060b381449f7f0944303480d84a2182a3e1c24d06ad14c622a84d7100e203479587c30fba15bc23d81b70a29079e206845509ae1af434b85b30cfe3a9c3f887ef0f82))) (q (q (ReplayFast.packedGroup 6 0x15c02e842304a241647198e4505d642340fe8f5501790c9e1018e470a0602b42118047011a3cd482c8e45084e390c1ed84030bfa0c9a82cc5030b5611a42b38601099d1d36385809e8e1f02b4211804b048a01fc2c58ca48833146c014825d0406391c056805b00ae108c20c870f000e002c0f1809b1c321c2c02582450e3e3cd408f8e4105d63b3c71986ad0acd1c3e20c851b005209741018e47015a108c38782eb1c66094435685671d9e39043a68f349d9f080c7238783885a16ac722470f80b6015c02e81fd0ea61c8c387811f000a026a3a6c05700ba108c023801d19de100c04185b521411d2e23483fe8833097427484190e96390c21287571c81106602d8057000e002c20c474b8052146c056804d04ba1d2c79a8e41084601fc00982031c8e016c3a68721024203f46cf8521028d1d3602b805d0e1a1d4405083ed03fd1d2e02d805d048a094470c8e3303c60bac092909d03f9146e1018e471c9210c472085031dde39242188e4107b607c4211851a805307c421180291c923bbc2188e4107b61d5c28dc5c3080500a6014858b1c81078603a86070c1212d42a28420810314342af402980ea0974056805700ba108c0148081000a001c041808519de37140758e45084e390c1ed875708060ffc2da845b03fe1d2c3a6874f0e4e1e0c38580a103c2127e082812883c3080c723805b00ba34f40d08e3903c242a4193c4230406391c0568ecf0a3219cc1ba8111031907861018e47015a016c21182e705d638cc356835d1d9e0c4428685210276367a014c2031c8e140c014412b864e19ca014c02904ba080c72380ad00b6015c02e84230806101c01383db08b6390c04f84270e1639143c284bd0ace1a743568e3306920b9c175812b1a7900a603a825d00ae01742da87570052116c04f870b0e221d3c3e681ff03c2002c00681e31c32146c2ca84bd1c8a4234327849e8a37080c72380ad084641642af8d9f0a3642b2014c75708460ffc1ed8e430052109c67780eb1c8900a621185b50eae0ffc1ee83d50052009c03a8091054e080c72380ad016603e484b8d9f2156078c70c85a7215b159c2f68673065e089a855c25d0406391c056805b00ae014c027805d084607fc3a5874d0e9e1ba43c1870b013604a469e81170b56159c854c69d0d5a0d2471950a1813607fc3a9870ea12f16d412e82031c8e017484b81ff0e96140c0568053009e108c1ff802707aa04a437480fd1a79425e1538091016603e403a82031c8e0784005800d03c638643ab85a720b3080c72380ad00b60174211855f0ace143434e86ad0bda428471982270f020c441a347578406140c7234419813641640904203886610a47228e430eae03ac677820308fa10623abd0a91b3e10bc72084291c860f6c02684331c8a10dc72480ad08463cd4122824b04a2093c70c8e0d1c6638940f18319212e116c2358c7f04ba1d5c67784810ba610723abc05700ba0a1c04187570431425e1ed85530801106621b8e49085e39042148e4307b6108c20085bf1c1a16d42198e4500ba107420c85c90bae03c407b8e1918fe38940f18287212d42a621184331c8a10a4721842f1c820f6c853509784ba086c84b81fe8eaf027c3848756a14f11f4852c52708353bc620e85eb0999155e04580aa815b02b4723842f1c8210a472184331c8a10dc7248073084611f41ed8469083210022a9c47d083310742f584c8840710bc7208433213502b602e842302d205d40b78d9f1c6634f410180ad1de23914213842d086a390c7208e491da610642eb85c91c320c642ab8553080616d42df8e0d05d6078c100821d212f1d543a545579de2391421a8e49085a39042138e430406108c84b8557213e137a2abc2031de239142168e41084e390c76984351c92175c70c81691b3e05bc69e80fd02ea38cc03c805b00ba108c27485570c1a16d42df8e0d05d6078c0918201213b1d4c391509784063bc4722842d1c82109c7218ed3086a39242f7850309bd3bc60568ef1213a080c039842308fa390c2128e41212e101c2d384df214717dc26750a180b6014c02787270dd204ec0f18311044e386284bc47d1c86109484b509f87b63b4c2f68402a13b11f47774ef1815a11f43b6ce43084a0cde2818e40855f1b3c36b8bae815b080c0ba8e3302d2367c21182af1c8a02b47208431084a392472184210bae386419b83190eda155c2a98639162e2c6c36b8b108edb1db40398ef10b4e1332778c4bb0bde137a3b6c0731de102b610182af1c8a05bc69e81751c6601cc2118fd31dde1db426384c90aa6191432b90811c4a383417580ac8edb080c84d82af8846109c2168e431fa63902101c16f1a7a05d403984230a8e152c101876d098e3914213842d1c8639041ed83fe84070abc7208203213711a47224203884e080a84bc4691c81425636e8bcc8edb108c84c90971c8a425470690810ed9425e2118427085a425c7215099884639247778431212f105c1ff8e40a12b108c26786451c660bac32b8e25015a1db672082af884a080e28e8e42815b108c20383ff0b6a008c101825904ba02b463f420380ae0174101876d055d424e04180bc84bf015c02e825f0555424628281288b1710947218423085a391423e842f1c8e147421085ab0c72162a847c423086210bc2128e491c8e390c28e84210bde1592846c42308e6) (ReplayFast.packedGroup 6 0x41ac0904f7981be3de287ac43909163f4a879c033085e20e2878c087017120ae4158c4103263132877c27704fa03bc05550ed96560ec458850eb829e43a607e8136a1cf178c5d950e590721c8409050e381ca022406250e1807200d413e50df81b24376042809a9ed73dac20050db82c6040c09450d982d6077a86bc46d0155435600c80630155032604480c8a1a7063c07f8e52a1a31fac3c9836ca19f05ac09750cd8e721e527bec1391efa14da865c5df177927e62f185e513f143265718aeb07de2b7a863c1630206049a862cec70ee9430e00f80aaa183054409c50bf8f4e1cb2814d029147942f67fd836ca1773d3c27a4a01890a42224ffc17d10c3135c2b5485f90be218403f49fb93f628042ef89fea17305b409750b7888203c423584cea16b21247598368895b03c42564f798dfe3de2859cfbb05550b2e07884c6822f045c16582eea16309441ab50af8a0a41d2856c7f51e8e0da2855c4550ad942a607b84cc8ff710fc3fd504f86ae0d84188869d209e04ea380c7010a6d428e21483d709de104c29d87a50fc93c0e2e08f028ff709143fd50a183d2082284fc28d1ccd426e2e3824b0b811d5e33b8756841f0924107509988de142a80dd01b1f3920c62d98830a12f192423b508f82ce05227b7c6ff1edd4236045837ca1030894198505985b2041c186505785b60de27aac8110ebd3bbe7c387f09ddb16e422f8ee98f722012769c24b041d3b3e163879e8a273ee4359431f8cc2196c32f877d0fb20c7c2898ebb867614ac3594e4985a619ca720c7b70796117c6018266994b07c42e3481f84aa0d9a3c1c3fd1f151dce16a8ec1060e05b4094476d8b7e142a3abc5e50b711d3e17581fc8e9b107c31d841a8e1f043c08686728e0f022407290890c860312374c51b0ddd195e27785f581fa048a2e9c11f06861e2439145ab8b96086a2c5c16704860cb41ae451b8eaa086414080c48a3300b406e86ee891b174c246841c8a0f0364016804101fa1bec38e819b024113ee07f818f024107e60fc83f489831ec439844b589de0f5c1f844ad88da133a23fc07920ad002e09b800b043110863cd8724883305cc2b2440780fa01d426643ed81da156a1f3c42b0dfd0f9603e82c0866f0b4c1984203846e00c40208153107102b60ad80fd0a1e04ea02dc4fb0ce5014e28183fe8053080c72385a10052389402980f71c8a10b472084271c86080c72380ad08461474281855e80a700a471280531c8210c4212842d1c92390c72286571dd2014c7678e4080a700a471280ad0076014c7228427086a390c724824f1dcd014e1018e47015a108c28185ab08d2101c2af8567099e131c2fb90988053080c72380ad084600a463f805300b6390c21384251c8a3904078846b0a0616ac20390a30acd016e1018e470a3a016a092cf431029016e092805b0406391c05684230abe3b4c3c18e40824b016c0148c7f00a600d41018e47015a108c0928563213e17d47208ee7085a03c472241e185be0b641ae405b8406391c02d8e45085a0cda02dc47d0406391c28e802918fe014c056803501e23b9c1018e47084610842fa85a70ac9014e1018e470846392477784350862391472080f108d611fc1ed83ff1fa6150426340298406391c056842300a600a47248eef086a10c47228e4107b60ffc28e855f095a106a014c05300523834211805b1c8242041ef83db1c86109c84d405b884a390c2e9805b0406391c02980291c1a092c0568039084a390c773842d1c8a0f9c02684230c0e130425a908e80b7080c72380530052383412580ad007210947218ee7085a39140758cef07ce1ab4719869d0846016c02b805d03c219cc0f583e50bda0fb438a87190f0a1dcc1a482ab05ce096410443ed8406391c02b8423212611cc28e842087cf109472182031c8e02b421181250ac50f9614082871c32175c11243df8b7e100a193c1110ce5014e1018e4700a63924218833684bf03f409041258406147472340538406391c3b680291c1a092c05680391dce13a41018e4708460f9c3ab8e41085a39140758cef07ca04940f0867305a6014c1408287044638620f0c04d0ce20f7c28c8ebb083617b42598564824b00a4706824b015a00e4773842d1c8a03ac67784e90406391c21181e10bae3864143832700a70b9c0298d3d0052383402d82fb1c72068412f81250e3e1dba1f3c0291c1a092c1018e470b16390427d85bf0ce607ac10643e5805238341018e4703d60c9e27c867280a7080c7238505015a013e08381288053080c72380ad064e34f40148dc5020a4242014c25d00ba146c01483271a7a10641228e1903c61ba417381fd0ea60f9c2838e41085a39141018e4700ae014c0278085013e0f941f685050de203ec85546e98406391c0568505025d0f9e2838e410a36097401483271a7a10641228e1903c6017438587070e9e207c0ff82e707ce02b4029804f024e3bb407d86e9010a3712283c51b04ba00a41938d3d0832091470c81e30406391c28380ad00ae01742118129025e009c08282e707fe37140fe845b010a1d3c3a64419806e080c72380ad08463b9c03f8e4300361094720850702510c9e28d802904ba080c72380ad084610640d081951c7237143878e1903c6162c7208ca50a060c9c6778083050e3d54773807f1c860074213909b07fd3d561018e47015a)) (q (ReplayFast.packedGroup 6 0x104c10a80ac8bb30ca4797835883f31c3c6d5822b004a009c1068e57045a399c11385c9020e355c0fc9162896705d4356835c83f30f5c02e850f08261eb438e87a303f1129e11582139d0e08cc7858e66818308ac01287451d0e08e472b85d9020e0304104915b087244fc13d80a7224d03066ab821304560ca401287451d0e08cc73382230472395c2ec869d0e1e36ac02e80550036004c01382e705ee13940898ddb0e3e3a1421e855f224e106c2ca84b308e603047418d050c9244543e284a68e3f1c3c6d5805d00b21c7c03b8439087639fc74184ef0cae1c943f4853f0b320754711471f8e1e36ac02c8055045603ec0139127083611cc0608d05222a1c5438f86570246047c73f9141032a11bc64947458bb2084c34e83290e1e36ac02e80590456004c0128027087e1ab47fc81071d0a399c6ab822d1cae0f7c73f84ef0e8a17b4634855905ce195c38d87250e261fa47b4853a8e8b3a143878dab00ba016402a801f0036004c0128027083a107c239850d1cda14ec339848b0fbe044468287130e89176610983290456009403d817502da05c41aa8e851aae388c2ec8ff90b36399c7f491509ff3175c1134fe9804e1a7400f801b0026009410683df0bda39fc20f90d31cda0c9c6ed45d9865208ac0128e8704661762109c3290456041c6ab8ff90426388a7b4c70f1b560154013850d083611cc87e86731a0a044c3a2d1151bb5084e194822b004a084c2ecce670bb2089a109cfe91d0a084c286870f1b56017402c8055004e08cc1168e871cae0f7c73f84ef0b363da4827421386521c3c6d5805900aa08ac0139167209e1d0c3a287270e3a084c03d843906ba39fc1738656a2cf1664741843b08fa106a109c027083611cc3878dab00b2015411580fb004a43f423e8d051d06450c2cc813703a21d0c38980bf0502084c82cc2231ccd413e0e981d1033644c46494fe9865208ac0ba835e8653007c00d8013004a009c16f83291cae08b411c8e671d0e3fa42eb8e7322bd3fa61948e5704723a1c16f83110e1e36ac02e8059045603ec7408fe906a20d3435681070ce63a146ab84e10a1e413c05684ef0e5239fc38491669fd30ca472b82391d0e0b7c00f801b002600947f48e7322b93fa674082df003e006c00980251d0a3fa482c50b980ba08ac1eb840f08260fc42e484930c121124741505981f61c3c6d5831100b2143c09d87290f461c7438483291cae08e474382df20b2459c73f83d7217207e602e80590cae13bc0fc516780aa009c22283ff08b6041c3398d570226376c2378c9322cb065489d5059865241628b1ce7f22c3111420150b9a172355a8afc43f083d45760ba844b069716842b2432985be0d2c1948672a28b1a8c29d4efd8916031a194ce870466399c1948e7d06221c3c6d58059045603ec012810909ca13840898d571bb606e409b87290e5a1c743d78efd1d0a45148ad82e7069a047c26f818f0b5a388a8adc5c1041945160ba805d00aa08ac00d8013004e110c03f855f07fe165422d84bd1d0619242544efd80b21c3c6d580fb026e1ca438e801f1dfa0b9c32b811f1cfe063c86fd1591c453bf602c870f1b5603ec09b87270e861ca438480550456007c0128209041a09642e08efd1c46063c0e690df0b32324c741846d0882451277ed1591dfa455a8acc19522af324c07685fb88de02aa1a5c34b0bf543a60ba86ad22ad0d2e0838d570622009c17382f7069a0d2c27284e102260f7c6ed8e7f21d23a148abc44b0ac543a63878dab00b203ec01386570e361c9c05681371d0206dc21f90fd1a0917ee0838d5705be0c443878dab045603ec012820d0b7e19cc73f84e50226376c2fd817502e23a1471184ef031e06ac87445fb8e1e36ac02e8059045603ec01383610bda1ab42fd8e85083e13bc740850f209d3d9600d801308823d928aac3f11926116c8a9c0ed015545461168e56a26b44d4682514f818e34128a6c45b08ba452e0558c92a29308ac39387ab01f60094287813b082a0c442e48215228f089c733514582b6009c8a080fb02421c743a280550b36074a8a1c1b1035a36ac0858ddaa28313a427783ff1cfd44fe1ed843907fd44f606e845d013944ee042809ca273109c2074f7782a206ac7bb8138a1ef1e2439750e9829e43dc87451378b1a18fc2c740bb8106034405d5135854239f2899cc9314023412898c1b1225f1c1c682512d8112039405548a588d602aa191c3230ce5228645288a100fd44ae128836087cf01141f3512985aa3bda893c013003601fa892c1eb05c9448e008801900fd0bde17b8672a20b1c3c8824807904a201c2e8508b888e11f4845512188de014a88fc04507ae3f1a2acc2f7041912ce25985589f730c0c7dc44fb82ae13ea88ec44702d2446e28f855ea23316fc20043df888a0f7a850c2412141445e23a80baa22b06dc83e51138e1e051a872c02f21c94446017815b08664392887c3d70b961042886c08308ba027a885c0e51db51f1e01a80ed00fd128e21680d708ba020c3e384a2a213108c03b87a1096a116c05551078a1e04e2136c0ff05d6047a132c2650c2609b27b4cf690a6d44160b4851f028d440e0a8810103563ddc09b51018a4a043c0a350ff846e0c5c1a1509182de424287ec48b08353b2e03b8eca840308b40f18200a1f7094412485c2a1f313742a2850aa1ef) (ReplayFast.packedGroup 6 0x443412c8329041109ee00f801b00260094356827b22ba0c4473682f706b9078621f814f008200bc0288013004a009c77381751cee0d04397872d0f1220e419e81e1041a0b9c1a1434182e6388c0ba81f9887e04c407d80270a3a107c87e85d71a0a385c8a1813683c305cc711843f01c2034c7418d050902106c2a58ef081830164740805d1cfe10fc6ab8e8509de03042da81e11cee07e42da84ef087e053c07d802706820fdc3d087a30f361c9c3f087250cae1d34286813b067e14ea1a0c43f003e009c22d80ab192611742a98e8283f313bc0a78041005e014407d801b019e1bbc02f883921ca1c9c3f4879b0e420fdc32b83411c46066c64980f122623a0c09b8599067e14fa0f0c5b5087e053c020802f00a203ec00d81e100be43943cd83f708b607e41a082159c46063c10a81111bb50d0603987c701ea324c22e8e82842b063c6ed81130ce507e60a78051003e004c77380ab02e2324c2838e2283c310fc0098027019e3b9c0b88e2301a6123468240c180b23a0402e8e7f1aae053c020802f00a2009410682e705b2195c39088390612004c0678ee7004a083421f802702e2388c07080d31d06341417b848109ca106a02ec01f0036004c012802707be16fc15f81e1041901666ab814f008200bc02880fb003e006c0098025004e030402c8e8500b639fc22283df0b7e446427482bf041a0b9c09190990e4211a4649883901ba3a0a02dc50f029e0104017805101f6007c01283d709de017432b82e7041a16d41fa87a10f461eac393805b0df50176287804100a203ec00f871b0e421eac393883900b7103c88380cf08e602d48a74059818201646ab80250896016c73f833d042a08340fc82d900b90cf618881310036004c01280cf00fe05d40b98e771c2e388c18b822301a644d210ac5b507ae0c440a78041026200bc02880250dde017c3d5879b07e60fd422d84e9042a0cf411385d91c2d0cf622585c90bda104c2868562842b112c188813100e605d473b8e17062e089c1118e7d0b9217ac15084111a0a11cc23a84c91d05030621484251d0a016c73f40599aae053c020802f00a20164742844b00b639fc1eb827b1cee030419e805f0f3608542da83f509d2168426f869d1e110856012821504190cf600f801b0026033c03f81731c4603840698e830597341424280c681830f5c225804100a203ec00d80130a1a04ec06087290e5a17243d187a51072103c067847300fe05cc2a5854f1c46182406c80e10b6a324c74183f308b60b2a13dc44b0082014407d81750d5a449c8ae80cf0a1a3ea210ac2d91aae016474281f900bb017418440c182761304209405d85b2007c00d8013004a39cc874405b804a009c1ef85bf041a0b6402d4059829e03ec0128027015a1ca438e80591cfe0f7c2df84e9041a0b9c0914059815a1ca438e814f042a195c2da82e7041901560a7804100a2007c22484451d0639fc28c910919250146012822b00ba1c3c6d580c11cee08dc11f8e571d0e014421f844b088a3a047428e7f020e355c25382e7067a08342da821480a3041c0608e770462399c115802500a2089c11282df0ce60a0418880c11cee08c4733870f1b56016402a80fb02263c1c6ed82a11a0a06dc8788ebf026d085627783d7015a42fc1fa4051804e030473b82371cae08fc743821507be39fc6ab82311cce1c3c6d580590b92175c74080511d0a129c28783412145014601380c11cee08dc72b823f1d0e08541ef8e7f0462399c2eb8e8107ae00941158419041a17b42e48d570e1e36ac02a805104f6158c26f81730b2a388c38f86730226175238fc0c11cee1c3c6d5805500a204442eacddb031e06ac881833d1dfd09ee0608e77046e395c012822b04121c3c6d5805d00b203ec00f801b0026143473684130ce61ec413d81110e62376c09c81ab1c4612ce0b987c688330304194421581820854194c2d90611085600d8013004a007c15f8d57018239dc11f8e87046e395c1188e67045608342df850b0652085411343298b42030473b82371cae08fc74385bf1cfe16d400d8013004a007c15f84e90462399c02e85c90bae17b4740867307ae04441fa8ddb0f421e6c3d58725082613ec28684191c45085616f86728213175411286370c15030610a801b0026009400f80c1057e0ca411581071aae04247408ff91cce08b472b82f709661db410641098036004c012801f01820afc194870f1b5608ac08a810905ce12cc742850f0a1608ac19484b31d0a006c0098025003e030415f84e900ba016407d83590d3a14ec33987e102221c746ed812109f6437a084c0c109d20ca43878dab00ba016411580fb003e048c38d87250e4e1fa40848e850a1e4524883853b08e61a740fc835d00e605c40638e23228634120fcc01b0026009400f82bf03c30b64339410982ea1ab48ae81e120790306194870f1b5608ac01380c11d0207e417382d9042a04246ab830d07be39fc2538e8502ea1766356835e894f0f5c02e8059094e195c27785b50e421e9c1fa410983f20b640848672894f143c02e80590cae13bc38d87210e4a1eac3d387e90a6e14ec34e90b8842b0ca401284a68427007c76d41f9865208ac012821301823a04194870f1b5601741158025004e12cc742850f03f216d42ec82271cce08b472b83df1cfe0f5c0838d5709de0fd43d087ab0e4e)))) (q (q (q (ReplayFast.packedGroup 6 0x7360cd8c9302eb03c486b40c7803e450c682848501d6031a050ce670b96087a040c04500a2003c743842b00aa355c01780591e62388a02bc04500a2003c743842b00aa355c01780591c46038441c872107ce1c2c07d8027010201ec039816902ea36ac73b81cd1cfe074c87280a109d2015a0e9c19b03a5028602c8e2301c201546ab80fb004a009c08f82e705d6395c10482590142074e8908c92839b355c0178045001e3a1c215805100aa038437d87a3003e0f5c8a681cd07e502066ab802f008a003c743842b00a2015402c8e2301c21bec3d188390e4203ec00f80250102449c2218e7f07ae45341f985b50b6e073472b8dab041a042c1738ddb031e047a0e6c04500a2003c743842b00aa355c01780e110721c8437787270f5603ec01285b50b6e395c10682e7023e066c64991310e0e04dc682831108ea3c2c8878e66810301440078e8700aa355c01780591c4603841f3874700ee02042ca80bf209e36aa05fc59500b2388c02a8d5707be074a040c04500a2003c743842b00aa355c02c8e2301c203ec0408dab07be4394274911a81030114028800f1d0e10ac02a8d57005e016471180e110721c843778727082206ac27d882909d2020202cc5a903b1015e22d83fe80ab015c6ab400f9aae006c007805502ae056c71184a71d09015600782f703fa016472b8d57005e014407d801b002601540f08e850896129c71180bf00fe0d2c06780e501e214346828e83228607344148dab021614846ed8e81010e109c8059116839b1ca4393871d0e8604840e684e90b2a159a05fc01b094e388c22582f7005e014407d802502d205d46d58e7705d6047c38d87210e461c4c39387550ea21e240fc90ff1d0239f410a821b06220cf4111883905020a846829143017e102c414421b81f639dc02885d2842b399c70b908283c3015400782f703fa355c02880fb0026009c0f081210e361c843aa87a7042a096c22d846f1cfe10bc87984b507ee0fc474085b5001a10fc77387fb0c12399c2e4821b043a0a041318e2301a603846828e8309020322131c16502e2385a12dcd5703fa0bdc007802703c2430c10ac05101f6033c07891111d050786274821480ab003c0fe80591cae355c013805509d20784742821589de39fc222846f07fd078634e805101f60d0202ac69d03fa016472b8d5700a203ec09087230f12015474286ad03c101560fe80fb1aae048439287e90d3a003c01380551cfe111410a853f0a7210a4219850d1d023a0c8af846b0bda100210ac0551cfe111400782f703fa355c02880fb004e165410a91111d0611ac85b85f70801085602a8e7f00b207f4295800f0036033c79a821502e2166c71140559aae01640fe80fb02421c943f4852b0e421a7400782f700a2006c8798f71042a1c3c6d5859b00aa388c0b887c6842b033c6ab8e57003e006c00980251cee0c3c17589b701560afc84c41e19cee06061758348801f355c0078057829e0172007cc93042a07f46ab80fb0036004c090800f019e015c06c80dd01a2388c7418d050892078403f8e8502ca05c412d81811d01096e6d584490e4a1fa438d8727004a143c056853b1c2e1a740844181803e014e24080c6801f324c10a81fd01f6355c09087210e1a1c6c399872705ee016472b802f00a2007c00d8013004a009c61390e50846107c22d8053222210bc2148e7f1d020ffc20082bf0e1e19cc6d5811105be376c7fc80851cce026c0f1826304b6003c228845f1c821ed43c983d909b2136c09c813b1e820602029cd5703fa324c10a841f08b60bdc07d805121ca108c0138e8504f6014c73f427b804e1094216827b1d01107e07d81210e421c3420f421585ee07f46ab802f00a2009c27482151d0a056c2778e7f088a0ffc22d84691d06037421986fb0e12107e04e808508210bde02082f71b55085627481fd00b2395c6ab805d00a203ec0a782150d3a0d063568e7705d6047c3918789069108560a7844b005e03ec10a8e2301b20d0408f82e705d639dc0ba912a868301042258051004e1c6c39087271072107c1a08e81084a109c73f874b1d05107e2d08566842b16b40b9856683fb355c0fe8215083e324c0ca8410883f007c00d80ed0156129c74284ef083d129e22584b2891b13bc8a0841f88de39fa0fecd5703fa085220cc69d06b10d0e06780e10aae11b474141fd9aae0d0c02c8e5703fa10466ed832782260c9a0fec3df1b56053c028801f0036065464987c701da3b6c055846d22b205cc0b8825908b63a0c73f8e851cee3a3417586570e421d443d381fd001a0fc21efc01b0216376c0c781951c46324c0b287c6868701dc211843f0892112c2228e811d063a1473f815b00aa0d0c6d5405588963a142228e7f087e3a041eb84491d06108c03b801f0a1e01543d5913906bb11cc23a914e868700bc028801f0216376c0ca8c930e0e02ac682845b01ae447a17bc025004e011402182f71d02399c0a1843f0bae107a194d12f19250bde02280431d023fe473340c181c2063c0ab805101f6007c27790e5008a00fc7408efd1a09016602c805d8e1e36aa02cc02700b23a0402e8e7f018210bc2168e8504f7422c74141e182e603d489340c180b23a0402e8e7f087e355c0a78041005e014400d80250182078403980cf0dde1bfc393870b04f607e471187c701ea039c6498e831a0a) (ReplayFast.packedGroup 6 0x6c00990e50242011401f800100061c847408d050e1a1e9c073807f087239fc89e915480a70164004810b1bb6003c74380571d0a10dc02a8d5700a203ec711818f00a63a0c2cc805b1cfe13bc0608e5321ca01cc34e86a9008639dc733832d06bd016e0858ddb031e10dc02880fb00b64394022803f1d02341429390f480b716640178051003e016c03b84391d020d743248da080b716640858ddb031e10dc0178051004e4504246845b1926021404e870b0e220f9c3e68e81094211cc85240539aae00240858ddb1c46063c02c800f1d0e015c742843700aa00bc02880fb004e014c649808500be110405f86fb21ca1c2402d9140817f006c0098027008a00fc7408d05090203ac20d813f00fd017e02c8009001e3a1c02b8e85086e01546ab805101f6009c73f84ef21ca0114740843b214d014e6ab80090216376c711818f00b2003c74380571d0a10dc02a805101f6007c078805f1cfe13bc8728045007e3a040298d0480bf03c410a4059819e002400d801300b201fc0b28e2301c2034c06c91331d05016602c80bf1d05016603d801f00b2324c0678a011a0a034c7cd8e2280b3033c06882ca8013003c74380571d0a10dc02a8d5700a203ec0138dab008201640048e7f09de439402f850d0a1e3a04040c08108763a0c06e80d719263414245908880bf10dc35181cc801301646d58041001e3a1c02b8e85086e01546ab802f00a203ec0b4805f1c46002409080c90e363a0c39380c71051002621b81f902d2010400481e083f30104017805108823a0c07085991edd002621b802f00a2009c8a0848d08b611a46498e8301b2166428c83e710721eac38587c90fca0274254853d0012178c20941e189d210dc0b48041005e014407d80271d0210e489f848d08d2324c74180d903c2166428c88391cee1c9c39087e50276047c29e831105ce10620b4c041005e014407d80270a1a143c740843908360204239847d0dfe439474187c90a5a450422d84a080bf007c8ab805f1d0210e402c8dab0082003c74380571d0a10dc02a8d57005e014407d802703c239dc0b89127019e039c37d90e51a0a1c240b441e19d0210e421b802f00a203ec0138c29184e1aa40e684e909e213ac8a084030b6a07842348e8283c3010406e85190dfa1c9c3fb813b0bce0c4c18c831b100d073609080ad9ee614ea02fc0591b5601040078e8700ae3a1421b80551aae014407d801f004e073402f80ad0e521c9c38e81210bf6324c28c8e83088211a48a0405f9aae003c743805500ae3a146d5804100b2073421b802f00a2009418881f903c2324c0fe8d05042a3a0c23a80d7082a1ec402f4215803e22920fec025001e3a1c18881f900b2015c742843700aa355c07d81fd1c2e098c1ab82e72112047c239871b0f5610520fec311004a3c2a0f0c025001e3a1c18881f900b236ac02b8e8500aa355c0fe822303c203740688e831a0a3d9415081711cfa0c5c73b41e18082073421b802f00a203ec00f83e70dde439438587ab09d2105423981e1229d07f618880591b5601040078e8700ae3a1421b80551aae00bc02880fb1c2e098c7b283571d060b9c06e8f5e83f317242e5914683c3020c04e845b0b4a15ea0e6c437005e014407d802700ee033c07680e707ce43946498d050e1605a68a0808300b7116c04e40599b5601040078e8700ae3a1421b80551aae00bc02880fb004a0164740850f02d2388c02d8e7f039a033c07680e701ea0f9c3778c931a0a3a0c38a87ab0e4e11d4849841502760a042e5831120b1016e02b8e850a1e003c743843700aa355c27783d700b6395c2db83f50f461f848a241cd801e3a1c02b8e85086e01546ab8051004e07347418f65088205c473b86a90b5e11a48a084cf080214ec32285b50bd21f9a0e6c00f1d0e015c74280551aae007c0e681e10bf6324a0f0c00f1d0e015c7428041086e015402880fb004a1464393813b06223c2c13141cd808210dc0178051003e17ec64980dd10721f940eb85950d4614f20b4ce871d0a10dc00f819b039a05a4649844d00ee17ea02ccdab003e016403b843b08723a0c73f914d017e015c7428d5709de01040078e87086e01540178051004a20e437d87210f46195c0e9c3f705ce16d42db820d1cad032607080c8817f037406b832880b336ac020800f1d0e015c742843700aa355c02c850d017e05a60178051003e009c0c7819b039a376c6498e8306861234064c5990e0102fe71180a18b4a0762040c41b08fa43f474180d71a090166013874c80af01540078e871aae00bc02880fb004e016471180571d0210f40408e8301c210d405083df033636ac649804122621bbc39381390a1a1d32050c00f1d0e0204741843500b2388c07080571d0210f429580551aae00bc02880270a3a106c23980a11b56042c6ed848b1a0a00fc8a1900b20f902860708e81005e014407d80271852309c02086ef107243943938721023e1a1c87e8d05228604e409b84d30d36144416387dc8103015c74080272115015e02c8e2300aa003c7438d57005e014407d801f008a10ac02b8e83088e07340408dab02d2449c06783e721ca1d1c27480bf2239020602c8e2300ae3a0c2238055001e3a1c02880fb018e020406780d9067a034c64981371a0a1cbc3ae848701920a0415180a08103016471180571d06031c00f8d570102)) (q (ReplayFast.packedGroup 6 0x14ee2d9853a8bcf01cc86145db820e04b22ecc7d50ef5175e24a80808627113c18945d59dd2414a2e9c4f30faa19ba16fc2df0055086e1f7821a800300040c7819b1bb6324c2e4c08b031516b60be84b48b571e1c76390bc8b53007c09445a78e76068a2ccc3e3022a13da2c5c07b00f218322acc4b5209a069a090c1210969152e26a817d0a95154e0be8a708a97149c25a453b8d2e209a29cc7530de114c629784f48a4f1afc3f787f5104e3d1c30b836e87f710342988830831b0fec0c6452182f205fc4f8451b87ba11141ff45198cd61faa283c0990c5e09a227dcd591bba065464a44f18c5e1faa15cc24d0571127e0b6849e89b30b541cc837e89830e6477d44bd89aa11542b744b78c463b821e3c3c706f912d626a84a788a615ba246d0ef011609f223ec0ef016111ae341861d0bca13541f784530b723bbc2b743c38786415a221c4431c4511461fa841507fd11360118f288887324c0c88dda8487090c11244419e3a15ba079c0f303a910ee1938184885701dc79d441f887e050220dc2e1068a0e0220cc60b0b85050684d860b0b8104261fa84150ce60c9c1ee84e702820cc485081090b85050620a90fb04120d842e1814102120ce220ac3f500fa111410485c28823188c1344405881a14c42e843fb8046139a1fbc35f06150fd62e3909b04110f9e7a185d087bf114c30d87eb1e8e1fc441d4105868a04121eccf2d0ad9092604580ae820b0b5412481051d82421c184424985aa1dcc1058079049204a4184414782ce051a1c2c103028d088633e85ba83df08840f7435d897a12da1a5c6bf21a10d16010802503090d0e2298fb686830aa41298f5504d10cf601090ee866f4234057432d95f6114c57b431d8d32085c18e832b8bbe173a194c2c9070e3fda18dc2c9070a207a001c15300050c4e0af8f8085ef1a6c80e42cb88a635ba151c1011eed0a8634d905c84f71a0c7a84165859a0592136c15904d9098e06b911682130914084425f885212d212dc1550cad089e11b874e84471b6483b421f890a3e8a060c24b018108761248558843718743ab4215869a0cda106c0d1212507fe06b907e83fb038c83d41f9829e20a20f9c6bf1039078612687fc83a7022488541cf88723f4a0e6c4391e0905a601c8ef282cb09541d88366814b0b64052413f8bf20fea098c17d0ad9048e1cf86c482433d2c1b6411f89961b2a07dc44b0acd03d612687f281e3093c30640c982da013a063c0f1016103062df820c817f05bc02740a585ae00aa04ec62b08a6117a04dc6190f823d0c23b86490b990206227845e80bf3f24163900c80bb16142c38a5480b71b546054059871a270202bc38706d101560458eda80a702940474051881a177c423400f829e097a004c8390fca14f2000c05d0002053c0044003868a43dc09b400180a639dc001850d000201f403c800f1d0a0d2c34e813100ea014407d801f00aa09141258e671c2e395c083832703c6355c6ed82eb068a1e04393851b026e06dc68240558006014c286800100fa01e40078e850d620d2a029c0030a1a000403e8079001e3a1403a8027048609440838e671d0e355c1938ddb0e9a3a042ed85cb00a6077c711818f13a9014e6ed8d571d0e16a42d38e231d0619640c7864913f9003e20880030a1e3a04013800100fa143420d847d1d0610cc87e8d0508e60204020813100a203ec0db907d0e2a1cac37f81370062395c12482411c2d003600681fe8007000c711800100f201d40ea4003882203ec0d590c10e4e1d0c0018d05001e014c7418055090a03646498151039e1654000807500fa11b4263405580a63a0c020815101f606ac860872d001e000c68287290e12000403e8051004e3ddc2ca80551cfe00cc41c842508623a047438481083a17c420340558b2a000403a807d090a131c22d846b2276324a029c04102a203ec0d590c10e5a003c3948709000201f4028802701c23ddc2cc8e8500a639fc89085031926016c1ff4053806610b441c40038006003e0c78009820e355a001c0d3210a11cc07d81ab21821cb438b87290e120544020800100ea01f402880271eee16540018e8108361474742859921e63a0c73f8469098d000e2ca808700ea01f40018e83098e116c04e846d1925000e04391168003041c02880fb003e006c0098d57005e003c743805500ae3a1421b80090216376c02c805302ca000474180f51eca01fc73f843b09de3a04022911f21ca116c0ca914a80030024029816500ae3a146ab800109de39fc0018045007e3a04682843901ce449a001c01f1aae00240858ddb00a6015c742800109de39fc8ac8059001e3a1c21b8055005e014401386fb0e12000c03b80ed2282324c02dc45b2275000e6ab80fb003e00240858ddb00a6015c742800109de39fc8ac8055001e3a1c21b805100b200bc41c8721023e0b9c37d87090dde1d5438984e902ca006c0098025004e01fc2fd843919263a04042809d0136116c12c84050412395c17581f31cee000c02d8d05018a0a042d58e67065a162c797822680b706ec88b4003865639f2000c05300b200240858ddb001e3a1c02b8e85086e01546ab802f00a203ec00f802500020f7c0ca80771926454c38385fb08b6341473f803f10721bec39087a303a6048a000c00900a6059402c800f1d0e015c742843700aa355c02880fb003e) (ReplayFast.packedGroup 6 0x209c7a386170f950d960b28ba509aa19e40b2868f059a1afc5e689dd02461b140be8aa1070609543e5879106ca1e523cec3af0cf21a3c3d042f7875e0bdc1c1879c8a77134c166818d145e0e8c3f7853b0c6228ea607ca3d031a2e7a40ec62d1039302e0be903886bf01bc01c803700da0d7c187408187de0202263c073098d211e03b8fee8e63113c3984081892602023abc757108d302616683af1fed2e3612a812095f72bbc55682a9150129c619f8aac831b0ebc0c64a6b859a3e62200c3db080114e60aa8f7c840300c429c820080af05f402b4a5587c616f22ddc6bf04aa188c3f5416587621a3c3cb81650d9e16ec36a8bc503e6280631b8aca902b3eac365476d8eda1b2a403cf2b0ad905960b286c48ffb073429445bb974605f44ed41658d9e059434782cd070616ec4ed41658dae05941c183b1059a1ff45be8b990af22d5c22989d102fa40241b447fd82ca0e0c1d8868f059a15d44e58b7b02fa1ff23a5c17d1e711c360be84a682cb05941c186790d9e0ec434782cd1746135438688490d9516ee4038a408a9720543518fde82cb059433c83b10d1e0b3436b86d502122e7c2bb89d70a962d720b2c63514d60e7c1c18a010d1e15dc5388a5502ca1e4c3ca8f2d15f61d2c5aa85bb0b6618c45ce4afb969e16b45b44a6b8c6a0ec43478a6b14e2211c3ba8af79d461b2a538c9cf0e962722535cae70e962b8252aca930e962a32500c6d70211211e33c82cd108d27f664e8e31032237924dbcfe70f29246625d8658824b16cc09285ce8ba716c41f785d2922b02dc7a4441184ae0e2c04c82a906ce1be420848a5855e2ec2288c6790a2121660be8a6a908f0cfc414c11d070e0bba0c6c2cd0d7a0632412c10d0295205e40b8366903b0e3480888179e7e1b0a3d3d05f02f61e9c41b45318cf214c2288c33f058e0e548304417882e0f8202dc51100b6303a3f9d06310791f262b385288f630ebc194421b8a5e086a3a6c38b02c91d2e1d885988cdf04743cf866e8e6720f441b88270f0e408a1f3c3e70fb51aa63cb836e8a231a7436d8c08821314443d88109162219e45cc84d5208e2ba419f82c713a2047435487751f960bba354c6bd0f0e408c399466f8eea0bba2ddc6bf04aa13c622784f08b331b2c4248f2b07451446595810916221a3c33c8a3717320fce1d782cd0d7e13540c6c17f031a15bc30c861519fe20ba0c6c3af059a05fc2934109973227440c684d502120eac3e48a37176205ec34487f30d9504260c68b2b0f621d3454a8b9913a213541f98ae9023a0e440848ba70c5207ec28882db1fc615aa288c6790fe21fbc7c387a90eee16ec27a86a905e504263d8818d16560fcc3a682db0d3a13a41c0841b02110fce1cd8efa87d318a43824365904e3cb430a856e831b06345cc84d50d7a2744574817d023a0e1c337856a831b16645c6868d0a5e2e644e8817d1232245434e84e909be135435e87b1062219e40c685b107e62ec441187f10fde1fd43d487d9104e3d1c27a84f3102e0b4416783e90d8a0e0c1cf81890fda2a541b290eb0c521ca437584590fd50fce5cc82d309aa19e43198bab0c3a179481c87f10fde3e1c3d487d10b7613d435581f1022a0cec185418d93a205f45c684d5062213a45d3818d1762208c3f887ef0fea0f2c3d487d91e8e13d427988170a220f8c21283d70b8e3fc40f88a950716095475e8eb121d642fc1f9418d85a60d8c3198e490e962eac54a818d0c822b0415d82a91bc10636193818c8b332e642cc87b1104a2ec434486c507062072412cb9913a205f42d886bd0c6616245d58b6b0c3a12f422a87f10fd6095c40fc6411581166633c87b1173216642748ba70d122744169874b152a0e2c40ecfb5146d166616989d1174e16645d8474b873e1d2a2ccc17d09aa1af4319858917562dac25e84550fe21fbc3fa87a91e8e146454a839f0b3114661c582550c4614623b0c61d05520a543b08dd290231b545d8480782f20edc3fed0b50d951fee0bc8ebd219a069a3fbcfab20cd1fce265856a8fd3213c83347dd89ea3d3c2b447b18f622eba3ebc4910cb11f3622788108f930f1459547c788aa1faa3d8c6db0d9e1ec23e2c63f0b191ec65d8863317551eb626a811d0cf20b240be83870cde15bc30c861519fe0db2337c2c90cf21fbc3fa8f2d0f521ddc7a384f505de0db435086170cdd1e9e3c39038883318743f544158412105420c41e78766079a16fc67305ba0b7a3d0c2cd0542134c3cec70d0fad1e6e17d86728f13063c6b54385807200dc186416382c60e123c0ce251b5a06c468347739e56408a386c6bf1d661c323b6c4cb1ec51d9e0bc8dc4813f020c068809e8ebb16cc22a881087cb01dc1f2475b8e661dd22b8c17d0ae11d5e86283288eab05e483c470d8e1a20923a8cf4b207112be25784708e9f05fc25a474d873a415a3a5d03301923eb23a3c1a118c11d163b387f48e671a3c76747319d920202392c03b0072171a10dc67907de3e9c10d427b89aa09ea298c4d30a611c8e0c78de08e3f1edc22f468b8b661a2a2ccc2070b8e166481947118c6e0f4228cc51906d914ee33f86b909a614ea386c6170cd60d9a385c17f02f227ca37ec38106fa0b541d446f18b6e0fca32bc1350d3641cc0e1421984321d6c396461b8d1e21622fcc1e9044917c6017803309ed17a63e4879d07e5))) (q (q (ReplayFast.packedGroup 6 0x14d408447019d5209ec3f886a30df73e1c14a46eb8c523b82040cee901011b761d9836a8d57095c3e3468f9c0e0e8a293c5270add184e1f786270c251a2e34d83f28cef1a5436544f789aa0fbc27b461389261cc22eac3ef0baa1e721f3c3e70a29183e35d82cd19fe3c6a2e9c6d11785174634a876c87f71a5c1fd45cf8bbe3a5a19ec33d1d51158636f8bac8a731fc43e08f4889b7011402185d0892f0e8c19ecfa12009047e08f88228643154435942ef8c5e026416542ed8746047426a90ba85670e84362400b8e561d640054083810602e2145c26f214109f6387814482cb0b8c1c04119852a0fbc2ea40938232024c2e9411982322e2433c89dd01262f340b28b370d1e1a74188838307360d642b08af5058e04748308775174a1af426a879f0bb6308208ccba501262f340b28b370232411c57a411981262f342bc8093179a04642ba8bb083e7007c0398126823314ec0498bcd02ca2cdc0f98b630cf60cfc16389dd072204640f882ed0ef61ce40ed8a4282332d8c31789dd013204645dc85c30b8e17742f583e31782414c3da8f250b9e18dc566411993ba024c5e68165166e19dc08c856115ea0b1c2ba8bb120862a841c881fb03ca0bb42f0877917821edc31d8b771d8a08b62bc8b6283e7410c55041e587221cca08cc093179a05948238b3681272774049868a822f135c7b14093812619d455083970c5a18d431b863116ee2b345e082530d862e943ae88368127024c1888165166e1c4426040938c262bd41ca85610cea1a3c13e8b630c561b0c41f87b7174a114c04e8b970126025c23184970b062dda04ec6752035024e34785610cea2bd413e8b63072a18ac361883f0f6e20f43e882c70eee0bbc1769061171204645d2809d022e1df42ca893d12722e5c2a080930e0208b4190853902f60d0a049c68f0ac219d4188869d06b22bd40f986c1075209f45b183950c561b0c41f87b7107a1f44163877705de0bb408c8ba5013a045c12c86450d7224f449c86ab185a08e402f86350df63ccc26d8b771cf209cc65087c701260794375409d8cea0a2c355843508620272145c42f0866027213ecba5058e09f42b98b8884fb0e5435c906109aa1dd43bb879f107a183c7e441f395ea0e54163856106221a741ac86750d7230ac30981f3154209f45b1857317122e9483084d50eb509f61ca8c2b0d72116c31586c3107e20f43bb82ed03e209dc877827d067a2e9415982b501123c2c56686351a1639ac14587c716ed184e36e8bb083e718b41ca82c7202a20fc41e87b70eee41841768b8903e207ec2b98bb916c62e942e3809907c6414a0b2c69d06220d8c0c68165171207cc5e686750c262ec43a583590ac22bd41d2880113ba0e3c166857316c62e94315817d0d86379441e877705da07c4246474b82ca07cc5e686750e962006550881d14851d2e0b281f3179a1b6c5e389dd071e19d40c68b890c6e2b345358f4710861b0c312862b17723adc5b1461382ca42540f9c16513ba06345c482cd0d82302c5d8853b0af207cc5b18ba50c26024404c8aa10246158457a867b0e961fbc3fa87771e8e0bb453581f110022b323a5c165031a2e242bc8b6313ba1d2c5d2461388a605f4309873f8f661e1c2b6461388a605f42b687f50e763d1c0d287cb0b3a184c39f4c0f82fa42aa605c165031a2e362ba8b888fd7114c3f5482787122bd23aec6bd0eb91bc621886f08f431a4c365479d8d0640d22e8c6910ba10a563418f2083df0b740f7421d8c520a520f5c1eb04391ba602186e880bf1a0402f475788a63bb239fc45308c51cce314829503f63e52345c6db178d0d962e78bc083e70e1c1c58af5179a048c550418d86ca07cc36e8109031a19e40b282cd0d7e2e944e78b55071e161431586c3171620f4269868b0c3718e45ce43658d1e19e40f983f3031a0b344d18a2d071e186a0f9c18d09d215ec399836503e628d42c2879d17151cce3998365070e0e2c5d18ae702462a4a399c9cf06cb19e434782cd0d7e1354399836502fa1e8481c43658d1e0d92399c38309aa07cc33c868f059a1afc399873f0f5a16b41c587ef0c721a2c5768bbf02462a6239fc6c513b51cce0c6868f0d7e1ccc3d6838b151606345b0873d82462b7a399c18d138d186e26a81218d7e05f42d68fc5024107ce30d818d02ca1a3c1668ba5179a2d8c0f98af5024627740be8b8d1541186e0b283830ba71b145e64561867e2bd22a5c6790b62174c1f786270a9514ee3708bc685ef135439986c30c1e184441387ef1d4d06360c6856105ee14ec4e74561946a14ee35f818d0d1e1eb41b2c67907e6268a17bc3af0ead07ce35f87ad13b906360f9818d15cd07ce0c686790d1e0fcc50741c1839205e40f9873d1da9063629d81090c3606341b286dd0a6a07640e086dd0cf21a3c1668ba3171628d436284d305ed07061b1858916d22e8c0c38a350d8a0ebc0e4817907063734604851d0f2a37242b0873f0b3e11d40e0461b939e06361b286790d1e13540c689a30c7213540c682cd0d7e28ec60b87ef18150d9629d81090dba0d9229dcc27185214ec33c8585139e2e2c51a838f09a60ebc30d453b8d1e19e426a818d0db616146078a330b0e14ea614c165174a19e40b2868f09aa06345214c278aee2e8c33c868f09aa063452046178fde1fd44138f470c2e0db23d0c7ef0fea) (ReplayFast.packedGroup 6 0x77c45d88b7126a1b6436a87010b9e048c4978917115615dc7648cfd11f223a4471874b10da0b3420847018c8a077c035806f0581173e36c803500721c0413c86d9006e00ec2e788a7116a15d42bb861d0d0a22bc42e88ad023a0fbc6ad864b0c9e1d5c45947018e4a19140358037006a00e401d807105521c044c788d903f6321c72c8d470ec6133c4a7845d1cb51d8e2bc876312d51c063928035007615d42bb870110ea07ec46a8865192e234a43ac037006a236c43f896d12a2047404c8c488e0300dc01a80390076321c72c8d470e02026443a887e8e031c044a2487587de026443a45c5807200ec2e2499183be01ac01a803900de0b0413c48dd823a14c2347c67f0d1d22de36086cf19420184497487d8cfe18ac7038ea88ec7047443e470190e20474469460f9106047446e45cf8e4a22da2a8c4af11f90fa6751877483bf15443b180370026004401d8c750e4a247c0ef88ab1f22173c091892710da23a446786d9023a245c2bb88f9121e062c1f7899083bf154463a8725123e1a0c3b1806d00d600dc01a80390076183c47c8577121e245c36c892703be21b425788fd0746115479683e911d23b2446781fb023a35bc176460f9912183c38088e299131c9448f8551070621b437a838b119e322447447018aa21c9448f870119fa327a307cd2911d209542a88725123e1a0c2d887630d2a183c26a890e9a53154463a8725123e3b2464fc8cf0dea21b263ac7010ec624d40308ca0932305f4694474d8c5e3cda2a8c76300761c0401b8ead21f215442ba8725123e15e44c8806d00d6238c48488f9122e243c36c8f9d124e1fd47c88f471156077c4368c750e9a07ec4749047119d15463808ead007600dc87c89910ec601b401c806f1dda15447c285730ce21acc76e8383126a328448488f9121e3e2c80d867d123d264675687010ec600ec64f89350da21b4c77e8eff0aa2263c7c589909dff3bf43b18c9f126a1c04357891f0bee328277ecc9f126a1c0401d803721f233f433e8efd0ae6243c436890911f2233c1ca901a9dfb1d8c64f8eed9f1224d264fc7630aea327c36c8916993f1c042ba8579007600dc87c8cfd00da01ac77988cf124e3e4445581df03f6245c63ac0350072242447c890f10da135c04c82ef0b3a31d264ec5ef0d5d1c063b18c9f126a1c0449788f91dda1d8c2bb8c9c9de71c9448f47019dda3ab44978725123e1c044874eed8ec624bc3678eed12693bc646d85e511b93bb62ba892f0ec61b5c48b497f930e17944bf4ee99a86320c0ca8dcc9dcf3cf430c87b4870b05fc33a83438c560d0a1afc38506bd3b866e290651b3d3b3e856856a9d9b1a2c09a831e992f0fbc04c8c969d930e6c6444ec5989a34ec0c88d249acb05746b24ead80da01ac037807112051bc66e684ef1a39173e1ce90e08b6f12542e7443987de3ab2200c11d1a390e161698384801b16dc00686f084db10e42004227844e42741364ebf850e0aaa156c64d086a0ab275bcacd1d4f0edc5594e8d9ece072a27ec4fd0ce536866d089ea824b1a64092440f95e61b3c578421987ae103a09bc219026d0a8e0c882a28a6f064489d44a1886612847ac85369d0f165c5d64e85871a1b0a2d4c5a91db505ae0b58f0099ff088c67f4e8382d603b40ef4e818a6e14d429e4e7f88da031a73ec27907411c2e12e82aa8aa71c2c2a989aa82e705cc7cb4e7980f601f41ab4e57978e395c5d8409381262f2a3aecb370eba2f3273bc3ad1635209e4138b369ce709141124e6b9e1e305a733c1c913b9395e36f8bcc9ca701dc03a8606984f1b846134e41908e38c622384cc97f72fec5d6476184a61d8270bcbcd178e1b6c5e545d38d9e174a5fdc10917f5229636b8de4855f0abc4528bac855f0abc5e486d317950abe15790949bcb04245be4dd388a611545a74dab888e3d4a605cc0b109136860848bac9adf166c6994d59823a0bb42cd81a29a172afc1548a9299ff2eac3688bae99431b444934c9f8d9e24ba64ec6d7021225aa64ac4dd20891fce3f986c298d315143574c2d9d3e1efc4184c2b8bfe180403f44b7896e1fc2614cb31166a1b6c59942dd85ba19ca481c903120e01fa081c103202d309e36c8bca8f9305143e449b7871602644db8c2080af0b2402b4c2187163fb2337c6bd09aa1a1c3374c178c5a0e5c3614c0b9e5642aa5e0c8370f0e129a49ec6971e4524e626a8fe0883316c420c46dd84ae403c7668ea488cf095c36e446188ce184423048558c7208921f4c5b10d7e09541f447058b62189c2278704851f0eb453582171d9a0a3a170c2e10701210e64f81911c65208e3c38ea30ad6199436547bd8d0e047417847038c563f2224fc39909b20b548198fad1d6e127a1fbc3b70d950d6e20685b30e060d6c79287bd212e20c2049c09316350c1e0378039006e01b41fb40c9860e032418646138b62184a40ec5e50bc22eea400cb27031a2c323e8c1c9139d1aae35f86aa8f6b05fc130866d0ad51ebe2c38b648387070c2b746ab82fe115435587930fe21e7e494866d0add070e3fa874103851e761c183c28a7302dc29c83a28efb10fc20e46eb8b621baa040c62701020a523bdc25302f20e2c36e4779812211c23aec38f13b91d6e1d98fa48eb31ebc42a474b876a0eec5804749877a2c3a399c6cf14811cc604c81188e5703843a484a88a6b)) (q (ReplayFast.packedGroup 6 0x158c5ae864316e20e8c2bc8b828ac7114c2b689d702f628f2233c17908cd154677c81de8a6f19f42dc44fd836a06f46d24477845e3eec75f4411809a01242a2852886bf3aa47778294868f3e747d08e9e807705bc01d422783c6089a18ec51f200109f60b39101025609f2183c48f1dc90a3e169903c8437032c31b84cc83bf05bc27e804e827b00b406886ee81eb022c0c240c380ee01d4305406d8d1a10342f185cd0f7e11da035c0d90a6d01861188319068e43dc09e403b8a0a013a01cc0c3011d00de008807f01ea093c35840358bee170a00ad0051f4212f2009c03308ba10b47e34011802a004c1af8383002223a40ef88bb04ae0a3c779867d0c4a1b0c41b87871d8e243c3da888e802b3bcc009841103be33f401a8061127622ec47182cd075a00dc19d831d002900de01a81df1176004c67e88e3075a0b3412b828f1de619f4312803700720c3c1c18816806b23a4008c4111276243c1478013002233f4497867503be22ec01b80391d820e6445582530c5a21b403583830d7200d401d86c3107e0f2c28388f90e4a247c2d886db0f8e1544493406b802600dc01c8ec10732077c45d88ab055218cc49340118022004c01b80391d82077c16a8307073222ec45582a900c3018449340118026077c01b80391d820e647c7806d00d6004406281d50436161c45d886d111e23f405b8ceb006e00d461c819b196d086e009806b00da00dc01c8ec103aa077c1cc8f8f117621b4471888f122e0ee40e48e2506e6086a257cceb051a38521c9cc59036230ca038c2530716141c37c8a6a802f33e41438e1e8027004c2ee85c5002e158c48f85df0029004e46784af002624d42b888ab07261c940384571895e26422b1c4af124d152e36f902a89d706d40de8d9889930bac70444af88222112160c3c51f190a3e009893480c3004c030405180a2165c2cd8d4080a335f42ce8d428027004c36240158c722482009c0170c66249c00a801319fa005c1cf863907360e0c0ef88bb11560aa40284013802e18cc009406f8336063c63240138026249a00ac0170c660052028c1df1176248447488e304ae0a3a00ac1df00d601bc1608015006a00e473e4013802624bc3708916802b01bc036805106c2005c0ef8015095e0b6c1e28639210112be1ce80510e4a12bc497891f124221b446788e3115619ec2f082c7067e0792257c639002d014600b863900a101c60ef88bb123e233c4558761124d014602880170e4a01bc03884af078a33c43198606895f005403781df044a005c39280710c66181c3578cf1220a0b6c19c421b806e00d4628405180de077c0358017006a00e431982c11cf9005e208893a8027104400985771de6086c00b895d00a2262a248c217127901462d08ea90d5e1fc42ee86fa802f18cc77980130aee15d4392841100d6005c037807100a225dc4a289730b0e18e44b084c912de107430384950bbe202474d840d12cd0146208893b1de6004c2bb872500de01c42c386390c0e1abc2958051128209ec4b1405180de1c9403886390c0e01ac2bb858709923bcc01d80511296261c4c183ef0b6d014626a80131de615dc392806f00e2181c35788090a5609ec4ac894900a22552174c3230ce60bd467840139de61c940ef806d00d601bc0388013118e217c174860d092215dc45f449183be0ba446288c3092215d446044918bca187401b803b08d604641f781951af10ba60ef84110c662322009c4110026266c3198013131222143928037007601bc0388bc30c1a18742ba89750d060ba409188df023a15dc4ad83ef08a613dc6bc87d30c921c7a174c013110a2f0c2ba897500de077c03582bd11720aa4174857712b50ba601a803b192d004e009821b80da01ac03780710aea240a009c411127615dc00983ef11f1004e174812300de004c03887250c1a15dc274806d007616142b1821b12fe184c4bd421b89aa12444418871043621e2248c07109d201b42b184910a5e25f44a488b10c3a1794398449180de01c4392860d00763a6431c84ae802713a40368013002200ec03886450b0a411c436890f1212158c474818b092214bc0be8dfe85d31c942b886330b0a0ba2257c5e50bc2265a174c06f00e218341f784e900da00dc01d85630e020ba42f2860f095e25f2174c3ef006e00e401d8e991af2398461784eb0d3e0ba42a5470180763bc446b86138a5e3a622b8c57711f112be2978d7687bf1af41ef44918aee15d42578633092112be208895d07de25da248c97307de2562208c8b7126a104435d81df00da01ac01a803b00de01c439288bb124e247c2d885711156094c314849111f215e42578903121e23f422a8f1d07451246392891f0ae222ac31481df1176094c2d886bb00da01ac01b803b00de01c424889170dae24bc309890321f2243c48484531e3a2082309c411124e124448b8725123e15c445581df1176094c35d86130c6a23f2248c7250822247c2b888ab0c52077c45d82531f1e16c449386bb00da01ac03780710aea18d448188fd07de113c3e687ff0f660a542ee86590922117a2b8c725123e15c447c86270b62077c45d86bb0d8a410c1c188e910da095c1ef890e8b9f0ed44018f4710a220b22b8c411124e077c45d806d00d600d401d806f00e215e42578903121e23f426a84550d8a410c1c188e910da0ed412b85708823) (ReplayFast.packedGroup 6 0x5ec5a347ad82f205fc4f747758eea38dc2cb8e348eeb16742cd8e9085cb007c172475188a616b40be800a84c305fc3a882608b8b012c122807e8b4f072481d817b0b4e1fd2092c2c7024916ae16484d502fa16ac261451382ba17121ecd0af0a2507960be838707b207923b1c2cd1d9d1d5e0df8a6c80e30aa4038474b893a124c4f3473793ea278424a89e48e6b0b3412a882e8e633cb481c47258e4a193c3258e048e4b377c3248de28bd70e2c2f54033806600c40168c8c8e3f0ed473b46779c6638341758d3c84f705f413d45f98bf2166c2ce8e928bf3391c2cb8e448be739d42cd8e1888ef109423b407d80fa01e42af45eb84aa18bc1ef45d58d220a5457b87fe8ba33acc795817d026215ac30c874a85db1a1c1764169842a05a43b4420b85ae082a2dcc34d0d6116d624a833c86af01cc1ab4571872204742b1c0990ab1110635e84408a8317ac2e045318a8a15045d64519888a0f74201446b82aa10a42878e8086df436c14790c682332afc1b785b5023215dc55b411982321b6c565411982320dbe3708ac082332b0c08c8575157504662f2846b052a046440287d509ee06544d9434196ba0aa455b42ad8da22eea13dcfdb028d04de1af8fdd04f502e62988ed5033a079a005c7f10fea3d1c1a04007847a0ab2002c22f00161c5405c8005000e04da18dc3b50d95088e166817d06dd07960be8518828f051c3188147044615c42b1884f105a2e044ea884f105a1e5436586670d2a1a4c5898b8f0a8a31a46a58ad71c16177419d8aed1766079402b8a9920862cba0a3c2230db21e544eb81471536410c0918b3100ae2bba0a3c84f0d96158c2e886d90ae21e5434a8693162a2e442dc8d4b16620c6c0a345d18db22e0a2aac5f30aa91466427879506d219b428c45718ac61b5c5c282230ba215c442786d717262ccc64a8677162d15c67e586d70f2a2e4c4ec84dd02fa3fca111c2230b2a1b1c15742238ac615c42e886d3044617bc5c38c691729174642787a08ae31b4c427882d177d158e2ea84e9109e16542b185d10afa1b642fc8b310db215c436545f9a0922cc22e8c5630bf21b640be89d68ac718d42e8871f0db216542fc84d50f2a1c943b6866716620e0c2b183668e4b2cfc0be89e68e3f165436c84d509d21c942be45d18bf2213c41685d10c622cbc0be89d48ba317e40bb84d5109e20b438f863d20aa2dbc2e88b128e3f13a42ca884f0afa0e6c1ce86d7105a1aec3188b6f15da2ef454c89d5158a0e8c22a868705da1fc4375852b1c162eca2fcc4e90b2a15f42ea85f90e3e1cc431d85d509aa17e438f86d90e4a17542fc871f0c621cc61cd8383109e1b644168bbb0e6218d45b7473190461cd426a882d0eda196c5768d5913a91c961cd8b7115de15c43b6471f909e1b644168b2f0c622cc2316c66705e117e626a884f0a320e0c2eac4e90b2a16f6362857c8a333b3c33386ca89871f3c3ba8687023a138c75d84f4848309042fc448d8732123224fc6bd0fd509c60168031006600bc622846f1a9904fe2ea892d027e2432102c5491c1504fe016802f10d616f448e849f027e23dc38f87bb0e76069c0bd888c827f16f448e849f027e15cc480867f1fae1c9209fc85b005a00bc30f862d124a22a401a85f7027e081448c84c304e209bc03f851918991c7e3158756893f21ac1c18395071e0e5c46688e711521236103849f091a13622dec6250cfa16f440287b90faa1d5c39288f70ae624022dec031006618942de45d9806200bc38f45d5926624b42bb87630f5a22a409190430d8a24341c18031005e175443485d910c517561c1802d006200cc39888ed1196175434388ef0d321c9431087d311e21edc01a85f708c209bc3eb4731805a00bc0be87310e6e069a3d6c57512011d8e2bb802d005e15d43628383120223dc435890d0c5e156434c817d0d0e239c1cd88cc8ec318bc82944c389860adc32c4699805a00cc8298fd10e490fce34c83f28eb71a0480d4757805a00cc82945f1871e119a2ecc2c909aa1a1c2f885d905e11d2e336836c8e6f1cdc26a87a90be11cc6330865f005a00bc0be81a70b561cd2392c4d50be11c7e3d487770be219b417845bd8cfa16f2008c0111b551c460088c2a85bf004416f435d80220d72052c01101491c060088e6c8df7004464542bf80220afa015c011005501fe008807e8df301940ea46ef845e08ec73746dd8c661c4234fc67d1e2d1a1632088548d070554287847509410bde35c82f680030674000467b8d7a24e2006c2390019189e1d986dc823f1a4c08f41e58d0a07920f1c04303c50fce33f83f28c2719fc3ad460f877e3a9a2f0c62d1d0913de34184f68233189c08c45d58c4e175229dc6d70a75138e34385e08433109410c41dd81da077220bc4e3082d020e068808288231374208451982da05bc35b43418d7e1462100c6230681017e35c805e83c7078c100460d87161fea2f0c2c91051177e34390608baf1af43d645cd8c42175a145c3050515171611d8f7886630e3c6044147869a2bba087c3390662043c0a345b98ae22bbc82382228ae31a445dd8695162a1a4c5c88665044615c422a863b16e115c651e85690fea1cec3628383202615c22dbc68720dd15c64eb8c9520523f545c1456384aa095c54d8ac7173e2fa45e285630fea3d1c3628383073a2cc43f68a3c8ac7))))) (q (q (q (ReplayFast.packedGroup 6 0x243e633819b1a452436511838f1481242651181c916551dbe0c7819118ad1bfe0ef82fd215d0aae37f876f05560a141448ce891fb0e1c1ca8b348abb05742ae48cb9ad2063c6f8474b8c8a23f20ffc1ff11951cde32287370e96126c4ef49019a8a32140ca8dce91fb27e44fd48f1832a32021b4c0f92245046608c8ac2865f0edc7c142bf86d232f2015c02b057e0f820f6c32f03da08a2022c0451a81089e6df8d371c4238241138e14899334dc2648e20808b38d41758e1080870114021803f1a05091e123826f1fb219ca45cc8b911e1232e4658d1302a634e247cc8f9035e06ac6d648f99bba06cc6c248f7917e292a2f2c5e521ce2eda11fc23d047d22e606f88b891e322e407180db19010dde1bb867291df282c1548a08900b126c24e8b4e887b10f47cf47ff900a1ffa2f2c5e5219523b60dc8dc28dd30c6437448d580822352474ccdf03623632473c60b0c06092c2e348e38356381246fc0df01c23a3a0fec0df03f91ffe77087ff19a606f46c048db81aa07f20ffc15703fd035607180d4847b08f411a823b0466397a46cc0cf099e22e211fc23f04673c0c119423f846e08fc72e48d786e2391246ac043007e3312469c04111a523167158ddf035636ba43cc8c510f1234e01f8cc2919f05846b248cd9b2606cc6fd48c38ac2230a465c15902ae053c6cd420d8ad20832464cc810c923212463cd2d0c9234c2462c8c5035a06ac65748c59a2606dc65948058ffe20140da81b31981230e53e86e114e923063248db09177326c3248c98917322e406c80e1193122e663c80dd1c5522b64568ceb01a231e2069c0d3117622e245fc49d0936291245ac8b519e922ee06e80d7186922e664080d119e9034e06c80e101a630f245bcdcf0c92372a45ac4fd1c8922ce6a086491a8907fe0ae81511a29039602380e500fd07f60ff81fd1a1122c671586491c5d22be6b086491ab90936123824d061522b606c80d3187122ae49b86d1127d21f643e85618db61582454cb75177e0fec5d1488d8c8a22321edc255106909b622283db04da17b420e486990d2246a453ca9d05522b22447cd411a3206c465e488d9c2e174c36a8bc8910b28dc36f8a409107191443fccff1cad21f65d786e11791218e0ab886290f332c468e81b11a2121d624a8b6a90e3409415540d581aa33d2436cce310d706c46c848698dbe24da432c0d501b630d209dc0fd0275218e0ad814f1b4d217e0a8815f1a35217654a82a91581216e1428289196921663278cac8acb193c6bf400f8aca159c28684e903f241ac0074855990606646e642ff85fe19ca422c043007e33a2119c845046608f41178e708467211473282331cf52116118823f047639a20c0c2370301107e20f85c09057205c0cf882a905f192c6ca48298c96339a411cced1b8606dc6ce4821832e0664621481798fa3b12402cd8b1b8a06c466e47ff8ffe06ec0d781b919851ffe77081ad03563322002c28700091e864df89a302fe273a37dca0f15d207244da451b9a7234d4030c15300c113ce6488d55032a376223bc64f16ba2dc42498baa86d335ec6ba84771aa50d9e6fe8dd708ee38021a8c6731952146a130c12313460da42798351058a26b4362825507060bd41b387951e5a1bec4e58261139d1bee2bc8d4b138e0eb64e68f9d139d0da616989bb09e61b141c18351058a27644d183ad0af2273c0bf83690f2a3cb42b68453138d1b2617d86c48c230fe4015456985020f22279c2d5137d10fe4e886df13b50506301843f039a05021d6c18d13950d7637089d086a30b4c1a8835d075a0edc1d789bc875b26ac1d8899e86bb0b4c1a8864106ba0ecc1d789b086bb26741d6899e86a30b4c16a89a113720ee41de89b30c82271217bcdcb1b92165c28e8dcc822f135c7de8116856305fc3c38ec71ff63a92156c68720a100d636780350da60ac47968841109e1a7c41687a105ee0ab45de8b8f175208145d942f78da21b0431885d319fe2e445da85491fc90ac601a86d109aa19fc1d190390ad205ec30886c3106e3a8c41687a105622dc43188b6e85631b044e685830c6a33fa01ac3bf0d9e00d42e98637159100d617b86d10da60efc1db83bd10fa00d42798b1517562d74563892b16622e4482a88090a92353c0bb85fd0d661ffc1a886fb15360d7405382b104f207ac23842f78cfe1b2417b82c50da20efc1db83bd0756201441b8787207205dc0bd8821102e0e045804821877e26ca40bd055137d201634f880489e7143433f86c905ee0b1436883bf076e0ef41d58035162a2b1c59890550c7a20cc15682110c8610145b840358da60efc43e867f09aa3e2c01a85f707c6205c4108deb107a1ea4279852b0d5d208631b8a7e902f0efc1de83ab0c6e183c55b8ac1155e24641379056900b2ed431b8ac28fff40e47878dea86df0554287853c8023011c008416182b6057c0b08d3882c7058c1b7810283d716fc0f5867309ba14623fdccd71b7e06c46c247eb892a0bba3ebc3291d6a1e823eac4d30d3640623e9cd271b8a066c635435b89ae3e4c3f887b707961f4a04dc09b06b51f4e04c86230596414c32783e3194a0992172c02105c91f3e0be8ece8f9b33d470d82871c551f1e22981e48aa7154c51540038632000a3dfce030b3a37323ddc195032234f23dcc4330a7d1ed63d689a510b2289a3d6c7ad1382) (q (ReplayFast.packedGroup 6 0x1bec3648ef68117063c1c94039801a17f42a785450896023405f80e5094a10ec045803881cb00342a78545089602cc07280391dee037c07088651b3236fc48b83710f4103863278da5061e372c0dc88d70f41037e162838301be23e4462886507560dc42ce89eb138227bc3d688ac81bf193c18789cf1396274436c89dd0b123db44e4408d801a17f4046846f0b8e09d448e8ef6819f226c51b408d801a17f42a78545089600e405f808991e2268a041c6cd0b2101ae0bf88ac807310ec0468368801b00e40068645119e00e404188c680730034322808310e1003e16f8038801b147c0358505001e0fb4458800d02223bda007c08300d6127428285650a8e13742a1885912b61c940ca800f03b2217a035c51f00d60fb404180cf00d6211c2ab80e1093a02243e640cf8a3e033c28b83ed1162037c282895b0019037e24e80cf07da0224041884701c2037a044c8b110be06c40d987071fea0222070c5a90af9037e24e88b102a214342b281f90e4e1d0c4618707031607f41b381ca819f216428b808300d614142bc895b0aca1c940ca856080d7216428b8083108e156c45c895b00d5020e0ec851f010502263fd892081070a8c3c6854d0c8a143404488b101be020c067864b01c1033e11c88c08107191445884ad010631e46df8d3703f21ca439687090e2e1e9407e80cf04162364718846908e6120471382191c5103f68b2845b099e13140758473222a33aa041c0830c96373a041c72f01b603f4041472f8c96321207ec64b190a06546a240838c8a192c6428d4503f21ca439687090e2e459486e845b0552133c04180eb19f1037e6d4864b1b3102263c68645001a022407080df035606c411c882881bf1914070882f035a192c06f40e1847203a206fc23919a102263c686450a9a0034256876e801b143424e83670aca217c0fc872f0e521d4c3d180fd019e037c07088df117207f489681d3011217ec76f845b04b23a2c00688c881fb1274286885f01f91e363c690ae8edf268c43288b31146192c3b748b3833606443258d309147192c639489b8db2290a24ec8bb11650a8e28b895a81fb03f40ab82a280d722c4286885f0e4a064403588b302a20404151ce8d027101ae45d81510546040409c849d00d5136e45184db113508e6242823891d337945d648cf92b21312438ce410b12254242fc51f10e11fce5d6810914c5043e338810e8853055c467418182b206021b7c42906dd0a8e06c82a28e6b0ebc39a45d98d0e176209ec03f0279101634b84048beb053c2fa4111822223a209dc14f0275035606f80d481c7055c42f401381ba004a003c0e3000d1e0634087f285270ee414944eb8f0213ac66381b319d5256e6008186865f0cbc58d42df8ce60dc43ff4039879e0f3401c82de8c1f3adc30783b3166d25662c4853092ab0e7c0e945a982de41d41cf85a88a63151461388110a6101ae7b0806a92a3309c5d688a517f508e60758e30846708cc11c494f98fe0974706409f83f21ca439687090e2e027c154808290eb0a1c647418b864e022c02a839d031503fe69b80ff1b7d20164028874817741f405d8c609297277436c89d0929305e40bd8b4a928b2d8436d8b5e9283112c78a482f905e3612456c4d51d9d0e4e0cd83928417082c456493d921a268a002cc7b186a316c0028c76927712544e4490f921e06440c78c4a824b1a0409248f1861e193c432430f91e234b41878dca91e323c4187819118a523c64788d409273190415d493587160e3c54f4933970e24be36d8b84925b19041124925924a22c2459c8b31b5d249642c819b0ac923de19380f491d3022c1ba818285d30ba435844c991ee3912022c4c90c9e011246dc9a3141e28c451a85ab1445232672e86491cb521960378c508f9b268c1b3c8b10e4a0d9c0c787cc8417037c43240538416014c05248c78af221f20fec1fd11b5010e021891f03fa0352435cb350dbe2caa15fc2bf118e06b443548c799c606ac667487590ea2d5a460ccf91b9e06dc6d4486d90da2762438c8b10e4a06ac43888bb8c9e2302438c8b1118a192c43848b78326063c6b648599176192c42c48b38c9636e2308c8b30bca1dbc30888c69167232445b8195116522be2d087c48acb22bc325856490db1b6c4ed45618ac2280c37089f683c736646df8c791c123854080808503c51e3618186b08ddf1e3447481ad0356332a252c0e9124a1294377886c806f011c01b492784e611f2267c447099d21c64388724924b193c07449219a12192c68747fb8c9e341a377c1ad0356193c66744a58c9e0afa074c7fb01d206b40d58cc681d333ac0db8d98806f03a401b42bf9b4a33d40db8dca8087247c25286ef00860afa438c1ab1b711f36457864d0ac91bbe3778e350f9a011443843678e4a22c448f818f0c9635fa021c04302ae063c1b38ce2923f377c6ae818f1c5522c677188b0840f081c3b4491d85f63f6248cce451b4a06e46e549179c4a06e46df48f7994e066c6b8482191ee2084624819f1aad23de7118c79034234da415cadb15c62b640c68af09043066c0ce8c92902f1dbc3088d3080df245c0378191189118460cd8c72861f063c0cd8c6e80571844015420b84160c3a11fca3f0db6290211ec8bf11ee125452c40058632001211cc23f047a395411c8e7a8e8f20ac40b88210e8e347248bc06f1a41) (ReplayFast.packedGroup 6 0x26454747a59a162e7a3c6c8fd15b60e3c579470d8e1a2f3232ccb5d0daa2d7a2efc5df16a9182626b84d516f101de05780b1018e249c011802100ee01d432c863108a218223bccae3170a0cfc58545df95262b9c2ef8b7a8ee72da424a8b548edf0aa455d4765815e07cc05847539ba615b2303c6071709080604c845304011d2e1cb8a9c8e6f2b9c587833f17411cbe41e88410f521ce415681a707c61de2394cbc10e051c361ca8af48e132e7c374c6db1741026e206809a8d932bd47e486bf8c3e2f1a070c0e116fd185e57f8681183118465bc88011725182e12a85070ebe1e1c763883a8a0b05f428284530015181e36a8b828bfb114c2f5838b0b4d046608c8ac68bcb0e2c549411982322b222efc6f5173509a631182a904a609a22d4c5a90a0d171627a86a109c5146e1c382c90d0e146a2d5c3870b55170e36a8ba08b531d9479343df87be169e32e86690cc619ac28d856e8b331b3c5d045678d9e2cca2b2c33b0bbd15864468bc48ab71b44598454f8cfe1a04571454d8da22e7a044c3870111150e2bc8b7c8997132c416405f89ae16cc02f453b8d020d0a298c84b10921dcc33d433984860ce228dc6bf0c2d141626b870c8a0704540d34195921e065227dc4fb0326065c6a244fb9a6206746e744cf975a20445d544c79bea22dc71f4089876a022440144bf96560e2c54a44ad871e187c24ec67f0d85124e42e8baa890f1f4c3dd8c7f031e313a0cacd3918f606546e044818e4a22c40c88858848b089c0cd8244889720145d5420b90fa082a223c0e310c6350a1f7c80516e2124c5ae42ff8bca2ed440e8bc284ff0bfc13f43ed80f601cc2664087810e2462008c8bf002106e61f68dcd1c8e06e46d343d58b360fba0ddc3d51c8e0f546e681bb19ed086e613821a88770edc59044178b2e33d21f7c5971b95021e04381af035636d2043cdf903663642042c087010a30fa1f6cdb711990f561ea8dfb035a34321f2c59d1c050f560d781b519c9016602c83d5072e0e3c54443d595520e2c5a6405993ee01644d7439380f23ffa1b4c3b7077a2c121a9ca9707de2a2a07ec35501f90c6e18d8935150e0e5c59a431b937e26b41c689da85db01ec26342df88fe1f0a09ec71302790ade5d78b2b07122ba215acb3102fa2e7a151cbc3162a0cfc5774271814e12fc2384245848a0a141448c36848b21d461d423984720a141448cd4847333741438dd4844f216c6a882871975086e29d8bc281d703ac10d400f801e09e210ccd8719b206c46e0420b8a962f120fcc3bb03eb1a442cc41e98efe1ffa0f1c6350c6616420e5c4d50fb9062e3ff8a3c81ff1ffc448407f856a0adc03f409f813e18cc0c58545000644a41c180fe8317027c319818b0a8a000c5c1418b813e18cc04f80031dee0b145988b9f070628f403583b3205905ce4a78e2482a30f8c7c5409f813e04e631a859082230edc59a41018c6e0f3a07ec35300fd03ee0df8a3c813f03f42a280fb00060e0c04f839b01ff2e0c5cf89d7175628f40728aee813f15140018b8316622e7c4eb8bab147a0edc04f40fd80062f1a07dc00320e2395a078c6250d1d039608e85a681c3417c34f8a96813f135413d40899d6a0c6a041c69f1e1a20b201bc2c70bbd0046527849314b9000e0018959006d000e01b8589006e000c32280110c860382008c083000600dc32283830c860aec1cf839d129602240088ae881131b645c48b37174a16ac57a40378b22147c28b80830112000c322817312b61bfc01b85430a8a15e4281892701ca170431c86110e6e1d2c4d18db911c6394201bc6ff0b22145c4ad800302e602243228037013e0384139826f01e218e42e186111b421b844ec40378c8a000c04185910a2e256c0b9851f0a9a153c49c839f073a00dc1c186cd0ffe236a078c63d1281039612780f10b8e19cc137891c81c311fc1f2856681bf43b45d8409f8c0a211c79d8566811b0ecc80340898c8a000c22384832151020e7bd887c80070764001404589f6193c6fc8ca7032a35c2006c4dd12b5000e0068003008a140c22586450a62018631c88e6808b19140068003089603ec03c860b0c722542021c6e1147d00465958b990b562df2007c79b224900160fc813902023472001c0030a8a15ea001c00d0896001432280030c0e18ec322844b0022181a001c2a3000611a43228407082e00342c48067089612b428f8487019e1ffc28b800e807300e46798da3036e372201cc03919c206c46c74039835a06ac6664003800a0034322844b0006181c31d80118c721642001c51f001a0914125822b0a8a02fc356850d03fe004423788f70e0e129446a89a30006147401c891f0b3a28da01cc69d0c9e010c12c88ef0c82033a001c69d008a00e46cc80ff1c42000c70a40398d3a193c6d28e3500c2386a008c2a3002222e42a2800d017e1ab40ff824b04e209141158075000a1294059851d1dee11c406f916101c2011401183d5118a21946cc8e211c52089c7048e1503c6109c0fa86e88023151405f82a30111001628f82a3001a00e42fe854f002200143ff8483010500167bd8545017e003401c84690b8e17f42a780110c8a112c25685ed08b61ab434e850d13462194046878f1d5e00142e281e9096224b42c8400583fe082c002809f0a3502364d1854f0a8a14ac5188a35112201fc2588a2f05da))) (q (q (ReplayFast.packedGroup 6 0x3c0fe81871fd60e6c26e857c83fb1f14007818707360aba0f6c4850989062e1dc83b31605044e06587fe818721e404585f51d5d005e007839f041618cc007839f055d003e00786c50065003e0198017001e0e7410982890066003c0ec839d0226005c82d86410c660aec73f80c30af2005c73f835903b207b40c587f30eea1f7451e41ed857606fc3ee88e903921b84453885a81871c1c05880af00e6007c3668639028a030c3ff83671479044e00b80330d8a03d4089895a802f078c00b8a370337010c51e411991de28f2066c0cd062e0c5462e8d830322365a066c1190632323c70c81911ba9005e00b81fd218e07640cd87ff03c6133c320863f0199066e0ec81fd03c6005c00781ed041642bc0df9043099e13ec1bd83c706b20aec0cd86a7153a2bc44538391088507b60fe81ed001d07f60f18017001e07643a381bf099e1f7422581fd090e0b8431c864120b608a41ac8435032a0c543538b1683fb078c36684ce83db0dc433985010bb506be36282ae8337131c4fe418b941e28fc19f8a1a8233367c62f81911b1501464218de6802f00cc362834503b2003c1ba837300660e740f182190b22163431c8ef70ce619043b284dd0a4a3ec400b811902be08a41ac82bb03b2062c02882091249057e19c833282330aec24984eb0fe5005e15d863903b2101c20a892d0c060bfc29e8017023101460ec83590eea01442fc84370336057c1468e1b104638720cdc6fb0b3a166c1758e6282c3132444784fd116a066c61e400f8066003c159414188da06bc4768d9c82130f543df406182fa28d2007c033001e1b12019c1e30415003e03085db00c242bc86383a50a0208642c8858d1f5e14a403d80330c8203340074033903a18e420e400f80c2431c85781e303da0e942bc82190b2207cc2c68faf08fe053403c85010a52041c33985090706096400782dd0c7207640fe84090b22061c0a0892d083e456c0b084810466235408480331e65086631f828883e705b47d741ed83c601841d28483102104260c3810882bb08644118dcc821316340ec8109145e28d451c8a2d1416288c60786bd04ae3cb43824109857e04241f2859705ee33dc0db8da682132dac5958ac10c4e2e62030c18703b2078c030827304ea05740f981ed08de171c26786390c060d9c08441ed82ba15ea0d9cbc317222eac15a85330f7d062e15187751755057603083a503c615e40f9870704ea09cc12c82890c8218e431f86cd0b1a1374339818703b2062c6a486a5039a09f40f683ef03b205740fe81b306ce3aac115891f03b208e432a85f90862393c72582aa84731ed411c8ac083672eac0d98ac68317000c28f818a8513078c267406183c60e940c381d9099e018418782890af60424327864910ca200412784710c723aaa084c1d9178604248148b8315de0ad42004289874a15e40ec818703c6018418784cf0c7e0fba030c4cf051215ec23480611002170431c82fe80c3112403044af89be162472042898af2120c262428790460c3a142c7fb19d907ce24181f2844f08e40c78226836706cc14284af0b361c8a142c239044e0a14144818f19d106ce2f981b31d12166c71241b38472089c143818f19dd06c60bc8dc31b1206c466d41af836606bc6c4446d9c7236cc0d58dec83e711b426240cd819a07cc06548238d4e3a1a32ac65500a1092e411824b0326067469048239c46355c0c78dda8e471c8c6af47fd8392208a11ec23d14e51f7600188ae89f713ec42a819f032631c2352c58d09ba1ff46a445e9978604242f4817b02f22d222f4c6a50b2e1a9c6f44447888e1f72216c42d0bd212a229ecc9b1ac2066c717441788663d6c29e415f882e057a42dce2d0b2e38aa42ccd5f0b3634da351c3a10e8d09c6351880083d709c40f58278909713742bc90f904da33ea422d0990afd20f608e83910ab120ee2a486b2905f1acc04f86c490532bc41c38b32903b008c0138127025a01cc2bc80aa899f086c26743bb96160eec55d45619c2e174c2b0420b90fa082c5d543fd87fa142a40bcc6d1a56066c6e4444b88963ba21f2c59d0b3632ac0c883e4902313141f68579025d200640b89008ecb13742ed46b5861e165c2ce8ee88cab16742cd818f1c05084e3b28579025e04b40398212898f19542638c7a8cab064c0cf8c66898f06646e04447850a131a117cc991bbe06447154155847608ba071c0e302a910d621a86b4855721141554437955e29c4564410982122fe2218c02f006234ca0aac863088e0554689416182c210dc74e84311d29112e2258c55032234ba225c19b031e31c221ac435188e064468f44358336063c631422f845e1952125c24b1b7d10a6225880082c310cc21a415d885205840ae47898f1238f227dce3d09f637ca0aece3702b205746a1415f987e057c67b4435885a10d474c4437885e10dc74b48058bda1702401ce391bda063c6b3415f833632fa0adc15f1a76056c71e415f82be055c6b54801919638ea3c4c7891be513ee0c88ca2898f0a24680424b832e34da104c24b0411112e2258193033a34b2225cdcb032e3502122c4fb098d005e122801687df0fbc22547fb9972063c66d453d886614f23e7c2cd0f9d1f7684f8d0486af01d41ab47cf89ae1f3a044cb3917b2022456747d38dae2e123e6c38b04aa02643178ec2884f109c7ab47bb96a2) (ReplayFast.packedGroup 6 0x2c5a18cc39f179a0c645d2867502f60d0c5b14319980e2f9415f817b0c563cb41a188410c2e3fc418c439f979a0e7c33a83b50c561b0c41b8787057e2e921eacbef17a62b440bd8453204e419a1e3c17b0686197c32d876c800f001c13243b597c22a9c73582be873f301c5558be5057e05ec04c87f50e76140c6a443978e962f22119c23314610dee504839714810dc652183678e6628fa1b2cacd08ce2cda19cc17b05450cc6169833486331b0c34f867518210c5e17c85810642137412890f8836706cc3ff411387a21acc13e835702250c561d283cf0c1e050486d880285ff21e427786ee81c31a7c07042fb8dba1bf2146c28d0eba0d0c33e8bb885f3000417bc6350b250bae51a8b9d17362a4c3a4882d0cfa3c3460b4289a0360a241a142aba0360d0c0bd8a32800303ec000886d00020aac5d1856105d60aac5b082ed88a6161c2c28b75172a12540368639177d0bae5e482ab8dd21b6c15542dd964e0cc458642cb82f62184855856d08a62f3a15fc17b10c242ac2b6845317aa160c5ee42ab8ac2161c11f817b128a2dcc3a984950fe21f04802864115910a9e4248453100d0a8e6e38dcb08ba318204dc6bd180a2f8c5f98c1510c21884229869701361fc214bc69701350a360bd8552851305ec5344001800203ea143c1bf14f109d60df8a7a80031604000850104a20c82131cd4b04a305b417c8672821f3fac7d740f9876e047a068c6d114822c645d18b95077a05ec08f4001800216046a486af0bba066c2c380c38c720342059c641136500062c08f8509c23524274826306421abc13e80b301c6094434e859501f2161c087800104e209d418787470896193c21983a50a7e219417387e10e3a030c14f8ee4821f09443388187068a03d48348641021e0a1c3668378850f0dcc0b0864f09d60aec1cc82de821f0f14342810e84eb44b411c87ff053a3c7a138c15d0c820aec26c82de80032b5c320905b074a1e340638747085234946e18f1f0c9e000207cc5dd09a22d8c5e68593172e2e947ce817b0fe21ca47a18af515ae2c6c3218acd0c760d92059cf850d5e17742688d490642290c2c38a410c3e28cc51a8a2d1ba628bc7ce84950fe23cb416587c11e86206c420809108f220c43288fc9016628ec1538a0f0aaa03e407e42638b02352436385930da22e8c5208259972a05ec08f83bf0c862b2a058c271089501d6058847d00ea096212dc38f166109161b3825b048a249c400425f890e44b43ff425b8c920d9c2148927061d096689680af054a0084785423d924e08e689681b3094905760df88f1225a06cc0ae4233947e14bc519422b93460edc4df422993460ef44dd421994be1254529420d94820e5450741ff8f1a200a0fec3b5137d07b61db8b24836f09f435941b38292179c0a541af9cf23efa0cdc0ad13b9057625281be829f2e1c3688b82828b20ec417405380a60c2209ec69707cd035e06b868282770edc3eb41298d9e276203ec07d0585027e2a4809e81d3252c4eb40d1939e27544d189cd07f6272205dc3bf134502b605680b5837e269a056c6d113b502161c5860a8067006c0328128802f18cc0d7800583b2003c019800507360a240fe80170af202142c480b50c6602ec4748109015a031e0bd8179165102ee3208fa2816b211c32080ca810b163426f84850c6a021405688e90dc204240bc8b32802f15ec14482190b12003c019800512aa07f481e82fd03da0c3c31983ee800b00cc05a8579001e0e6c14481fd002e00143198e7f08de086405680bb02c609f4292851f0e1e39243cd81450b8e18142c583670bd102b60cd87f2810b137c0d94005801e0a240fe82190b1200140b1827d0a4a147c38781951c92112c0a28823018e0c3a002c2890432162401980b50af2003c0fe800506060bf418286ff009e148c0a680bb0fe6031c3ba810907ca02b40428ef51c9a384c67b8c831c9e098c11b813c818f18cc1f640bb851207f4052c6cd0ffd001601980b50af207f40528005089628fc29a8a30815b1a9c51f4005806602d42bc80a50fe60864286800f051207f477b851d05f60bd40ca81ff015a034c187859d1d5e1e3c002872d0e2e02ec23a84990406383a056c633095d029610c850d001e02d422d81fd05ce21e40458eaf0f1e053c0db8c6101a2029417a8ef70a46112c40b80ad0dde11a415f83d508ea2eb429a84a0815b096c210825e814b07f443c808b1d5e1e3c0db814f11a600bc10c850d001e02d41738195014a112c0ae86a7061e11a437784ef085e02b412d40a583fa1e3c63080d1051200cc05a8579001e116c3ee8ef70a3a145c17d88171b76023c11b80c7061e029425740c788ea109a052c2d305b211a425c83e10f92019405240b5801e00cc1cd828903fa005c10c8589016a18cc05789270162031c00f8073027603a42928e49028903a60748477057d02d614482190b1207f40078033073602d417e903d0af502d62868017001e0b9c2bd84e909ba0a3c81e879b05b20bd40ca813b016a147c0a2844b05da0a1a05ac7ff016a0f2209dca23146e282451687cd146902d6140887901860834045871b0e423abc3c787270ee206dc05a813b18c236ec18c8237086a0a5c385886484331f14144420d90f2030c045871b1d5e1e3c38981b7041a3182104c635099d07b67d1863703d90046008823c83fb)) (q (ReplayFast.packedGroup 6 0x12341cc84d917720324193862503e203d452a84708187068c1eb81c70859029e5d2806d0002290c2b9817b018608145c487a720723cb44208aa100fe1c3434f8bb880ff1abc35985ff06aa03f403f80a703d5030e0bd8b8920723cb442086c90d5e2f1c0bd8b8920723cb442080c3095a2cdc7f584d9091a139428c80c181ea11c2036c06d018203445d1836701a205ec4468bc9178a2e5434483c710c103462c986d10d9e18d45e140c18b26223431a8bc6813b19d433f8bfe80db164c31a80010ae603040688bcd174601b456b839f02220272068c0d10a9a1b4451e825b02f63b5c3f68b3081a32e943ae8a43023e3cb442086bf093a2e22060c0c101a22e8c5e6859304b20e7a068c0d10a9a2e92068c0d10da203ea068c27501a220dc3c3839f023f05ec08f40d18c3e3f2457a40c18b262b5c0608125050e03445e64125824a2e940688756824b049406880fa824b030c12f411fa07221845fb40c397121e9c55040c1898202c632183d0813b0274514818914cd02760bd811f17ea2d1457e82c9070e01aa036c06d1452299c510817d0762047a036c17b06d2047c5fa8b45163e13547a2405d8a623b42000c58100021614036800100ba21b404dc633016901b6000805d206e161c2ee80c28003160402e806d0002026c2c1809d025227c450189c313d226a43448342813b0c64503409b800201b402e89db0252027450340018002026c2c183d48137017417b819a80db017418b800100ba13fc822830d13ba08a40cd8c9d139e271c4e689d509963e7202ec5810442161400084ff0a1208842c381cf00ba01b40c3809b1c920e943c6842904c618cc10c89491bde11d45ba409b844218cc000822100ba01b40c3858702b6030431c8949030e14240e7809b00be049440b8bf3182a1034602409b830e0f24058829d013502c6284874701620e920adc509206e0c84654844502ba03f417a8747085203bc10c809b84722f12036c00109fe411402e8001044218cc036809b018308fc53c409b837e2f244a282ed174501b60368509064209c4520406d8b0e13fc284817706ee18e4060806d037e25145d182ed013503061a29037064219047f5895b01820b7c13b83371db22082036ca6f14ee29e410c8a6714be29f422a806c80bb08842c3800109fe142402e818702c239241d284290c66056c0d98945092a0dea0adce49074a1e343a3912d02b61e243398641062213a436385950d3a0c843dc81b706460d3c19287e70ffe07fc78f8799088e0f020b0c2210c6601740b08245047e06ca122c1b30db62e845998b1717260e3c1d787ce8367096c5e18675173e0aac5ae40b189fe14243a380b1074e1e6c2228f1504f10586000805d030e142481b8321195211140ae82f501fa1d1c21480ef0496193c07d415d874a0b941ab82be824b112c05886a7088a20340ca40b1848a02c45e1405fa25a06ca02ec00104420174319858707c6017c11f8a3c80bf06fc36d894516e617345d087b30f0e0b2a02ec001044213fc28483e3206e0c8432090451fd632a42ee82e30c7218cc2c383570196423c16f805d02ba06fc1bb80f509d6193c0b0405d8b0e017450e8a1f162a017c2e6405d8d7201745238a491422283452684d702490176315805d00be17345368a1914ca0e543ad405f8f661edc3c3883f0e06285c7ce8a1480bb161c02e8a5714b6284c34b805e87cb05f42fe437181321d82110c22106e20004110839f0c6a16041eac4ff061a164a10cc21914f10e7e5218a3d0da2290212fca4301a228f2110c581073e061c11080010a1213fc1f28637079e183c243825f225a06ec30783cf04fa19cc16283d50d4e2f245e58567200616621eace331ac6063c6f3439f873e1602146c12d025e009c146439f8442000427f83d507ce0bdc2c19045073e024a1f3c00109fe08841f2c30d05ed0f5600084ff07aa160c822830d01261b3c5d08b1716e605ec6058ed087ab0bdc110c00104420f542c043e187c22bca1eac3d512922d845d18bcd166a114c08881e50ac215b45798ea107c32b5c58c43d589fe2d845d18bcd02f6114c2b68f2d109e41141daced116310c362c18d4b18d209f41368528851b01ec1ff4221800208841468580857f17ec3a3428d8ac214240c380c7051a1b44598825b203e2e7a146c0c7178e2e945b1875d166e0914146853b1dae30242df8af50ed22c6a110c0010b0206fc11086d1174908860df861f0da20afc3f88f2d1f0e1edc4208fc90da22d8c368861f0a120f8c229845f08ca026430f8af515420b541cc848d061a2ee40f8864904410e164548b9486f72c8c1c78b7316d219d415542638e8e44b4142400184c618cc00042f9818e01860308a2284c7160417c800104c60c5e18b89da8687148460583f6863326ac3ae8a0513c627cc1c289c4862f04a44ee409d8eba28144f189f3013a27b2131c2f709ba098c87c42f986320be40008581062e24f4106837b0686130218bc2f906320c5c00083b5179a2e8c5e48b610d1205ec229856d078f3cb4427906714010ed62c084dd076a1b3c3ae904501250ed61ca838f07062ccc5788efb06870a3c36e431986320c5c1b38a4306330be418b80010b06160426e831906860e7e31b8ba302f62f2434483d521563cb4427906715950d0e2cc817b1dae1fb43678b730ace2d7c1e383bd208a) (ReplayFast.packedGroup 6 0x1b2c27684ef0c5a2bb2070c4d506e20ab454040d18f762a3c5c182691e4e2aec5b28ed10b062c2c822904b20a902ee51c8a090dea283a05cca8106a60ab2056c035174a15d48218b890d8a0e0c1cd8a4302f62bd408e8563154101b65eb8a5116762f7c26a817b076e15ac03687f502463d1c1948af8813b175c08e85c480db29440368aa50fea3d1c75e40938fea3d1c820407f84ae24a4335849e80db2f5c528903b17bd00d62d1800180da273c01a806d0002268c2b985850166272c03f85390c72273420689d480ff161c4e4403580da276c036800100fe024c01a84d5033618c404e89c913aa1a443b681fd0c6e26ca01ac00100da01fc04980ad013a18c426a89d50d2227243b682290176268c4d9879d006902762c182f6812715cc4e5407f93ba01b60498ba3012628d403680010ae6024c04e8b7b0c8218cc5948abf00fe2e7a04ec06d01b2024c51a800100da024c587858716d219042b9858516f62e2c30d813509a6103409e8217157d024e0498a41012601b40008573013a03640c3890d08b616542c38585146202e433f8a33147e08cc5178a230d1a045c22a868f02fa102c0e5861f1b9a380c08d872a817328c456b8a230b56283a053c63314790276049806d000215cc2c38585146228bc1d187f11e86029c320809c814f18e4036409d9466286c50584911475024e03680010ae6024c068809d0b0e19042c28bc902f6029c3fa8f470e821fbc3d48b87166a2dd456580b91729034603680010126034406cc3c508360b6c1e285850c82416c31c883302be0e4c11240d18ae602740bd85870b0a029c3f787d9172a2f245c382a1163102760bd85870b0a029c3fa8f47013a2b5c32080c10f1a2b2c0f38b348183190482d83c505b618e41a288330486034204ec58702f6029c3fa87410b0a19040bd8b9515962c645ba80b707723c62049c06d0002024c2c2809d0ae618cc304817b0c8215ac3fa8f2d1e8e21040608c290be212b4563409d8ae602742c2905b2096411204ec585013903064998b82813b05ec2b9809d21561fbc3bb80c117262c345bc85110f4e2b9454884d90982412c1bb40c18ae618cc0bd90ab0fde1f640df8639125e1b6c58b87d5177902762c38b6702f621843f787d916122dcc1508b64812705ec03686c7000215cc22d85950d3a1614060818701262b5c3c683a51b8637c46f981c7086618242a7856b1e5a2104361861f0dce1d6425440938c72161406c863302f642ac3fa8f470b0a0b74320817b21561fd47a387f10f8203842f8809d012503860bd90ab0fde1f640708ad315621f5456a40d98b0e03c431980d881e32fb458e8be707e62cf206cc17b10c23cb44208b7116ca12b459140c18b0a190406083c520b60b6c31c841b1066057c061c3930d0903062c28587018203c431c85850ae6030c04ec17b215618243f887c1200a02dc04e8b8f161a193c3248292813b42ac3f887c1200a1fd43a087ef0fb2036404e8b1281e318e432080c301c305ec85587f1158a2af406cc61f08aa1af414b40c18182030e31981be8183190431c8ab9018603045b340c387722c22060c17b10c21fc43f78f2d1e862104584861f1f9204d418f8c1716de2b8419580c2813b0ee432b4093965e2ad45a1840d122901fe30f861280db01fc5d1807f148201b403f8093000215cc0bd8bc9170e1a2481c8f2d109e1b548338a01178901b603f8ba300fe024c03680010ae60274520817b0b06029c3fa8f2d1e8e213c0888b351da2015c1f0409d813a01fc520409d800215cc03f817b012601b42c180a71e5a213c3fa873b0fde1ea43f887c10a1a165406c8b7508aa3b4458c82db15e602741d583bf07022e1c56584d5023a0ab41e183e30706068c0da80c108f613940a1902e813b05ec34e86cb105a199432d80e1023a0ab427a8bbf013a18f456540e1829e18c45fe40d995ae0ed2068ce730d6d029e855903917d5027621784550a7202dc1eb841303861eac3ef836e80ff024c03f85990002024c03f80a70ba615cc04e40c396da1234546409d8d9e2e145b983a306ce3cb401a809d109e0e541cb8567081e13041d5882d0c622ef2053c58300d9020e0d381a301b21f8a03fc00100da15cc2c1808300fe24341cf8205018501fe0368083030e00040498573014e01fc3c68637062901fe56b807f0d6609f41e6831b074e0502053c54d013a156a041c06d0b0600042b98083073e0814053820d018728d451c8a3101e228ba053c2050ae62b5c7f5807f0d5e139428c80c105f5020e03685830002024c2b986d1037e081431880a701860344041839515cd020e2b985830da206fc102863101a20b6c070838107562e6c0418b9c81c315cc36881bf040a2dec0bb86b306762b9c5cd811d0c4a1a7c3c0866d0e5d03460688383072a0f0c5708aad15da2b8c1df81f481a300d40688f2d10821a7c5bf40d182f642ac5b240c3818618dc08940c38c6211343598e790806107406084e5021614a2053c63115ae3fac03f84d1014e0e0c0618f2d05d603260bd856a8187210407040a785aa04141bf409d82f64082049cbcd0002029c0368ba5148615cc4468583013a116c2ca817b1712135481c87a70fe21fbc3fa8f2d1f0e1f043d4873b1e8e21045e3809316ee2a8431b8acd200a14e42f88b3705b603243868af50d3e047406182ac8193)))) (q (q (q (ReplayFast.packedGroup 6 0xd0455b856f183e094c78e407789aa05ec04c8587037e1fac41e8ae080db1354821904715022a2c25a87f10fde1edc3d4877701c202e41f186c500e2171c1c1905b03e22a0c16387bc80af05ec2ba857720862e0c5478b5108a61cfc01bcf270f5d001e01a8057000e00dc4e7803500ae001c01b85751f96268c4df817f13ba1fb43ca8731139500de01b8a35006e2e940368b29076e048c57383291e8e2144318882d173901d62ba8b7a80db15d42bb8037174a3f2c5bd8b2915262d541db8179030e191475e80990c5e09544db87930c1a01d43db83cb005e13bc48885071d6211942308235062500de2bb8575006e290c0368a31144628b409185950b5a1fd439d87ef0f5205f426a8a0f023a1a1c1c3851b055a156427a81a30d121a4c1f580970fc501b65168a2307ca282201bc57702f600dc03690390fea3d1c03b8123010610ec590832915bd020e0bd90390fea3d1c820817b20721fbc3bb87a909aa2b6c08e8687055a13dc27a83e3165a3e2c81886a7166501de0bd8037030e01b481c87f51e8e1fc43db85771f961fb45438b2102f602641b8809300eb31c48968101037501b60bd85770aea01b40918075019215b43328453065a18dc04440758fea3d1c5718bd1164901b60368b3915463af41c587951e5a03243328fb480db05ec229856d0fea3d1c0f68b2518422a3a01bc57716c62e347e5817b096a1fd47a3863706c9001e01a80570aee15d40368007139e268c4e589c72086411c75487f11f0e00dc75489b51d421fc47c389ad087227644e989bb0d1201c482a87f7136500de70589b5135a10e44e94007806a015c0368577000e01d45aa8a3500da020c03b857720862a4c1c890470aea177c5d080710c621a245ce85b3013a2afc82a87370e922c3c41683e9006d027635d906704a62134278863516d1020e821807715261bd45cd8635040a164a03bd04715cd01d602b803500da001c2bb8075145a13540648f2d109e18c45ad869120ce18dc55b40758aee410c82385750b2a01d45048a0f01320e4408e862f0d0e1a6437a845309aa3aa417781cb0fe21fbc3fa84330f6e0f2c7a187770e760dc40d483e31472171c2a0903103e2136c289826480eb114c26a9043208e05ec06487f10fde1fd43db87a90e7601d404c874d06e2020c03b8aeb072203d203bc6c500e20e0c03b8c71012713bc2ac408387c61b147c5838301e901d626a80c90fde1ddc3d480751502047434382ad01722a740e583e30d4e40c203ac4d501921fbc3d48a81055a054405c4007806a15dc2ba8b51006a15d45bd8035208615d45188453208e05ec2b68f2d109e2b8c0038b850d12419c31b8aba800f114c0bd856d1e5a213c3fa873b0fe20f2c3db8f870d3a1b143188383027e2a3c04c862f06e2118c0d283e3038a3e2c4828b8116fe1a4410e81fb20ce001a036c5770aea01b44ee4071889a0d14228406da086411c5218b89174a2d8c57a8aa102f615c202bc035015a027402b822b006a15dc2ba89a3139e271c4e589bf102a199c7e5806a80af02742bb85750b2a015c5118a35147a28c4516817d0ea216b426a8a090fde1fd409187a90e76283c1568387023a1a1c28d83eb09ea1a24349808280af15dc2ba8057173e2dec2e18b29076e031c0368ae7070e0b24194813b0f222e2c3bb8565107501b65948b55030e048c56b8a93079a2c3c04c807118d601d455f4057818e15dc2ba809316ba2d44590843b20723a843fa8b070daa3d1c036805715ae2b7a049c0c70aea114c2b687f51e8e02bc30380bb01262cc205dc6d516661d443f68a9d024620a2057c0c708a615b40c380af16623a841db8b1503ca304a057c57508a6031c2b680af09aa3cb442787f51e8e1fbc3d48ed10176048c36283830fda2b6c08e82ad0ab211742ed85a31a5902ee0588ad7056502c65808751150502be59281ed1d4207945858ad715c502764ee85770aea2d8c0578a4317122f1c5d28bcb166e135433c874f0ea21fbc55087a90eee048c04e8af4815f290c5c48bc7174a2cdc26a874f0ea21e1c550812309862bd2056c0ad006a15dc05789c70aea15dc82190471346275c4e789cb1d523cb44278ed10daa26ec4ec82db026e1abc4e985ed06a227541fa882d0756106a057c9dd015b00d4056857716c62d542ba8577145a2d440bd90390fe21fbc7968f870eee213c32c8ed120862c1c545904705b62b7c35986af023a1a1c1c8833b0bba0d44179821d03e2171c5ac40ad815a00d405d85750aee1b141ce839b173e2a4c04c85a316f62b9c08e8a35016200840128345015e04b46208c43061e06b43b9848f186102c65bd8ae7023a177c51a83f508a20a3401183dd089a02bc822830f0e921dcc0588c4e817702b401a85770aea1b141cd839d0176034451e86d5147d03461c1845302f615b43f887ef0fea1edc3d4873b0c0e135407083e301ea0fd40108025068a02bc096844b09de168c2ac845d061d02ee01a839d07360e0c06880f10d7628f45048a0f0176026408e835b0ab228cc0bb8809107617b419d8a3b0b661a44100866f14160b1c82a8a1a81e315d451840d1873a0e6c1c184530aee15d40bd856d0fe21fbc3fa8f2d0f6e0f2c3d487770e76213c06884d501c203c407ac0b917b64322078c3e307ea171c4028021004a106c1a281f1015e04b41d5844b105a) (ReplayFast.packedGroup 6 0x13a4208857907e2242c05583471f66020c0998c6121221d7c009403d912203fc43780c70392006c00c818300c601940ea801d00d2048401c86311246012c6de85cb1b9e17dc7b58dc711d6244c02380490ffe0eac36283830066241c31a806b0de216341628ef6802713a41c1886f009600f4033852b09f2167c174845d0026128c356895302aa07dc12a862904cd048600b886e81ff411c3bf812100ca018c0ea8047009203fa090c1210dba006c00e904503c615d402784e682430194025804900ce0d8436e82db0669047e367889e82371b1c455892a822f24dc369891a822721a44954111927e1b6448d410d927e1b3c49840b180960124058410b85b6202a058c34d066100e60268047009200e2057c3830d8a0ada056c645099d00462ba8003815e268c0578a3700060a3c0f18579015a02c42c48011098a28d45118a2d00c230942f58123141102c65218a35144602c450d40af80060a3c0ec8579015a042c0868589079a04440e480c71b8a02bc19741118f5a2ec45cc8b5716223a8479c410d8216000c81e810d01d6352c17a86c4821b078c2bc84c50216076405681c907de031c6e5410b8006041e130903c80071b142bc84dd000615140a28c690126142c13e8529091209b2001c00f13a202b40f1857913ae000c08385890435041e0ec84c50f420422082c0f513b9039e07390d8816b389468381ad1bb902b6362857909ba04147f58589192a18cc26280ad18d2352c049827d109642c2056c1d9001e0d644e880b50fba26d44dd80ad13b104162c8820909ba15146a5827d091214a207ac6d713b1017626a8695058e0172078c17b173103ae007812301c61ed40c381d911d200142bc84bf1b86242454a8b5707ca2e62071d047001d03862a288ae81b3194c24183ec81a7211c04f8eca81a3121407540bb82fa09ec0a386650cda3cb409886190d5102c61d88695028e3cb409886190f2e088a027c8090b4a013c2a48006809f000410285dd0822152405d85850162012402685290ce213442c185ef009e250c4ab894d0d221db41d583bd10162392027c5490002161410285dd082202c4024804d0a5213442f7804f075603447c987f11e5a3e1c427882d12e20a544c940d1930226142ea8968809f013c00082050bba104405d8049008e07a205dc893112a225c1af8898809f152402786b28163257c4bc898d06be2652027c0631dd500060588707017618cc02784bb0aee1694000877f0c6e01241e880fe817718cc2a482f6816315cc02786310aee1a742d086370c66169425d80010c6a00cc058887710ce220443d8873110e07e44d940b18976011c069804901c618d422d86450b2a164c3bf850d016102e6032806303a902c62258417061d013e03f8065003600642d280b10bfe18042d0857315ae013c0c2886f00ca018c48180470092224443c811d11a101fe2d2807e8163202431a86330b2502be1de83af166d02b619f8774813b05fc22a879e812f15244574093820e0f62044cd3f2225015e0a5810d00ad020e26b82b080ff16840034077842a090442b4075a096256a036cb8116a20a9c41640578206423c1844037877a28c201ac0b70ed61f04802864f0521001e01a800700ae18cc01b89cf006e15dc5aa8037146a00dc0c38575165205e42c3864100ea2e7c5b48abf0c42113c12b806d02462b9c08e8387059201dc1a5406d957e095c5cf87a5152617942d440378aee00dc4e38037134600dc2ba89cb137e275c3a787f51e8e1fc4310864100fe26ca01bc5750aee00dc0368b2116a228b456f83870592190455b83b300d501b62ba8577030e00dc229806d0622161c3208083141e28f45118a0b070e18840be825707bd020e0bd808909aa12d43f787f50f521ddc39d8f470106024c08e8687070e0b242ec82ad09c6146c27a81e705e215640d183eb046e1a8445e80971d71024e5778ae10b6a2ab2041cb2301060cf4559408982f6114c5718b2517062d9455d83870c42169c355406d806e1614304806d141e286c5118a3114661a1c1c382c90d360482036c60902f6129c3f787f50f523d1c0368089012620ac308868711ba1a2c58b40938b562b6457283af1d9902260bd8adb16022c9c08e82c70d3619ec03bc5db183901b65718b0b0f622c9201bc123006e2a2c2c38641169e2adc1a08b21145a0e2c3134037824601b42c386411c92134401b8a3d144628243a88a30806f114c0bd84a70fe21fd43db8f4700ee18bc04c8463006e020c3a8877b158d020e5918495166100de01b8b8280ef29fc5468a8f0b6a2a6a036c12300da282403b8a3d0ea2288a03bc12314120f94512406d824601b403b858502f612d43fa8f470fe21edc22980830c5e026439a8463166212542c38b22810705ec25a87ef02462a1c548818d075e1a2c09a831f153901de0588b1480db16140368b2516f214145c1406d82462a3a02bc035000e18cc02b89cf0aee015c2ba89cb1346275c4e380b30b0e16d44e4405780ae28d42bb90430aea411c06c8057173e177c36285a300e219042c385850f4a0aec3b9823d045d015e2ba857700ae28c403686bd2086411c51e8a0f145a04741c880990c8223bc15d8a0b0402306c1098c1e80db410c504405780ae05ec2ba8577208e01b403b9043208e13540368adf023a2d7431186bd0b0e19042ed8dd30576)) (q (ReplayFast.packedGroup 6 0x27440028ded00b21c1c635819f034237140738d2680b32744002800f0006015c51b81d90ffd000e4e8801d000500f64e88a3703b2007400187ff0a3e06da00bc06303260674693400391d22eb400b800300b500ae5d883bf076e0ef45608b2b20aa2c4200ec9d1146e207c140806901d623a426e802b007a003c002828f1fd640f416b82d903161eb46f6805900da349c0d0819d18d6018c87181dd003901b66f6816300da37143ff819f21c631aa036c16b1d0609fa01ec4dd007a061a015c06911d213744e8802b007b3fac007402b80d223a44e8802b051e003a015c569103d007626e8ffd0dee00742bf803d0a8e10f4047802a807b142c1fe83f90079007600e884480d318cc40f8281146e2744036858900e22e6403a818700d2124c09180af16d642ac59587f51e8e119a034c0a10b120a0451b80691b7e3b9466980b716d501a651b890916d601a43134075903e01b42c4807117321af41408a372086124c15d807518462dac5d58a9508aa12dc8554075814216247d880750d8a13ac2928c0080eb3fd43624071946e03c44e8406d946e27440788baf175615f407084dd1732187c2c48d4b18d22dac2ee8251215615fc6a483fd0fe20f8c5d38f870a6d01a61c1838f0d8a2eba006c00d002610fa006c069001a2762034c01306b90036006801313a100364e4859500d2274c4a5859508b61b143ee86af0bba17b44ea8c2d139a15ec006800280d316544e4844f1276188403486c50fba1abc2ee80811396273c35e806d0fe21f0440d8d730ca2106414180b280db273c2b683ad02ee0042034c5951295012613981e10c6e0ae201bc3b308aa05fc35586690cba198c3358526800f13541564001800e2e0c000806d00261f4c5be40018d8a18c40368b7b00d200040278b51006e272c0388f2d109e2e0441683ab0776106c16d808902bd00de0248037139501c67a68f9309ae2982034c069027101b65c48069800e18cc5c1404d8026003a003d043208e272c0368007067601343bc83c505b60ccc160841b00d21614061905a80d301b4003833b009a01d45be404d8d661b1404f88ae800f01a45bf806d0c8a001c03a8b7d0aee0134038905b06b2190415d807f1bb23554279818f20da3882003c6c500da19145bd80a10c82001c15d807f16fa1f742bd8a3102f607246df885b068a11a41fa406d9712004c36c8b7c806f2c2c518803702f601b2034c06900262df2003c0a1012e001a03fc76f151d01a60348b7b17122a3c30e85b10d7a28c43208abb04a618fc5b2849b08aa204c80240758dc22e12034c6d916fa18745bd857716a2114c8238069151e272c571809914623d343f88f870f6e0874326846280d32d4454789cb15c602641c881fb146209943a28f4c809b0134867800680cf21ac598406189f22b5a022c0450aee2c6c36c8b1080a728bc03084bd146101362ba9074808b116c02285770b210116022804d0aee014c5d84065879e2fc2029c5770c8607644a59043019e0f3c30781c9166e061c3b3404da08601142bb804d0246014c4a540639b8a065c69e40538db215e45958ae916fa16ac5cc404d8aee02b2022c1232086271c02680450e0e190c1e78a2d00c6155c77587ff02ce014a031c70700e603b402983270b91014e3ff91010255011602681f30c860f3c025805303b216bc0b880f3030e0112029c187090d013639e8b630daa410c4e38b2116be0514516813b16a5012e3078f7f1485012603a90548027004c03f40078026001a023c01301f900f600980528057004c015401d802612ca00dc0130e21006638080139122004c0318069003a006424184cc80331dfc00d864100ce004c0318019057a019400e81d7008e0124252892a8033006400e80132086044a00dc01d0035006600e801900370444009892a80330074032806303ae011c024801b0032060c05240338006163a00ec03d003a004c025804d003b011c05c80490efe16842d1886f00c6006400e80690aee15d405583ff0066112c43c82ff011625a419c8946809b00f4455404b82362662009c0630df2004a01cc1df0611004e3bf80131122011c02486dd0ffd004e01c8633021a004a01cc03905b60dfc01c810b0756019400d886f0162049c02480470c6218cc0098383112221e402588e10d0204744bc84110b1e2634000828912bd012e49180130d8221bc41688490de6045c00088d10e0623ea01cc0130d8200e4041804b0099020e3198047009204043ff40398c66004c01c804d010623cc36788f4810721bc0238049071e06c2026c63300260194031806700d2047c45040398c6202c443780650036049c00c874702ea10a4034806300ce18dc86a80010c6a18cc009804711d60e3c14280391142227444585cf111100e64378047009200e43fe847512c9012e05883a4807b161c2c2863900c601940ea80190036061401c89231216103447f4013926e006c00c80ff0306004c2ba857711d6007403483ff0032018c055803300ca0754448859510de011c024803910f21bbc0bc85a30b42022c18782a31b9a1bc466980d71b01004e48d886f003603fc00c818300c601940ea8047009222443ff83ab024200e43628383009a18c434e86450096007403481c91246244c47580c7017617446698dbd1b021b8c3fc85cb10a6373c3d185f71ed6371c1eb8425007a) (ReplayFast.packedGroup 6 0x61c03a81c91a3a04743e286410b12004455d8b2516ca01c43aa4075802600ba026c07305ce0132006c6330019010e00789d8801b1b1c009805b001a275c5d58b9f20862a6c1c8804301ca01d45ae400d80260034017c01d0f89003682186c700b601cc006802f00f616244e48a8d0722010c0728075169d01ee00987c4805f004c0ec86c700b62da45d087d10b12410c32088af0112030415d8d0b005e3662006c01303b21b1c02d849b001a1f44821864105762afc68580b71c56087c675400d893611cc363805b00f600342bc80b3092e000203dc45509361b1c02d817b0ada190482187f10f82401453f83910086039455b80758af20002039c01300e601d44e84079802628dc5ab8bb1165600ac3e340738d3a002c03a89d70c6601ca03ac01300e901ce009807300eb1a74173800e80e71a74082407180022b8c1c38b24801b00344e3406d841e3b4c35840699f9a032201bc00703922e62005c03700161b84031c01301d62742005c037001601a454e400b800e018c01b89d900da2e8422a817b2156002c0718b3280db27645d0806d1e9a3c4c793406d8aee2d7a034c123009b01344ec4063806e2dcc031858713b2001436240638c8a004c26740378c8a158410580630db600dc2c38b72806f191410585610b0a001c03186450e12018c36d8b93006e2c5c09a869b0c8a15840348639177901a622a84d70c3e1ae420682970fb6145201bc03700c61b6c322820b0ac2161c2c283c520b60b6c11f8b73172618e44198069177a0844202403780c6187c36d8645041615843208587159200dc11f40638c8a15840318585041500d601a87930fe20272031c645041615842c386450ac218e4031403584ae00d2031c23f00c62f22034c6450e122e8a01bcba1166600dc5b94063977e178c1c2405985ea19ca02bc45b0af5014e4ee80571375013e57a8ba51762001c0bd8383009e03945c4805316c614ec5e6839d030e00ca029cbb1000e2bd41c180e5171205ec2bc8053106e1e1c8558b770c6a21fa029cbcd0d3e0abc43f87831771013e57a838301ca2e2455083a9045a010e7a6904d03b5001e003805b009e28fc1b386d70085013e02d8053147a001c02c8a3309ba013c51b86d300c50166286805880c72904362805f92b6004202dca43014e014e0098047910a001c02985750022011a029c053148628d402d8a3309ae061c0bb89a30c8a001c8218641141215e450588ef0576188c516824904a6114c04c8c1b0881016e0c3800709ba30043624053800e1b64021c575146d001e0038013146d001e2ca857b0026016402f80530026017c51b800714821b7c0534007946228d400983a30fde1ddc3d487f108aa010c02c805b00be1af482186410d8a268c8238a0914160e0c00b8a0f0dd60cec343811d000e28e460182f280bf164431a80cf1479016e0098a3f00b62294521405b947e28dc37080a680b3004c02c8a3d008f033c023863f145d016600980470c6a28ba023c4730b19010e0218a3d0c66010c51e80130271010e00980cf002622140098a37008e010a029c589145d011e5188013008e00a44d18a3514461b142c485ab070628bc0298a0f004e11543f881230b762822023ca37146622140238a351346288c4ff87ef0f5216dc0918a0e808f28dc519852d115e288c50489a303b20e2c01481871be6163400283a102121acc25884ab008d015e1d889be80a3140412840418dbe275a01ec255071a05fc76b8ee706da3cb433088410bc100be51a8b0f026a2e2a001c0df0005009656b802502d100b62d180d880530be43d040278c2a169a012c16f0aa1006e127801b0585005e04f86b280130934161400383b2009c001869d146e27446e281c7038a00240b18d27090e005c01787071006337401f803d063a017c8478149029606ec2378079004a007c6fb80a909de10bc7858ddd02aa3d72004c9d1146e37140e281c70d3a1ffc6c5870718d6121c016819f1bda00a402880410012108c068803b010e10cc0dc4041847608dc11888f91ba20a2c6ea400980823c242ae813505ce002485781b8804f28dc4e8805703b2121c0818069028201c40138e33005305b41818fae804f28dc0ec89d100ae121c08187ff00e231fc039802900061a74034814100b200b46cf804100c605e40a980271c1a08dc03687e500b63c440b98075050242ca03acd9f146e1ffc06580c50916007c721909108d606e202dca370ffe0c1c14d829900b501ce06d80dd1c4a391414f821e804f367c0a98c7f005a1ffc4e88487060a42bc0dc8073004e036c04a8e25051609bc0668a84804f00a40208f5d001213a4286850f025e04b4721807b004e43f2039c23b046238941458e1880b331fc0168d9f008228dc3ff89d1090e19c402c82fd00f605340b685db01a2014427486ff010e06e421987b90fca037441c806d0476091c71240718356064462f406d9b3e080c70640698332064c63f4063946e07644e88057090e01cc0318671021e1eb2031c3810f69016e0668b0280b30bf47d74057946e27440bc81d9146e1c1c02b89d10ffe005c01e8825211e05240a5880300f201cc012801f01523b7c05a830b1e160e041528ab315ba089c33b405782063a0c3ff4003946e274400780050006303402b805902f22d0458181351b6606640cb819318be345c7418d9e80b3))) (q (q (ReplayFast.packedGroup 6 0x14c49c8006801b0004181800d00260014012400d80761aca003c011001a000401280410016005c007800700321acc00f830310ca216473f818f10b5007e0128013049601442de4019804a004c3ee80e1017e092a003c0251b7e0724003400f8022005c36c800d004a01045d28b3702fa003a00bc01100160034012804100262a545958b99010a0e2c0be8b571bb615e45be84d5002e2ec40348a36802f004c0208a9504aa2e6400087dd000e2b5c41a8b108023003402980250082004c15a8bab001f36fc2ce859b1bbe378473f803b00dd0036006800f0016010401280011cfe014c009801700222a54543804302fa2a8408487dd01c216f2008c041001a009473f800f002e191c32781d301aa004c1548011005224246e540178c9e00940098029006e372a008c02507160954005869d0082000473f81d30122004c360817d004e1c946e58ce31be200443c98795079616ec39c826b08b211540d381f1017a04540ab87690e2a1c64389878510321d0c0c08de905ea1ab4339810909a22c443728f4503a1004601f8025071605f4013825501220db433682d1059e110422c845508ae02f42b587150fe21bb41e5803104d5003e0208025000239fc029801316620ad454d8b9f175609541c587cd02122d742bc86c51706034c00290391db6027c3fa8023003e3d1c27387cb1c922c52006c01300820094006800703922a54484838b006e0f945ab857916fa1354034802f1761003600980250052000463086c5001a09746dd8305060234740ca815904760014003800105ce014c360869d002e0d243c5880f001e2e7c59886e301f22e42007c0170026163c00987dd0d6500363628041002600a4007864b0c9e373c6e58449152a00340008383004a010400986d9000e2a1c5498aa10fba03443598059036e2b5c669830309a23abc54181bd0ec5003e029804115350036029804100162a6a000c013004a003c01c80930c8200440008019002600940ec805300820034432401180020064009802503b2014c0208605005600443e180210b1e00cc2ed80170e8d0086020805312710046020801300a6181415d8001003200940ec90551f5e1a8a000c039004a0d140c3803d00a60104009800f0c820aec010838306e60dd460087c50c723bdc3598589003a40f429286af0002057c858802d002204643d280e515f500860208053002600e4012800f0c820aec00c81d901262084006c00d15f5006600991370056006c024827d0082074c00981d9007a014c36283a1009a027c73f857b08de00642e383f500420d141708edf0d9a0d5c0279055037e28dc08c885a803300ac362809f00820e84357804900320154029803920b618e40d7404f8026076425280ce8073014c006803915de1b6402b40198056010403686c5009a004c1d0809f0af61abc024805306ae394c051904503de0062024c02b002620bc01580130b1e22bc359401b80a60104302847d01de006c2bc86c500921adc0a2804e80a7004c0f1404b80c23922012c025008226b2012c00d009600944e689cb020e26d2025c9cf0096268c362802509aa00344e689b5013e0e6c56b89bf07b626ea025c9d900262744082801313a21b8404d40258a1a01ec009800d136a012c1d5904713a2277402986d901ea00944eb405b808210aa027c0410026013a012c0410b7217dc012404b939e012c00689b5208e00a2025c04b09ae15ac3fa8f47008226fc4d682551f960daa025c00d208e26d2020c04b002601042c7404b80f6010609180410d8a048c01e8383073a012c2c4800d000e2b6c57087550c822ab2025c39d0026164400981d90c86012c014806480af004c0068ae8809f3b2c03e404585ea1aca021c6d902462a6a020c00d136900f6009800d0df500e60068af480570034009800f1369005600a86330055005600a871f0da600e41c18b1b000e0b348038ba48073005438f836305020f4c36986c1000e16543ae81d91cce38e2015c6df0da62f1c36f8a3d0dbe005431f8b71162a07040204015802a1b7c0158aef05920e245cf808d147900ae00a86df173e00ac54d803d147900ae36f854b15ae392428b8b91173e0d3416980390a9616e42ee8ad7069a1b7c37f8041040e27fc7e78bb4802b18cc369859504ae0a041b186c1055e001c1e7804b174a3dd41c188270b7217bc03b40118142004c362885b013e1632006c07305ce004c02180150d8a0e0c00982e700220764003800d009e061c014802b039200cc36c81390bb610045c1402b8026001c5958b9900560b24035854300f1005600a86c500260044003800d008a015c5cc817b0b1e164404f804d0d5e00042f690390c862ea47968ac10d221fa202bc011002a0114003800d0d8a004c2c7809f1c161b640df40458d8a004c173800d009d0056009800d027203ec362801305ce0044006804f0db20034008801500b6027c35785dd0026001c5d38b7d00ae2e645ab817b207201743f880451f0e087454a405b802600342c7401580260b9c0088007001a15e400a8bb116ae2e647a687f51e5a3d1c4278bd11da22cac5888c950b1d013626e805e802b004c36c804e8023004c0068139002603a4006c04d001a061c01486c70026016c4e789d10f8a19043198589002226cc4eb89c91396126c00a404d809a0b9c006809301421b1c00982f900b6) (ReplayFast.packedGroup 3 0x149482280090a3e005c35940098026006400483750021002600986390032027c31f83810ce20b8c35985291f72073487c8008803318fc31c801306fa0de422686710032151400440198d5e1df429440179f8605947e040018002019a008c001207d003e0008882801b00045654009800215f2003c00116e900160008bc480072e8c000c001208e02840c386c5000e0014031805300820aec320805300b6010400986050002002404f855f0096000a004c00115ae004c001c3cd000500160098025000a003c006804100a6004c003805b0c0a002404f80330abd002600d800100a6009402086b5008a03dc004400f8082)) (q (ReplayFast.packedGroup 2 0x60098001001d001600285908007000c000c6450001001631a80fa800718cc07d400180061b340004003801603ea000c07b0012000c31980130001000e00186410c66004c5638bab002a0012001c0070c7e19040098047001a0ecc001400d8dbe0032003c0130039000e36f800d000e00d400140098012) (ReplayFast.packedGroup 0 0x4c00080030009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27781 : (runProg 6 (evenMask 217) (s27781,get4 s27781 0) p27781).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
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
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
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
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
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
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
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
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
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
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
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
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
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
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z6105 := (m.poolC false [9, 12] [48] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h109 h110 h111 h118 h119 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u113 := (R u119 (R u117 Z2742 117) 119)
  have u125 := (R u119 (R u117 Z2743 117) 119)
  have u101 := (R u119 (R u117 Z2744 117) 119)
  have u85 := (R u119 (R u117 Z2745 117) 119)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27781 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3778,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z888,(R Z4898 u78 78),Z888,Z888⟩,⟨Z1761,Z5807,Z1761,Z1761⟩,⟨Z2710,Z7377,Z2710,Z2710⟩⟩,⟨⟨Z175,(R Z4032 u78 78),Z175,Z175⟩,⟨Z1129,(R (R Z5075 u32 32) u96 96),Z1129,Z1129⟩,⟨Z2010,Z6787,Z2010,Z2010⟩,⟨(R u57 Z2953 57),Z7645,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4429 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1325,(R (R Z5418 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u110 Z2169 110),Z6961,(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3355⟩,⟨⟨Z624,(R Z4628 u109 109),Z624,Z624⟩,⟨(R (R Z1499 u85 85) u125 125),(R (R Z5612 u32 32) u96 96),(R (R Z1499 u85 85) u125 125),(R (R Z1499 u85 85) u125 125)⟩,⟨(R u110 (R (R Z2399 u78 78) u109 109) 110),Z7173,(R u110 (R (R Z2399 u78 78) u109 109) 110),(R u110 (R (R Z2399 u78 78) u109 109) 110)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z958,(R Z4964 u79 79),Z958,Z958⟩,⟨Z1816,Z6125,Z1816,Z1816⟩,⟨(R u53 Z2756 53),Z7423,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z254,(R Z4118 u79 79),Z254,Z254⟩,⟨Z1172,(R (R Z5126 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2052,Z6834,Z2052,Z2052⟩,Z3062⟩,⟨⟨Z462,(R (R Z4450 u32 32) u96 96),Z462,Z462⟩,⟨Z1365,(R (R Z5509 u32 32) u96 96),Z1365,Z1365⟩,⟨Z2224,Z7056,Z2224,Z2224⟩,Z3417⟩,⟨⟨Z669,(R (R Z4737 u78 78) u79 79),Z669,Z669⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R (R Z5629 u32 32) u96 96) u109 109),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 (R u110 Z2481 110) 111),Z7194,(R u111 (R u110 Z2481 110) 111),(R u111 (R u110 Z2481 110) 111)⟩,Z3632⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3878,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1857 68),Z6732,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u119 (R u117 Z2847 117) 119),Z7453,(R u119 (R u117 Z2847 117) 119),(R u119 (R u117 Z2847 117) 119)⟩⟩,⟨⟨Z317,Z4214,Z317,Z317⟩,⟨(R Z1233 u96 96),(R (R Z5240 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2073,Z6901,Z2073,Z2073⟩,Z3158⟩,⟨⟨Z529,Z4470,Z529,Z529⟩,⟨Z1409,Z5552,Z1409,Z1409⟩,⟨Z2269,Z7076,Z2269,Z2269⟩,Z3467⟩,⟨⟨(R Z729 u47 47),(R Z4819 u78 78),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R Z1578 u32 32),(R (R Z5646 u32 32) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R (R Z2607 u113 113) u118 118) u122 122),Z7296,(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R (R Z2607 u113 113) u118 118) u122 122)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z3984 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1092,(R Z5012 u79 79),Z1092,Z1092⟩,⟨(R Z1946 u46 46),Z6764,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u57 Z2918 57),Z7544,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4312,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),(R (R Z5341 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z6925,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u64 Z3281 64)⟩,⟨⟨(R u4 Z566 4),Z4514,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1446 u96 96),(R (R Z5596 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2291,Z7116,Z2291,Z2291⟩,Z3530⟩,⟨⟨Z811,(R Z4842 u78 78),Z811,Z811⟩,⟨(R (R Z1706 u101 101) u113 113),(R Z5686 u109 109),(R (R Z1706 u101 101) u113 113),(R (R Z1706 u101 101) u113 113)⟩,⟨Z2668,Z7338,Z2668,Z2668⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3787,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z911,(R (R (R Z4908 u32 32) u79 79) u96 96),Z911,Z911⟩,⟨Z1765,Z5847,Z1765,Z1765⟩,⟨Z2716,Z7399,Z2716,Z2716⟩⟩,⟨⟨(R u65 Z202 65),(R Z4056 u79 79),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1137,Z5108,Z1137,Z1137⟩,⟨(R u119 (R u111 Z2020 111) 119),Z6796,(R u119 (R u111 Z2020 111) 119),(R u119 (R u111 Z2020 111) 119)⟩,⟨(R u57 Z3000 57),Z7655,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4434 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1337 u122 122),(R (R Z5432 u32 32) u96 96),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u110 Z2180 110),Z6976,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3373⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4638 u109 109),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1507,(R (R Z5616 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u111 Z2444 111),Z7178,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3839,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R Z4977 u79 79),Z969,Z969⟩,⟨(R u4 Z1827 4),Z6455,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),Z7427,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z275 u78 78),(R (R Z4137 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1186,Z5176,Z1186,Z1186⟩,⟨Z2056,Z6854,Z2056,Z2056⟩,Z3072⟩,⟨⟨(R Z488 u78 78),(R (R Z4455 u32 32) u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1372,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1372,Z1372⟩,⟨(R Z2239 u123 123),Z7060,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3424⟩,⟨⟨(R Z678 u46 46),(R (R Z4749 u78 78) u79 79),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5633 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2487 111),Z7200,(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3882,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4994 u79 79) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1863 68),Z6736,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u64 Z2876 64),Z7459,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z330,Z4250,Z330,Z330⟩,⟨(R u57 Z1242 57),(R (R Z5244 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2079,Z6908,Z2079,Z2079⟩,(R u64 Z3218 64)⟩,⟨⟨(R Z544 u79 79),Z4478,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1420 u32 32),(R Z5562 u109 109),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2274,Z7085,Z2274,Z2274⟩,Z3472⟩,⟨⟨Z762,(R (R (R Z4827 u32 32) u78 78) u96 96),Z762,Z762⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5650 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2613,Z7300,Z2613,Z2613⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3993 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1100,(R Z5028 u79 79),Z1100,Z1100⟩,⟨(R u110 Z1961 110),Z6769,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z2926 57),Z7576,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4370 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1296,(R (R Z5345 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2136,Z6933,Z2136,Z2136⟩,Z3317⟩,⟨⟨(R u68 Z581 68),(R Z4560 u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1470,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1470,Z1470⟩,⟨(R (R Z2316 u46 46) u47 47),Z7131,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3539⟩,⟨⟨(R u65 Z840 65),(R Z4857 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1720,Z5713,Z1720,Z1720⟩,⟨Z2692,Z7347,Z2692,Z2692⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z4940 u79 79),Z917,Z917⟩,⟨Z1788,Z5861,Z1788,Z1788⟩,⟨(R u53 Z2724 53),Z7405,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z228,(R (R (R Z4072 u32 32) u79 79) u96 96),Z228,Z228⟩,⟨(R Z1153 u55 55),(R (R Z5118 u32 32) u96 96),(R Z1153 u55 55),(R Z1153 u55 55)⟩,⟨Z2030,Z6818,Z2030,Z2030⟩,⟨(R u57 Z3010 57),Z7718,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R (R Z5436 u32 32) u96 96),Z1341,Z1341⟩,⟨(R Z2210 u47 47),Z7037,(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3380⟩,⟨⟨Z654,Z4658,Z654,Z654⟩,⟨Z1517,(R (R Z5621 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),Z7182,(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3861,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4981 u32 32) u79 79) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),Z6713,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u119 (R u117 Z2833 117) 119),Z7434,(R u119 (R u117 Z2833 117) 119),(R u119 (R u117 Z2833 117) 119)⟩⟩,⟨⟨(R Z280 u78 78),Z4154,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1211,Z5218,Z1211,Z1211⟩,⟨Z2060,Z6885,Z2060,Z2060⟩,(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z493,(R (R Z4460 u32 32) u96 96),Z493,Z493⟩,⟨(R Z1389 u123 123),(R (R Z5517 u32 32) u96 96),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2246,Z7066,Z2246,Z2246⟩,Z3430⟩,⟨⟨Z710,(R Z4769 u78 78),Z710,Z710⟩,⟨Z1566,(R (R Z5637 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7236,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3886,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1016 68),(R Z4999 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1877 53),Z6740,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2882 u55 55),Z7477,(R Z2882 u55 55),(R Z2882 u55 55)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4264 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1254 57),Z5266,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2083,Z6915,Z2083,Z2083⟩,(R u64 Z3266 64)⟩,⟨⟨(R u4 Z551 4),Z4490,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1430,(R (R Z5588 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2280,Z7098,Z2280,Z2280⟩,Z3493⟩,⟨⟨(R Z783 u32 32),(R (R (R Z4831 u32 32) u78 78) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5659,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R Z2639 u55 55),Z7311,(R Z2639 u55 55),(R Z2639 u55 55)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4002 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1114,(R (R Z5035 u79 79) u109 109),Z1114,Z1114⟩,⟨(R (R Z1973 u101 101) u118 118),Z6774,(R (R Z1973 u101 101) u118 118),(R (R Z1973 u101 101) u118 118)⟩,⟨(R u121 Z2944 121),Z7586,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4405,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1313,(R (R Z5349 u32 32) u96 96),Z1313,Z1313⟩,⟨Z2152,Z6938,Z2152,Z2152⟩,Z3325⟩,⟨⟨(R u68 Z589 68),Z4572,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1474,(R (R Z5604 u32 32) u96 96),Z1474,Z1474⟩,⟨(R Z2321 u47 47),Z7139,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3548⟩,⟨⟨Z864,(R (R Z4881 u78 78) u109 109),Z864,Z864⟩,⟨Z1734,Z5748,Z1734,Z1734⟩,⟨Z2699,Z7356,Z2699,Z2699⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3808,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z938,(R Z4948 u79 79),Z938,Z938⟩,⟨Z1803,Z5872,Z1803,Z1803⟩,⟨(R u53 Z2735 53),Z7414,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z248,(R Z4100 u79 79),Z248,Z248⟩,⟨Z1161,(R (R Z5122 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2035,Z6823,Z2035,Z2035⟩,⟨(R u57 Z3014 57),Z7810,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z452,(R (R Z4443 u32 32) u96 96),Z452,Z452⟩,⟨Z1349,(R (R Z5441 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2217,Z7047,Z2217,Z2217⟩,Z3388⟩,⟨⟨Z660,Z4720,Z660,Z660⟩,⟨Z1531,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1531,Z1531⟩,⟨Z2472,Z7190,Z2472,Z2472⟩,Z3611⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3874,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z6719,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u119 (R u117 Z2843 117) 119),Z7444,(R u119 (R u117 Z2843 117) 119),(R u119 (R u117 Z2843 117) 119)⟩⟩,⟨⟨Z302,Z4178,Z302,Z302⟩,⟨(R Z1229 u96 96),(R (R Z5236 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2068,Z6891,Z2068,Z2068⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨Z515,(R (R Z4465 u32 32) u96 96),Z515,Z515⟩,⟨(R Z1393 u123 123),Z5522,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2265,Z7071,Z2265,Z2265⟩,Z3456⟩,⟨⟨Z717,(R Z4799 u78 78),Z717,Z717⟩,⟨Z1570,(R (R Z5642 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2581,Z7281,Z2581,Z2581⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3892,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1076,(R Z5005 u79 79),Z1076,Z1076⟩,⟨(R u53 Z1891 53),Z6748,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R (R Z2911 u118 118) u128 128),Z7504,(R (R Z2911 u118 118) u128 128),(R (R Z2911 u118 118) u128 128)⟩⟩,⟨⟨(R u4 Z345 4),Z4286,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1271 121),(R (R Z5314 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2097 57),Z6921,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u64 Z3272 64)⟩,⟨⟨(R u4 Z560 4),Z4498,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1442 u96 96),(R (R Z5592 u32 32) u96 96),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2285,Z7109,Z2285,Z2285⟩,Z3501⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z4835 u32 32) u78 78) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1680,Z5671,Z1680,Z1680⟩,⟨(R u119 Z2658 119),Z7332,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4014 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R Z1125 u85 85) u118 118),(R Z5052 u79 79),(R (R Z1125 u85 85) u118 118),(R (R Z1125 u85 85) u118 118)⟩,⟨(R (R Z2001 u47 47) u55 55),Z6781,(R (R Z2001 u47 47) u55 55),(R (R Z2001 u47 47) u55 55)⟩,⟨(R u57 Z2949 57),Z7638,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z384,(R (R Z4422 u32 32) u96 96),Z384,Z384⟩,⟨Z1317,Z5360,Z1317,Z1317⟩,⟨(R u110 Z2163 110),Z6944,(R u110 Z2163 110),(R u110 Z2163 110)⟩,Z3341⟩,⟨⟨Z602,Z4588,Z602,Z602⟩,⟨(R (R Z1495 u85 85) u125 125),(R (R Z5608 u32 32) u96 96),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨(R u110 Z2391 110),Z7150,(R u110 Z2391 110),(R u110 Z2391 110)⟩,Z3568⟩,⟨⟨Z879,(R Z4889 u78 78),Z879,Z879⟩,⟨Z1743,Z5770,Z1743,Z1743⟩,⟨Z2704,Z7364,Z2704,Z2704⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3780,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z890,(R Z4901 u78 78),Z890,Z890⟩,⟨Z1762,Z5812,Z1762,Z1762⟩,⟨Z2713,Z7383,Z2713,Z2713⟩⟩,⟨⟨(R u1 Z176 1),(R Z4034 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1132,(R (R Z5089 u32 32) u96 96),Z1132,Z1132⟩,⟨(R u119 (R u111 Z2011 111) 119),Z6788,(R u119 (R u111 Z2011 111) 119),(R u119 (R u111 Z2011 111) 119)⟩,⟨(R u57 Z2954 57),Z7646,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4430 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1326,Z5424,Z1326,Z1326⟩,⟨(R u110 Z2173 110),Z6964,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3357⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4630 u109 109),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1500,(R (R Z5613 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u111 Z2432 111),Z7175,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3833,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z964,(R (R (R Z4966 u32 32) u79 79) u96 96),Z964,Z964⟩,⟨Z1818,Z6245,Z1818,Z1818⟩,⟨(R u53 Z2757 53),Z7424,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z258,(R Z4119 u79 79),Z258,Z258⟩,⟨(R u119 Z1174 119),Z5128,(R u119 Z1174 119),(R u119 Z1174 119)⟩,⟨Z2053,Z6843,Z2053,Z2053⟩,(R u64 Z3069 64)⟩,⟨⟨Z464,(R (R Z4452 u32 32) u96 96),Z464,Z464⟩,⟨Z1368,(R (R Z5510 u32 32) u96 96),Z1368,Z1368⟩,⟨(R u111 Z2226 111),Z7057,(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3418⟩,⟨⟨(R Z675 u46 46),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1548 u96 96),(R (R (R Z5630 u32 32) u96 96) u109 109),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 (R u110 Z2482 110) 111),Z7195,(R u111 (R u110 Z2482 110) 111),(R u111 (R u110 Z2482 110) 111)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3879,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1859 68),Z6733,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u119 (R u117 Z2848 117) 119),Z7454,(R u119 (R u117 Z2848 117) 119),(R u119 (R u117 Z2848 117) 119)⟩⟩,⟨⟨Z323,(R Z4222 u109 109),Z323,Z323⟩,⟨(R Z1234 u96 96),(R (R Z5241 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2076,Z6902,Z2076,Z2076⟩,(R Z3183 u46 46)⟩,⟨⟨Z535,Z4472,Z535,Z535⟩,⟨(R Z1415 u32 32),Z5555,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2270,Z7077,Z2270,Z2270⟩,Z3469⟩,⟨⟨(R Z731 u47 47),(R Z4824 u78 78),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1590,(R (R Z5647 u32 32) u96 96),Z1590,Z1590⟩,⟨(R (R (R Z2608 u113 113) u118 118) u122 122),Z7297,(R (R (R Z2608 u113 113) u118 118) u122 122),(R (R (R Z2608 u113 113) u118 118) u122 122)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z3985 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1095,(R Z5014 u79 79),Z1095,Z1095⟩,⟨(R Z1948 u46 46),Z6766,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z2920 57),Z7552,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4318 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),(R (R Z5342 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z6926,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u64 (R Z3286 u32 32) 64)⟩,⟨⟨(R u68 Z574 68),(R Z4522 u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1447,(R (R Z5597 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2292,Z7119,Z2292,Z2292⟩,Z3531⟩,⟨⟨(R u1 Z814 1),(R Z4848 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5705,Z1712,Z1712⟩,⟨Z2671,Z7341,Z2671,Z2671⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3789,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z913,(R (R (R Z4924 u32 32) u79 79) u96 96),Z913,Z913⟩,⟨Z1770,Z5848,Z1770,Z1770⟩,⟨Z2717,Z7401,Z2717,Z2717⟩⟩,⟨⟨(R u65 Z206 65),(R Z4060 u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1141,(R (R Z5115 u32 32) u96 96),Z1141,Z1141⟩,⟨(R u111 Z2021 111),Z6797,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z3001 57),Z7661,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4436 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1338 u122 122),(R (R Z5433 u32 32) u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2186 u122 122),Z6982,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3375⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4646 u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1508,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1508,Z1508⟩,⟨(R u111 (R Z2448 u109 109) 111),Z7179,(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3840,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R Z4978 u79 79),Z970,Z970⟩,⟨(R u4 Z1828 4),Z6493,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2761 53),Z7428,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z276 u78 78),(R (R Z4138 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1203 u32 32),Z5191,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2057,Z6869,Z2057,Z2057⟩,Z3076⟩,⟨⟨Z490,(R (R Z4456 u32 32) u96 96),Z490,Z490⟩,⟨Z1373,(R (R Z5514 u32 32) u96 96),Z1373,Z1373⟩,⟨Z2242,Z7061,Z2242,Z2242⟩,Z3425⟩,⟨⟨Z706,(R (R Z4750 u78 78) u79 79),Z706,Z706⟩,⟨Z1553,(R (R Z5634 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u110 Z2491 110),Z7228,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3883,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4995 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1864 68),Z6737,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u64 Z2877 64),Z7468,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R Z332 u79 79),Z4257,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R u57 Z1245 57),(R (R Z5245 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2080,Z6909,Z2080,Z2080⟩,(R (R Z3237 u47 47) u55 55)⟩,⟨⟨(R Z545 u79 79),(R Z4482 u109 109),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1423,(R Z5564 u109 109),Z1423,Z1423⟩,⟨Z2275,Z7086,Z2275,Z2275⟩,Z3488⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4828 u32 32) u78 78) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1601 u96 96),(R (R Z5651 u32 32) u96 96),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2623,Z7301,Z2623,Z2623⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1101,(R (R Z5029 u79 79) u109 109),Z1101,Z1101⟩,⟨Z1963,Z6770,Z1963,Z1963⟩,⟨(R u57 Z2927 57),Z7578,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4372 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1302,(R (R Z5346 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2140,Z6934,Z2140,Z2140⟩,Z3319⟩,⟨⟨(R u68 Z583 68),Z4562,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1471,(R (R Z5601 u32 32) u96 96),Z1471,Z1471⟩,⟨(R (R Z2318 u46 46) u47 47),Z7132,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3540⟩,⟨⟨(R u65 Z845 65),(R Z4861 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,Z5715,Z1723,Z1723⟩,⟨Z2693,Z7348,Z2693,Z2693⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z922,(R Z4941 u79 79),Z922,Z922⟩,⟨Z1789,Z5864,Z1789,Z1789⟩,⟨(R u53 Z2725 53),Z7406,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z237,(R Z4076 u79 79),Z237,Z237⟩,⟨(R Z1154 u55 55),(R (R (R Z5119 u32 32) u96 96) u109 109),(R Z1154 u55 55),(R Z1154 u55 55)⟩,⟨Z2032,Z6819,Z2032,Z2032⟩,⟨(R u57 Z3011 57),Z7782,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1344,(R (R Z5438 u32 32) u96 96),Z1344,Z1344⟩,⟨(R Z2212 u47 47),Z7038,(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3382⟩,⟨⟨Z655,Z4676,Z655,Z655⟩,⟨Z1518,(R (R Z5622 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),Z7183,(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3866,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R (R (R Z4982 u32 32) u79 79) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z6715,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u119 (R u117 Z2834 117) 119),Z7435,(R u119 (R u117 Z2834 117) 119),(R u119 (R u117 Z2834 117) 119)⟩⟩,⟨⟨Z281,(R Z4158 u109 109),Z281,Z281⟩,⟨Z1212,(R (R Z5222 u32 32) u96 96),Z1212,Z1212⟩,⟨Z2065,Z6886,Z2065,Z2065⟩,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z500,(R (R Z4461 u32 32) u96 96),Z500,Z500⟩,⟨(R Z1390 u123 123),(R (R Z5518 u32 32) u96 96),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2248,Z7068,Z2248,Z2248⟩,Z3441⟩,⟨⟨Z711,(R (R (R Z4771 u32 32) u78 78) u96 96),Z711,Z711⟩,⟨Z1567,(R (R Z5638 u32 32) u96 96),Z1567,Z1567⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7248,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3888,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u53 Z1027 53),(R Z5000 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1879 53),Z6742,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u119 Z2891 119),Z7492,(R u119 Z2891 119),(R u119 Z2891 119)⟩⟩,⟨⟨(R u4 Z339 4),Z4266,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1265 121),Z5273,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2086 57),Z6917,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 Z3267 64)⟩,⟨⟨(R u4 Z554 4),Z4492,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1435,(R (R Z5589 u32 32) u96 96),Z1435,Z1435⟩,⟨Z2281,Z7101,Z2281,Z2281⟩,Z3495⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4832 u32 32) u78 78) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1605 u79 79),Z5661,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u119 Z2645 119),Z7321,(R u119 Z2645 119),(R u119 Z2645 119)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4008 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1116,(R Z5038 u79 79),Z1116,Z1116⟩,⟨Z1977,Z6777,Z1977,Z1977⟩,⟨(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),Z7597,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u68 Z377 68),Z4412,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1314,(R (R Z5350 u32 32) u96 96),Z1314,Z1314⟩,⟨(R Z2157 u46 46),Z6939,(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3331⟩,⟨⟨(R u68 Z590 68),Z4574,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1476,(R (R Z5605 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u110 Z2385 110),Z7143,(R u110 Z2385 110),(R u110 Z2385 110)⟩,Z3550⟩,⟨⟨Z869,(R (R Z4882 u78 78) u109 109),Z869,Z869⟩,⟨Z1735,Z5750,Z1735,Z1735⟩,⟨Z2700,Z7357,Z2700,Z2700⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3809,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z940,(R (R (R Z4953 u32 32) u79 79) u96 96),Z940,Z940⟩,⟨Z1813,Z5981,Z1813,Z1813⟩,⟨(R (R u53 Z2736 53) u55 55),Z7417,(R (R u53 Z2736 53) u55 55),(R (R u53 Z2736 53) u55 55)⟩⟩,⟨⟨Z249,(R Z4103 u79 79),Z249,Z249⟩,⟨Z1163,(R (R Z5123 u32 32) u96 96),Z1163,Z1163⟩,⟨Z2038,Z6827,Z2038,Z2038⟩,⟨(R u57 Z3015 57),Z7821,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z453,(R (R Z4444 u32 32) u96 96),Z453,Z453⟩,⟨Z1351,(R (R Z5442 u32 32) u96 96),Z1351,Z1351⟩,⟨Z2219,Z7048,Z2219,Z2219⟩,Z3412⟩,⟨⟨Z663,Z4726,Z663,Z663⟩,⟨Z1533,(R (R (R Z5626 u32 32) u96 96) u109 109),Z1533,Z1533⟩,⟨(R u64 Z2473 64),Z7191,(R u64 Z2473 64),(R u64 Z2473 64)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z987 4),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1851 68),Z6722,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u119 (R u117 Z2844 117) 119),Z7447,(R u119 (R u117 Z2844 117) 119),(R u119 (R u117 Z2844 117) 119)⟩⟩,⟨⟨Z303,(R (R Z4202 u32 32) u96 96),Z303,Z303⟩,⟨(R Z1230 u96 96),(R (R Z5237 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2070,Z6892,Z2070,Z2070⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z517,(R (R Z4466 u32 32) u96 96),Z517,Z517⟩,⟨Z1394,Z5529,Z1394,Z1394⟩,⟨Z2266,Z7072,Z2266,Z2266⟩,Z3458⟩,⟨⟨Z719,(R (R (R Z4800 u32 32) u78 78) u96 96),Z719,Z719⟩,⟨Z1571,(R (R Z5643 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2582,Z7293,Z2582,Z2582⟩,Z3679⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z3922 u32 32) u96 96),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1082,(R Z5007 u79 79),Z1082,Z1082⟩,⟨Z1924,Z6749,Z1924,Z1924⟩,⟨(R u57 Z2914 57),Z7506,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4290,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1274 121),(R (R Z5327 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2100 57),Z6922,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u64 Z3275 64)⟩,⟨⟨(R u4 Z561 4),Z4502,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1443 u96 96),(R (R Z5593 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2287,Z7110,Z2287,Z2287⟩,Z3503⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z4836 u32 32) u78 78) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u65 Z1689 65),Z5676,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2663 u113 113) u123 123),Z7333,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4020 u78 78) u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R Z1126 u85 85) u118 118),(R Z5053 u79 79),(R (R Z1126 u85 85) u118 118),(R (R Z1126 u85 85) u118 118)⟩,⟨(R (R Z2003 u47 47) u55 55),Z6782,(R (R Z2003 u47 47) u55 55),(R (R Z2003 u47 47) u55 55)⟩,⟨(R u57 Z2950 57),Z7641,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z387,(R (R Z4424 u32 32) u96 96),Z387,Z387⟩,⟨Z1319,(R Z5374 u109 109),Z1319,Z1319⟩,⟨Z2164,Z6946,Z2164,Z2164⟩,Z3351⟩,⟨⟨Z603,(R Z4590 u109 109),Z603,Z603⟩,⟨(R Z1496 u125 125),(R (R (R Z5609 u32 32) u96 96) u109 109),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u110 (R (R Z2396 u78 78) u109 109) 110),Z7152,(R u110 (R (R Z2396 u78 78) u109 109) 110),(R u110 (R (R Z2396 u78 78) u109 109) 110)⟩,Z3569⟩,⟨⟨Z882,(R Z4891 u78 78),Z882,Z882⟩,⟨Z1750,Z5773,Z1750,Z1750⟩,⟨Z2706,Z7365,Z2706,Z2706⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z903,(R Z4902 u78 78),Z903,Z903⟩,⟨Z1763,Z5814,Z1763,Z1763⟩,⟨Z2714,Z7386,Z2714,Z2714⟩⟩,⟨⟨(R u1 Z180 1),(R Z4038 u78 78),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1134,Z5095,Z1134,Z1134⟩,⟨(R u111 Z2012 111),Z6791,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2955 57),Z7647,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4431 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1331,Z5429,Z1331,Z1331⟩,⟨(R u110 Z2175 110),Z6972,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3359⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4632 u109 109),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨Z1505,(R (R Z5614 u32 32) u96 96),Z1505,Z1505⟩,⟨(R u111 Z2433 111),Z7176,(R u111 Z2433 111),(R u111 Z2433 111)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3835,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z966,(R Z4969 u79 79),Z966,Z966⟩,⟨(R u4 Z1822 4),Z6269,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2758 53),Z7425,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z264,(R Z4120 u79 79),Z264,Z264⟩,⟨(R Z1176 u85 85),Z5135,(R Z1176 u85 85),(R Z1176 u85 85)⟩,⟨Z2054,Z6848,Z2054,Z2054⟩,(R u64 Z3070 64)⟩,⟨⟨Z466,(R (R Z4453 u32 32) u96 96),Z466,Z466⟩,⟨Z1369,(R (R Z5511 u32 32) u96 96),Z1369,Z1369⟩,⟨(R u111 Z2228 111),Z7058,(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3420⟩,⟨⟨(R Z676 u46 46),(R (R Z4744 u78 78) u79 79),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R (R Z5631 u32 32) u96 96) u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 (R u110 Z2484 110) 111),Z7196,(R u111 (R u110 Z2484 110) 111),(R u111 (R u110 Z2484 110) 111)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3880,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4991 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1860 68),Z6734,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2859,Z7455,Z2859,Z2859⟩⟩,⟨⟨(R Z328 u79 79),Z4238,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1235,(R (R Z5242 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2077,Z6904,Z2077,Z2077⟩,(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128)⟩,⟨⟨(R Z540 u79 79),Z4474,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1418,Z5557,Z1418,Z1418⟩,⟨Z2271,Z7080,Z2271,Z2271⟩,Z3470⟩,⟨⟨Z759,(R Z4825 u78 78),Z759,Z759⟩,⟨Z1592,(R (R Z5648 u32 32) u96 96),Z1592,Z1592⟩,⟨(R (R Z2609 u113 113) u118 118),Z7298,(R (R Z2609 u113 113) u118 118),(R (R Z2609 u113 113) u118 118)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3986 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1097,(R Z5025 u79 79),Z1097,Z1097⟩,⟨(R Z1949 u46 46),Z6767,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2921 57),Z7567,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4324,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1282,(R (R Z5343 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u121 Z2125 121),Z6927,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u64 (R Z3287 u32 32) 64)⟩,⟨⟨(R u68 Z577 68),Z4528,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1458,(R (R Z5598 u32 32) u96 96),Z1458,Z1458⟩,⟨Z2293,Z7123,Z2293,Z2293⟩,Z3533⟩,⟨⟨(R u1 Z817 1),(R Z4852 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1713,Z5706,Z1713,Z1713⟩,⟨Z2677,Z7343,Z2677,Z2677⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3791,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z914,(R Z4925 u79 79),Z914,Z914⟩,⟨Z1782,Z5849,Z1782,Z1782⟩,⟨Z2718,Z7402,Z2718,Z2718⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1146,(R (R Z5116 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u119 Z2022 119),Z6798,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u57 Z3002 57),Z7662,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1339 u122 122),(R (R Z5434 u32 32) u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2189,Z7004,Z2189,Z2189⟩,Z3376⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4648 u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1509,(R (R Z5618 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),Z7180,(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3854,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z973 4),(R (R (R Z4979 u32 32) u79 79) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),Z6513,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2762 53),Z7429,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z277,Z4142,Z277,Z277⟩,⟨(R Z1207 u32 32),(R (R Z5195 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2058,Z6872,Z2058,Z2058⟩,Z3098⟩,⟨⟨(R Z491 u78 78),(R (R Z4457 u32 32) u96 96),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1375,(R (R Z5515 u32 32) u96 96),Z1375,Z1375⟩,⟨Z2243,Z7062,Z2243,Z2243⟩,Z3427⟩,⟨⟨Z707,(R (R (R Z4755 u32 32) u78 78) u96 96),Z707,Z707⟩,⟨Z1564,(R (R Z5635 u32 32) u96 96),Z1564,Z1564⟩,⟨(R u110 Z2493 110),Z7229,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3884,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4997 u79 79),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1865,Z6738,Z1865,Z1865⟩,⟨Z2878,Z7469,Z2878,Z2878⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4261 u32 32) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R u57 Z1248 57),(R (R Z5246 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2081,Z6910,Z2081,Z2081⟩,(R u119 (R u111 Z3257 111) 119)⟩,⟨⟨Z546,(R Z4484 u109 109),Z546,Z546⟩,⟨Z1424,Z5570,Z1424,Z1424⟩,⟨Z2276,Z7087,Z2276,Z2276⟩,Z3489⟩,⟨⟨Z780,(R (R (R Z4829 u32 32) u78 78) u96 96),Z780,Z780⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5652 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2634 u55 55),Z7302,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1102,(R (R Z5032 u79 79) u109 109),Z1102,Z1102⟩,⟨(R u110 Z1965 110),Z6772,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2928 57),Z7579,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4373,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1310,(R (R Z5347 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2150,Z6936,Z2150,Z2150⟩,Z3321⟩,⟨⟨(R u68 Z586 68),Z4566,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1472,(R (R Z5602 u32 32) u96 96),Z1472,Z1472⟩,⟨(R (R Z2319 u46 46) u47 47),Z7135,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3546⟩,⟨⟨(R u65 Z851 65),(R Z4875 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,Z5720,Z1724,Z1724⟩,⟨Z2694,Z7353,Z2694,Z2694⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z4943 u79 79),Z926,Z926⟩,⟨Z1790,Z5866,Z1790,Z1790⟩,⟨(R u53 Z2731 53),Z7411,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z242,(R Z4084 u79 79),Z242,Z242⟩,⟨(R Z1155 u55 55),(R (R Z5120 u32 32) u96 96),(R Z1155 u55 55),(R Z1155 u55 55)⟩,⟨Z2033,Z6820,Z2033,Z2033⟩,⟨(R u57 Z3012 57),Z7803,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z440,(R (R Z4441 u32 32) u96 96),Z440,Z440⟩,⟨Z1346,(R (R Z5439 u32 32) u96 96),Z1346,Z1346⟩,⟨(R Z2215 u47 47),Z7042,(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3385⟩,⟨⟨Z657,Z4692,Z657,Z657⟩,⟨Z1519,(R (R Z5623 u32 32) u96 96),Z1519,Z1519⟩,⟨Z2454,Z7186,Z2454,Z2454⟩,Z3595⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3868,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),(R (R (R (R Z4983 u32 32) u79 79) u96 96) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),Z6716,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u119 (R u117 Z2835 117) 119),Z7438,(R u119 (R u117 Z2835 117) 119),(R u119 (R u117 Z2835 117) 119)⟩⟩,⟨⟨Z290,Z4162,Z290,Z290⟩,⟨Z1221,Z5231,Z1221,Z1221⟩,⟨Z2066,Z6888,Z2066,Z2066⟩,(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z512,(R (R Z4462 u32 32) u96 96),Z512,Z512⟩,⟨(R Z1391 u123 123),(R (R Z5519 u32 32) u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2254,Z7069,Z2254,Z2254⟩,Z3451⟩,⟨⟨Z713,(R (R (R Z4786 u32 32) u78 78) u96 96),Z713,Z713⟩,⟨Z1568,(R (R Z5639 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2560,Z7259,Z2560,Z2560⟩,Z3674⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3890,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1032 53),(R Z5003 u79 79),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1885 53),Z6743,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u119 Z2892 119),Z7501,(R u119 Z2892 119),(R u119 Z2892 119)⟩⟩,⟨⟨(R u4 Z340 4),Z4274,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1268 121),Z5303,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2089 57),Z6919,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 Z3269 64)⟩,⟨⟨(R u4 Z555 4),Z4494,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1436,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1436,Z1436⟩,⟨Z2282,Z7107,Z2282,Z2282⟩,Z3498⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z4833 u32 32) u78 78) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1659,Z5662,Z1659,Z1659⟩,⟨(R u119 Z2646 119),Z7323,(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4010 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1119,(R Z5040 u79 79),Z1119,Z1119⟩,⟨Z1984,Z6779,Z1984,Z1984⟩,⟨(R u57 Z2947 57),Z7600,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4420,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1315,(R (R Z5351 u32 32) u96 96),Z1315,Z1315⟩,⟨(R Z2159 u46 46),Z6940,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3333⟩,⟨⟨(R u68 Z592 68),Z4578,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1479,(R (R Z5606 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u110 Z2386 110),Z7146,(R u110 Z2386 110),(R u110 Z2386 110)⟩,Z3563⟩,⟨⟨Z871,(R Z4885 u78 78),Z871,Z871⟩,⟨Z1736,Z5759,Z1736,Z1736⟩,⟨Z2701,Z7360,Z2701,Z2701⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,(R Z4954 u79 79),Z941,Z941⟩,⟨Z1814,Z6105,Z1814,Z1814⟩,⟨(R u53 Z2754 53),Z7418,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z250,(R Z4104 u79 79),Z250,Z250⟩,⟨(R u119 Z1164 119),(R (R Z5124 u32 32) u96 96),(R u119 Z1164 119),(R u119 Z1164 119)⟩,⟨Z2044,Z6829,Z2044,Z2044⟩,⟨Z3052,Z7835,Z3052,Z3052⟩⟩,⟨⟨Z459,(R (R Z4445 u32 32) u96 96),Z459,Z459⟩,⟨Z1363,Z5455,Z1363,Z1363⟩,⟨(R u111 Z2220 111),Z7053,(R u111 Z2220 111),(R u111 Z2220 111)⟩,Z3413⟩,⟨⟨Z664,(R (R Z4734 u78 78) u79 79),Z664,Z664⟩,⟨Z1535,(R (R (R Z5627 u32 32) u96 96) u109 109),Z1535,Z1535⟩,⟨(R u64 Z2474 64),Z7192,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3620⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,⟨(R u4 Z989 4),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1853 68),Z6725,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u119 (R u117 Z2845 117) 119),Z7448,(R u119 (R u117 Z2845 117) 119),(R u119 (R u117 Z2845 117) 119)⟩⟩,⟨⟨Z304,(R (R Z4203 u32 32) u96 96),Z304,Z304⟩,⟨Z1231,(R (R Z5238 u32 32) u96 96),Z1231,Z1231⟩,⟨Z2071,Z6895,Z2071,Z2071⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z518,(R (R Z4467 u32 32) u96 96),Z518,Z518⟩,⟨Z1396,Z5533,Z1396,Z1396⟩,⟨Z2267,Z7073,Z2267,Z2267⟩,Z3462⟩,⟨⟨Z722,(R Z4812 u78 78),Z722,Z722⟩,⟨Z1572,(R (R Z5644 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2585,Z7294,Z2585,Z2585⟩,Z3682⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z3978 u78 78),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1088,(R Z5008 u79 79),Z1088,Z1088⟩,⟨Z1937,Z6751,Z1937,Z1937⟩,⟨(R u57 Z2916 57),Z7510,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4298,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1276 121),Z5333,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2112 121),Z6923,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u64 Z3276 64)⟩,⟨⟨(R u4 Z563 4),Z4510,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1444,(R (R Z5594 u32 32) u96 96),Z1444,Z1444⟩,⟨Z2289,Z7112,Z2289,Z2289⟩,Z3505⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z4837 u32 32) u78 78) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1694 65),Z5679,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2666,Z7334,Z2666,Z2666⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4022 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R Z1127 u85 85) u118 118),(R Z5054 u79 79),(R (R Z1127 u85 85) u118 118),(R (R Z1127 u85 85) u118 118)⟩,⟨(R u111 Z2008 111),Z6783,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2951 57),Z7643,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4426 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1320,Z5388,Z1320,Z1320⟩,⟨Z2166,Z6952,Z2166,Z2166⟩,Z3352⟩,⟨⟨Z609,Z4606,Z609,Z609⟩,⟨(R (R Z1497 u85 85) u125 125),(R (R Z5610 u32 32) u96 96),(R (R Z1497 u85 85) u125 125),(R (R Z1497 u85 85) u125 125)⟩,⟨(R u110 (R (R Z2397 u78 78) u109 109) 110),Z7158,(R u110 (R (R Z2397 u78 78) u109 109) 110),(R u110 (R (R Z2397 u78 78) u109 109) 110)⟩,Z3575⟩,⟨⟨Z885,(R Z4894 u78 78),Z885,Z885⟩,⟨Z1755,Z5781,Z1755,Z1755⟩,⟨Z2707,Z7371,Z2707,Z2707⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3786,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z908,(R Z4903 u78 78),Z908,Z908⟩,⟨Z1764,(R Z5836 u109 109),Z1764,Z1764⟩,⟨Z2715,Z7390,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z186 1),(R Z4048 u78 78),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1135,(R (R Z5102 u32 32) u96 96),Z1135,Z1135⟩,⟨(R u119 Z2013 119),Z6794,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u57 Z2956 57),Z7650,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4432 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1336 u122 122),(R (R Z5431 u32 32) u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2177,Z6973,Z2177,Z2177⟩,Z3372⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4634 u109 109),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1506,(R (R Z5615 u32 32) u96 96),Z1506,Z1506⟩,⟨(R u111 Z2435 111),Z7177,(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3837,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z967,(R Z4972 u79 79),Z967,Z967⟩,⟨(R u4 Z1825 4),Z6453,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2759 53),Z7426,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z270,Z4126,Z270,Z270⟩,⟨Z1182,Z5137,Z1182,Z1182⟩,⟨Z2055,Z6850,Z2055,Z2055⟩,(R u64 Z3071 64)⟩,⟨⟨(R Z487 u78 78),(R (R Z4454 u32 32) u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1370,(R (R Z5512 u32 32) u96 96),Z1370,Z1370⟩,⟨(R u111 Z2233 111),Z7059,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3422⟩,⟨⟨(R Z677 u46 46),(R (R Z4747 u78 78) u79 79),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5632 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2485 111),Z7197,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3881,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4993 u79 79),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1862 68),Z6735,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u64 Z2874 64),Z7456,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R Z329 u79 79),Z4242,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u57 Z1239 57),(R (R Z5243 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2078,Z6905,Z2078,Z2078⟩,Z3211⟩,⟨⟨(R Z541 u79 79),Z4476,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1419 u32 32),(R Z5559 u109 109),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2272,Z7083,Z2272,Z2272⟩,Z3471⟩,⟨⟨Z760,(R (R (R Z4826 u32 32) u78 78) u96 96),Z760,Z760⟩,⟨Z1594,(R (R Z5649 u32 32) u96 96),Z1594,Z1594⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),Z7299,(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3992 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1098,(R Z5027 u79 79),Z1098,Z1098⟩,⟨(R Z1950 u46 46),Z6768,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z2922 57),Z7568,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4369 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1288,Z1288⟩,⟨(R Z2131 u109 109),Z6930,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u64 (R Z3289 u32 32) 64)⟩,⟨⟨(R u68 Z580 68),Z4554,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1469,(R (R Z5599 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2294,Z7128,Z2294,Z2294⟩,Z3534⟩,⟨⟨(R u1 Z825 1),(R Z4855 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1715,Z5708,Z1715,Z1715⟩,⟨Z2690,Z7344,Z2690,Z2690⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z916,(R (R (R Z4939 u32 32) u79 79) u96 96),Z916,Z916⟩,⟨Z1787,Z5852,Z1787,Z1787⟩,⟨(R u53 Z2722 53),Z7404,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z225 u85 85) u101 101),(R (R (R Z4070 u32 32) u79 79) u96 96),(R (R Z225 u85 85) u101 101),(R (R Z225 u85 85) u101 101)⟩,⟨(R Z1151 u55 55),(R (R Z5117 u32 32) u96 96),(R Z1151 u55 55),(R Z1151 u55 55)⟩,⟨(R u119 (R u111 Z2023 111) 119),Z6809,(R u119 (R u111 Z2023 111) 119),(R u119 (R u111 Z2023 111) 119)⟩,⟨(R u57 Z3003 57),Z7676,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1340 u122 122),(R (R (R Z5435 u32 32) u96 96) u109 109),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2198,Z7025,Z2198,Z2198⟩,Z3378⟩,⟨⟨Z653,Z4650,Z653,Z653⟩,⟨Z1510,(R (R Z5620 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),Z7181,(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3860,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R Z4980 u32 32) u79 79) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),Z6623,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2763 53),Z7432,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z279 u78 78),Z4150,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1208 u32 32),(R (R Z5209 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2059,Z6884,Z2059,Z2059⟩,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨(R Z492 u78 78),(R (R Z4458 u32 32) u96 96),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1381,(R (R Z5516 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2245,Z7063,Z2245,Z2245⟩,Z3428⟩,⟨⟨Z708,(R Z4761 u78 78),Z708,Z708⟩,⟨Z1565,(R (R Z5636 u32 32) u96 96),Z1565,Z1565⟩,⟨(R u110 Z2495 110),Z7232,(R u110 Z2495 110),(R u110 Z2495 110)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3885,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u68 Z1015 68),(R Z4998 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1874 53),Z6739,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u64 Z2879 64),Z7474,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z334,(R (R Z4262 u32 32) u96 96),Z334,Z334⟩,⟨(R u57 Z1253 57),Z5248,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2082,Z6911,Z2082,Z2082⟩,(R u64 Z3265 64)⟩,⟨⟨(R u4 Z548 4),Z4486,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1429,(R (R Z5587 u32 32) u96 96),Z1429,Z1429⟩,⟨Z2278,Z7096,Z2278,Z2278⟩,Z3491⟩,⟨⟨(R Z781 u32 32),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5654,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2635 u55 55),Z7305,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1113,(R (R Z5034 u79 79) u109 109),Z1113,Z1113⟩,⟨(R u110 Z1968 110),Z6773,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2929 57),Z7582,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4397,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1311,(R (R Z5348 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2151,Z6937,Z2151,Z2151⟩,Z3323⟩,⟨⟨(R u68 Z587 68),Z4570,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1473,(R (R Z5603 u32 32) u96 96),Z1473,Z1473⟩,⟨(R Z2320 u46 46),Z7137,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3547⟩,⟨⟨(R (R Z859 u85 85) u113 113),(R (R Z4876 u78 78) u109 109),(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,⟨Z1729,(R Z5730 u109 109),Z1729,Z1729⟩,⟨Z2697,Z7355,Z2697,Z2697⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R (R Z4944 u79 79) u109 109),Z935,Z935⟩,⟨Z1802,Z5870,Z1802,Z1802⟩,⟨(R u53 Z2732 53),Z7412,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z243,(R (R Z4092 u79 79) u109 109),Z243,Z243⟩,⟨Z1160,(R (R Z5121 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2034,Z6821,Z2034,Z2034⟩,⟨(R u57 Z3013 57),Z7806,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z446,(R (R Z4442 u32 32) u96 96),Z446,Z446⟩,⟨Z1347,(R (R Z5440 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u111 Z2216 111),Z7044,(R u111 Z2216 111),(R u111 Z2216 111)⟩,Z3386⟩,⟨⟨Z658,Z4694,Z658,Z658⟩,⟨Z1520,(R (R Z5624 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u64 Z2471 64),Z7189,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3873,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z984 4),(R (R (R Z4984 u32 32) u79 79) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z6718,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u119 (R u117 Z2836 117) 119),Z7439,(R u119 (R u117 Z2836 117) 119),(R u119 (R u117 Z2836 117) 119)⟩⟩,⟨⟨Z301,Z4166,Z301,Z301⟩,⟨Z1224,(R (R Z5235 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2067,Z6889,Z2067,Z2067⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z514,(R (R Z4464 u32 32) u96 96),Z514,Z514⟩,⟨(R Z1392 u123 123),(R (R Z5520 u32 32) u96 96),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2264,Z7070,Z2264,Z2264⟩,Z3454⟩,⟨⟨Z716,(R Z4789 u78 78),Z716,Z716⟩,⟨Z1569,(R (R Z5640 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2576,Z7260,Z2576,Z2576⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3891,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u53 Z1038 53),(R (R Z5004 u79 79) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1888 53),Z6746,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2904,Z7502,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z341 4),Z4278,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1270 121),Z5308,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2095 57),Z6920,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u64 Z3270 64)⟩,⟨⟨(R u4 Z557 4),Z4496,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1441 u96 96),(R (R Z5591 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2284,Z7108,Z2284,Z2284⟩,Z3500⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4834 u32 32) u78 78) u96 96),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u1 Z1663 1),Z5669,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,Z7326,Z2649,Z2649⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4012 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R Z1124 u85 85) u118 118),(R Z5049 u79 79),(R (R Z1124 u85 85) u118 118),(R (R Z1124 u85 85) u118 118)⟩,⟨(R (R Z1998 u47 47) u55 55),Z6780,(R (R Z1998 u47 47) u55 55),(R (R Z1998 u47 47) u55 55)⟩,⟨(R u57 Z2948 57),Z7633,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4421 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1316,Z5353,Z1316,Z1316⟩,⟨(R Z2161 u46 46),Z6941,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3337⟩,⟨⟨Z599,Z4586,Z599,Z599⟩,⟨Z1485,(R (R Z5607 u32 32) u96 96),Z1485,Z1485⟩,⟨(R u110 Z2388 110),Z7147,(R u110 Z2388 110),(R u110 Z2388 110)⟩,Z3566⟩,⟨⟨Z877,(R Z4887 u78 78),Z877,Z877⟩,⟨Z1738,Z5760,Z1738,Z1738⟩,⟨Z2703,Z7362,Z2703,Z2703⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3829,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z942,(R Z4955 u79 79),Z942,Z942⟩,⟨Z1815,Z6121,Z1815,Z1815⟩,⟨(R u53 Z2755 53),Z7421,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z251,(R Z4112 u79 79),Z251,Z251⟩,⟨(R u119 Z1165 119),(R (R Z5125 u32 32) u96 96),(R u119 Z1165 119),(R u119 Z1165 119)⟩,⟨Z2051,Z6830,Z2051,Z2051⟩,(R u64 Z3058 64)⟩,⟨⟨Z461,(R (R Z4446 u32 32) u96 96),Z461,Z461⟩,⟨Z1364,Z5479,Z1364,Z1364⟩,⟨(R u111 Z2222 111),Z7055,(R u111 Z2222 111),(R u111 Z2222 111)⟩,Z3415⟩,⟨⟨Z666,(R (R Z4736 u78 78) u79 79),Z666,Z666⟩,⟨Z1544,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1544,Z1544⟩,⟨(R (R Z2476 u46 46) u47 47),Z7193,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,Z3625⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3877,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z990 4),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1854 68),Z6726,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u119 (R u117 Z2846 117) 119),Z7451,(R u119 (R u117 Z2846 117) 119),(R u119 (R u117 Z2846 117) 119)⟩⟩,⟨⟨Z306,Z4206,Z306,Z306⟩,⟨(R Z1232 u96 96),(R (R (R Z5239 u32 32) u96 96) u109 109),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2072,Z6896,Z2072,Z2072⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z523,(R (R Z4468 u32 32) u96 96),Z523,Z523⟩,⟨Z1398,Z5538,Z1398,Z1398⟩,⟨Z2268,Z7074,Z2268,Z2268⟩,Z3465⟩,⟨⟨(R Z728 u47 47),(R (R (R Z4813 u32 32) u78 78) u96 96),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨Z1573,(R (R Z5645 u32 32) u96 96),Z1573,Z1573⟩,⟨Z2602,Z7295,Z2602,Z2602⟩,Z3683⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3982 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1090,(R Z5010 u79 79),Z1090,Z1090⟩,⟨(R Z1945 u46 46),Z6755,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2917 57),Z7520,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4302,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1277 121),(R (R Z5340 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z6924,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u64 Z3278 64)⟩,⟨⟨(R u4 Z564 4),Z4512,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1445 u96 96),(R (R Z5595 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2290,Z7113,Z2290,Z2290⟩,Z3527⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4838 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u65 Z1700 65),(R Z5684 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,Z7337,Z2667,Z2667⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4026 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1128 u118 118),(R (R Z5060 u32 32) u96 96),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u119 Z2009 119),Z6784,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u57 Z2952 57),Z7644,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4428 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1322,Z5416,Z1322,Z1322⟩,⟨(R u110 Z2167 110),Z6957,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3353⟩,⟨⟨Z615,(R Z4626 u109 109),Z615,Z615⟩,⟨(R (R Z1498 u85 85) u125 125),(R (R Z5611 u32 32) u96 96),(R (R Z1498 u85 85) u125 125),(R (R Z1498 u85 85) u125 125)⟩,⟨(R u110 (R (R Z2398 u78 78) u109 109) 110),Z7161,(R u110 (R (R Z2398 u78 78) u109 109) 110),(R u110 (R (R Z2398 u78 78) u109 109) 110)⟩,Z3577⟩,⟨⟨Z887,(R Z4895 u78 78),Z887,Z887⟩,⟨Z1760,Z5787,Z1760,Z1760⟩,⟨Z2709,Z7372,Z2709,Z2709⟩,Z3775⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27781 ok27781)
