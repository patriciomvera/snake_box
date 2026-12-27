import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s39184 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522861) (lf 828750302433181718) (lf 90117)) (node (lf 8412490009117514285188) (lf 1026938371710943318) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940559313576148996) (lf 963864884700430380) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1908841) (lf 1022408384407977998) (lf 1908841) (lf 1908841))) (node (node (lf 1646761) (lf 3375461) (lf 936849888300892216) (lf 1646761)) (node (lf 90671650296583557193433100) (lf 918828887084204060) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 44535388921869) (lf 1135002771931398190) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735087) (lf 846767996055027750) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940557) (lf 6442680325) (lf 6936804530807277813808) (lf 14026940557)) (node (lf 97318457409680) (lf 1135024762163740700) (lf 97318457409680) (lf 97318457409680)) (node (lf 941365585509941392) (lf 963872581281824826) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66527500640313) (lf 140752723869788) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 837756402512576650) (lf 95666572230702) (lf 1153035866970128452) (lf 837756402512576650)) (node (lf 1548349) (lf 918821192918990878) (lf 1548349) (lf 1548349)) (node (lf 68725987057693) (lf 1117010363385905238) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249059068) (lf 7674584203072756809742) (lf 17249059068) (lf 17249059068)))) (node (node (node (lf 1597575) (lf 3391803) (lf 891795195900248086) (lf 1597575)) (node (lf 127005338427555) (lf 138547391594592) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217821735768226848774) (lf 1116987273641852972) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150634525732254580904) (lf 1022424877485293588) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1155085) (lf 3375473) (lf 104464342827070) (lf 1155085)) (node (lf 6936768500368374268044) (lf 1026916379263352860) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323533) (lf 1035940071326974004) (lf 130306155323533) (lf 130306155323533)) (node (lf 974965) (lf 1044959919931719728) (lf 974965) (lf 974965))) (node (node (lf 29139004497941) (lf 918821194462494750) (lf 855780692532379696) (lf 29139004497941)) (node (lf 93091568025198314593337364) (lf 1144040757645852700) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 120960776175764) (lf 1135009369001164858) (lf 120960776175764) (lf 120960776175764)) (node (lf 141303956185305) (lf 855771899526365196) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 52228882915351) (lf 136348368306228) (lf 140751984640088) (lf 52228882915351)) (node (lf 8389107741) (lf 9150548917749667250206) (lf 8389107741) (lf 8389107741)) (node (lf 53332690051161) (lf 126451354222688) (lf 53332690051161) (lf 53332690051161)) (node (lf 3260681) (lf 7674701296663068655630) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1613957) (lf 3342661) (lf 7674692296060883664922) (lf 1613957)) (node (lf 11879653543) (lf 1135033558861054054) (lf 11879653543) (lf 11879653543)) (node (lf 5973286983) (lf 8486340039101441851438) (lf 5973286983) (lf 5973286983)) (node (lf 1958091) (lf 846761398985261082) (lf 1958091) (lf 1958091))) (node (node (lf 918828891648401540) (lf 3506553) (lf 140751985180760) (lf 918828891648401540)) (node (lf 91277957943850287122169894) (lf 139646432870428) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232104534031) (lf 1144031961552699444) (lf 52232104534031) (lf 52232104534031)) (node (lf 135256306630834) (lf 972880880249536572) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 10671546515) (lf 1144001175831429150) (lf 140749300285488) (lf 10671546515)) (node (lf 16577454231) (lf 7527055295275178770462) (lf 16577454231) (lf 16577454231)) (node (lf 135804250415303) (lf 1135019264605683788) (lf 135804250415303) (lf 135804250415303)) (node (lf 14020088513050675216444) (lf 7674692288364302270476) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 87421577519247) (lf 1116994971095728186) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 9298194927933650157598) (lf 8523341855) (lf 8523341855)) (node (lf 1859747) (lf 1117019159479058534) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 720658413683654676) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598041) (lf 3178833) (lf 828753601639153702) (lf 598041)) (node (lf 11611234467) (lf 783713199668314140) (lf 11611234467) (lf 11611234467)) (node (lf 15638077641) (lf 963865985285799982) (lf 15638077641) (lf 15638077641)) (node (lf 7315497005) (lf 15235022942) (lf 7315497005) (lf 7315497005))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 7674728330355460833316) (lf 7600842263877932630150)) (node (lf 8781505959233624260750) (lf 1117004865827602460) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071970524325265550) (lf 139646433361972) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8121147495) (lf 1022431477910601798) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780629) (lf 95666437521454) (lf 8117504244514963456060) (lf 10805780629)) (node (lf 1531963) (lf 86868935213086) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 113257214640206) (lf 14564384969) (lf 14564384969)) (node (lf 14093884496544902529118) (lf 675618015739559950) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2617548835) (lf 963883579015348302) (lf 2617548835) (lf 2617548835)) (node (lf 4228358201) (lf 837764092583641132) (lf 4228358201) (lf 4228358201)) (node (lf 57731273252903) (lf 1022408384273760268) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490079) (lf 1153018271562596372) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 286731) (lf 3457327) (lf 936836693490270230) (lf 286731)) (node (lf 1368103) (lf 117656804786262) (lf 1368103) (lf 1368103)) (node (lf 125907840311491) (lf 1026915279752134700) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129454243913) (lf 1022425976594284558) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1812045835) (lf 3539301) (lf 140749837697080) (lf 1812045835)) (node (lf 90673421238059478307602444) (lf 1026915279751708700) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132727140365) (lf 9372080992216517935150) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 1022431475763118118) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 126450682527751) (lf 7010609521500759752752) (lf 1204243)) (node (lf 3959857203) (lf 7516979228) (lf 3959857203) (lf 3959857203)) (node (lf 114912656949392) (lf 9371909862027747311674) (lf 114912656949392) (lf 114912656949392)) (node (lf 13872496543862660726840) (lf 720654015100207116) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 33537051025421) (lf 102263507337268) (lf 8117504250012521594950) (lf 33537051025421)) (node (lf 8389107771) (lf 7896134291938117009438) (lf 8389107771) (lf 8389107771)) (node (lf 16980353229) (lf 9298185951520720978006) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 7674593210272011567118) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335443) (lf 3522875) (lf 1153035863883120662) (lf 1335443)) (node (lf 1384489) (lf 1035953267547095140) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 837765192095268910) (lf 118211393151171) (lf 118211393151171)) (node (lf 893027) (lf 124805308399638) (lf 893027) (lf 893027))) (node (node (lf 42334217805837) (lf 3482023) (lf 1044942876427747396) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 1135002771930857500) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 1144026463994478644) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007735) (lf 846777891659677752) (lf 1007735) (lf 1007735))) (node (node (lf 10182836931263069331460) (lf 963857190736281630) (lf 7969876242132420296752) (lf 10182836931263069331460)) (node (lf 12416606359) (lf 1135043453861691420) (lf 12416606359) (lf 12416606359)) (node (lf 1761367) (lf 7896134317226884448332) (lf 1761367) (lf 1761367)) (node (lf 9445854497302812360920) (lf 1044923083876270092) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 34636696838159) (lf 139646903238708) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723570745373) (lf 1035914782559698974) (lf 68723570745373) (lf 68723570745373)) (node (lf 12986944728738600517712) (lf 136347495825504) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 882783598598979598) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581639) (lf 3260743) (lf 1153035864151556122) (lf 581639)) (node (lf 12416524453) (lf 136347495825413) (lf 12416524453) (lf 12416524453)) (node (lf 7047028805) (lf 9371783754641110941742) (lf 7047028805) (lf 7047028805)) (node (lf 1663147) (lf 124805711134758) (lf 1663147) (lf 1663147))) (node (node (lf 43433863667727) (lf 3375485) (lf 127554087092318) (lf 43433863667727)) (node (lf 91277957943849737030778894) (lf 102261024309276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465358) (lf 136347495694388) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8121131061) (lf 140750105632828) (lf 8121131061) (lf 8121131061))) (node (node (lf 7895918115861830975622) (lf 927836090164428844) (lf 7674728341350577111096) (lf 7895918115861830975622)) (node (lf 1107989974287270038) (lf 8412499010814847860766) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 135254427492550) (lf 1117004865827897420) (lf 135254427492550) (lf 135254427492550)) (node (lf 141304224719037) (lf 1153025967607234572) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 7010483411371519295630) (lf 963882479369502796) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 69823216607263) (lf 1144001175227334686) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598678076773038304280612) (lf 9372063008604333998182) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 792721505279934484) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253511) (lf 3473751) (lf 1044926383753330726) (lf 1253511)) (node (lf 12550791339) (lf 927828389891653660) (lf 12550791339) (lf 12550791339)) (node (lf 5302214723) (lf 95665028595758) (lf 5302214723) (lf 5302214723)) (node (lf 16980484301) (lf 1022413883442593828) (lf 16980484301) (lf 16980484301))) (node (node (lf 1140973581) (lf 94567060045852) (lf 1153049058962374692) (lf 1140973581)) (node (lf 7583703087) (lf 113256140750876) (lf 7583703087) (lf 7583703087)) (node (lf 53331750412361) (lf 7600977394952135344186) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798679) (lf 140752723689542) (lf 7986798679) (lf 7986798679))) (node (node (lf 14563942553) (lf 927837189676056622) (lf 1153040264479834172) (lf 14563942553)) (node (lf 94905178115550791936065562) (lf 7527109338470707314718) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885001) (lf 1026933972255146062) (lf 16711885001) (lf 16711885001)) (node (lf 115457101795695841518534718) (lf 747685508603494414) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12013854883) (lf 1026933973798649934) (lf 12013854883) (lf 12013854883)) (node (lf 1441185969646010416) (lf 1135001672419278892) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 108203214782563297027211302) (lf 1022421578413490188) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260709) (lf 1153025968144105492) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 140748227002390) (lf 77978150488493595035746308)) (node (lf 88859811084653856798556166) (lf 125353251864672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412634141899923931268) (lf 1144008871808598060) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108807751456828358694338600) (lf 124804099981326) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11476770955) (lf 3457383) (lf 972880884343177276) (lf 11476770955)) (node (lf 95119232770189) (lf 1135001672419213340) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827885064449117683724) (lf 1035930175722176564) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1144045712428351662) (lf 846773493613166640) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10134659219) (lf 136348502523932) (lf 7969840213335401267248) (lf 10134659219)) (node (lf 12550824099) (lf 1035953265466703900) (lf 12550824099) (lf 12550824099)) (node (lf 14832836757) (lf 1135009369001033786) (lf 14832836757) (lf 14832836757)) (node (lf 136905775456473) (lf 7231790286609372577804) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51129237020685) (lf 113258623778868) (lf 140750776680518) (lf 51129237020685)) (node (lf 33539064438813) (lf 927828392173748254) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690001951) (lf 1117010363386036310) (lf 53332690001951) (lf 53332690001951)) (node (lf 3449251) (lf 8560081961807954444302) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1089541) (lf 3440961) (lf 846764701211131930) (lf 1089541)) (node (lf 7046766631) (lf 1117018060839911524) (lf 7046766631) (lf 7046766631)) (node (lf 7896134315035445444742) (lf 95665028235310) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811051) (lf 846759199962005526) (lf 811051) (lf 811051))) (node (node (lf 81000834017453136196747268) (lf 3424627) (lf 140750777221190) (lf 81000834017453136196747268)) (node (lf 34637904994347) (lf 113254932578332) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854109071898083468) (lf 1117005965339246644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811059) (lf 140752723574840) (lf 811059) (lf 811059))) (node (node (lf 47830836387863) (lf 1035914784640122910) (lf 8117504237917893689392) (lf 47830836387863)) (node (lf 12416508055) (lf 774706000816341022) (lf 12416508055) (lf 12416508055)) (node (lf 52232775720983) (lf 963882476886474828) (lf 52232775720983) (lf 52232775720983)) (node (lf 9445854497302006923448) (lf 7674593209172499939340) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10551960982613777399830) (lf 927843786880041018) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138551150198956) (lf 1144001175227203614) (lf 138551150198956) (lf 138551150198956)) (node (lf 1585320401323098192) (lf 1144050653250650208) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162383) (lf 8117504219226196017166) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1630343) (lf 3391821) (lf 792723705108496420) (lf 1630343)) (node (lf 15637881001) (lf 138547391594608) (lf 15637881001) (lf 15637881001)) (node (lf 13490512069) (lf 918829989012013102) (lf 13490512069) (lf 13490512069)) (node (lf 8389533805) (lf 124807187529788) (lf 8389533805) (lf 8389533805))) (node (node (lf 81605370723245044590043142) (lf 3473789) (lf 6936768495413189017636) (lf 81605370723245044590043142)) (node (lf 105015240155279) (lf 1116994970222805020) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405666967751) (lf 125351842578484) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980582645) (lf 104460249186366) (lf 16980582645) (lf 16980582645))) (node (node (lf 5972893719) (lf 1026915279751708677) (lf 1153049060304551992) (lf 5972893719)) (node (lf 1515577) (lf 9297942726354516951070) (lf 1515577) (lf 1515577)) (node (lf 135254360244374) (lf 9372081008709192351820) (lf 135254360244374) (lf 135254360244374)) (node (lf 139104127525053) (lf 936825694615896076) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 855771900802154638) (lf 1035940073407561804) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 105015911243935) (lf 783720896652492844) (lf 105015911243935) (lf 105015911243935)) (node (lf 134705812644005) (lf 1144052852273938544) (lf 134705812644005) (lf 134705812644005)) (node (lf 3293463) (lf 936836693356052500) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253509) (lf 3277145) (lf 855780696961564720) (lf 1253509)) (node (lf 1417261) (lf 1035914782559158300) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 8486529190285791756334) (lf 1679563) (lf 1679563)) (node (lf 7584211047) (lf 1022424878559035428) (lf 7584211047) (lf 7584211047))) (node (node (lf 5435957261) (lf 3489890311) (lf 1153018272770555942) (lf 5435957261)) (node (lf 7583703081) (lf 1117005965339246620) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192781) (lf 918836586081779770) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040055) (lf 124808529166416) (lf 2040055) (lf 2040055))) (node (node (lf 10404098780955983101962) (lf 963865986829303854) (lf 8117504245614475083838) (lf 10404098780955983101962)) (node (lf 103916399648923) (lf 8486340030305348829214) (lf 103916399648923) (lf 103916399648923)) (node (lf 1802442) (lf 1117005965339525198) (lf 1802442) (lf 1802442)) (node (lf 1153061708850118846) (lf 855771899660582926) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 55528894341157) (lf 113257214492679) (lf 55528894341157) (lf 55528894341157)) (node (lf 175925887434800) (lf 9150422824656682041388) (lf 175925887434800) (lf 175925887434800)) (node (lf 135805324288167) (lf 1022435872064864268) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211559) (lf 936830092662407188) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3211577) (lf 7674674279463350894614) (lf 1597573)) (node (lf 11745435815) (lf 8926396512) (lf 11745435815) (lf 11745435815)) (node (lf 56630687948871) (lf 9298185928430976794668) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899561) (lf 1022407285298987028) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624270987) (lf 3359083) (lf 140750106132540) (lf 13624270987)) (node (lf 130304812916909) (lf 918829986595848220) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793849485) (lf 1144016568389681204) (lf 121509793849485) (lf 121509793849485)) (node (lf 111225344864161882050265136) (lf 1022425978875985968) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12013723795) (lf 783713205506916382) (lf 1153024870511509552) (lf 12013723795)) (node (lf 31339638464533) (lf 1144039658134208540) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443482309) (lf 9150620990736868098106) (lf 16443482309) (lf 16443482309)) (node (lf 141303956283577) (lf 720660612170072076) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10478164998020038606860) (lf 125353251864628) (lf 990906273539784784) (lf 10478164998020038606860)) (node (lf 4094074909) (lf 963857188119035934) (lf 4094074909) (lf 4094074909)) (node (lf 69825364418639) (lf 1035953265466703968) (lf 69825364418639) (lf 69825364418639)) (node (lf 3383707) (lf 7010609502809062080526) (lf 3383707) (lf 3383707)))) (node (node (node (lf 565253) (lf 3178821) (lf 87971265757210) (lf 565253)) (node (lf 3825606697) (lf 1144039658738401380) (lf 3825606697) (lf 3825606697)) (node (lf 8486466157489704943750) (lf 7600896323561772761134) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941731) (lf 1022435872735952918) (lf 1941731) (lf 1941731))) (node (node (lf 774698310208405636) (lf 3408249) (lf 1044949473497514064) (lf 774698310208405636)) (node (lf 34637904994319) (lf 126450682724380) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784583) (lf 1026938369496236084) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007219) (lf 1022424880169648188) (lf 2007219) (lf 2007219))) (node (node (lf 10256777027746147745798) (lf 1116979577932939294) (lf 8117540266714912718896) (lf 10256777027746147745798)) (node (lf 12819259543) (lf 9150359766565317345310) (lf 12819259543) (lf 12819259543)) (node (lf 65426780905495) (lf 9298122895628379537484) (lf 65426780905495) (lf 65426780905495)) (node (lf 1007675) (lf 8117360102938608271372) (lf 1007675) (lf 1007675))) (node (node (lf 105014166282395) (lf 1035930177802911802) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228341791) (lf 9298185920734395400222) (lf 4228341791) (lf 4228341791)) (node (lf 811043) (lf 1135032458745348196) (lf 811043) (lf 811043)) (node (lf 3293455) (lf 1153040261392826382) (lf 3293455) (lf 3293455)))) (node (node (node (lf 204817) (lf 3408207) (lf 936838893184614436) (lf 204817)) (node (lf 3959791659) (lf 1144050653720461432) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 927837188266770478) (lf 14027399365) (lf 14027399365)) (node (lf 7315693645) (lf 114359947518032) (lf 7315693645) (lf 7315693645))) (node (node (lf 113811198697611) (lf 3383707) (lf 1153018272636338212) (lf 113811198697611)) (node (lf 8781505959783715651750) (lf 963882476215304220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 936862535504150670) (lf 1117019159478976564) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2072821) (lf 1022435875822960708) (lf 2072821) (lf 2072821))) (node (node (lf 10268893333) (lf 94566926385196) (lf 1153029269363392572) (lf 10268893333)) (node (lf 11511308765289616048152) (lf 927828389891833886) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332287348761) (lf 963883577471844430) (lf 53332287348761) (lf 53332287348761)) (node (lf 1153060608667254972) (lf 720657313769357326) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 10805821592) (lf 1135019265209892940) (lf 10805821592) (lf 10805821592)) (node (lf 17114325167) (lf 8412499018511429255212) (lf 17114325167) (lf 17114325167)) (node (lf 8707908163813707907236) (lf 1022399588180606988) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277083) (lf 1044923084413141012) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1384593) (lf 3408225) (lf 140749300826160) (lf 1384593)) (node (lf 33538393350181) (lf 1144001175226662940) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893197963) (lf 1035923579323858990) (lf 13893197963) (lf 13893197963)) (node (lf 8523735143) (lf 1022438072698765348) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456911) (lf 113254932381701) (lf 846767995719483430) (lf 11879456911)) (node (lf 97318524526737) (lf 1026938369496236060) (lf 97318524526737) (lf 97318524526737)) (node (lf 101553310987325458780586000) (lf 927843784262795322) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781975) (lf 140751448006736) (lf 16577781975) (lf 16577781975))) (node (node (lf 10671579275) (lf 95666572099630) (lf 140750239809598) (lf 10671579275)) (node (lf 855787295844221082) (lf 9371783745845017919518) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1654938) (lf 9372081009808703979598) (lf 1654938) (lf 1654938)) (node (lf 141304359002361) (lf 87970460450830) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88255274414894044227608580) (lf 1144027563976278094) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1017924579749298371) (lf 8412634126500250615852) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 9076870068535266394310) (lf 1022398488803180558) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3375405) (lf 1153049057888632852) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 846764700942696470) (lf 90119)) (node (lf 1026913085091496068) (lf 1035945570965700694) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11953940561512599404548) (lf 8412679162496524402732) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 62129454243941) (lf 1022413881966198798) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7379454317793767374980) (lf 3391845) (lf 990893083829436472) (lf 7379454317793767374980)) (node (lf 90673421238059478307651620) (lf 927836086473162780) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 42336231399437) (lf 1144009971320356910) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 1022424878693253158) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879587985) (lf 8926265372) (lf 7674674293757002055728) (lf 11879587985)) (node (lf 97318457376912) (lf 1144031961552699420) (lf 97318457376912) (lf 97318457376912)) (node (lf 941365585509941392) (lf 8486466146488078221370) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13872496543863466164312) (lf 127558583386206) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15944730714125) (lf 1116988374025961518) (lf 1153042464039993412) (lf 15944730714125)) (node (lf 4094124085) (lf 9150503881753393463326) (lf 4094124085) (lf 4094124085)) (node (lf 68725718491165) (lf 1135024762163822678) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249059064) (lf 1153011674090078222) (lf 17249059064) (lf 17249059064)))) (node (node (node (lf 1204363) (lf 3440955) (lf 7969930271034297679894) (lf 1204363)) (node (lf 15503515811) (lf 138547525812320) (lf 15503515811) (lf 15503515811)) (node (lf 98531217821735768159698950) (lf 1135001672419770412) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020816129196200) (lf 936830092997951508) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 15944059559947) (lf 3408241) (lf 140750240350270) (lf 15944059559947)) (node (lf 8707709976289488486564) (lf 1035923578652311580) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 121509793800333) (lf 112157702848564) (lf 121509793800333) (lf 121509793800333)) (node (lf 958563) (lf 1044931878828441648) (lf 958563) (lf 958563))) (node (node (lf 83417800140907063963435012) (lf 927828393583034398) (lf 8560145030894435418160) (lf 83417800140907063963435012)) (node (lf 93091568025196665124454420) (lf 136347495825436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 134155184308372) (lf 1144016568390123578) (lf 134155184308372) (lf 134155184308372)) (node (lf 141303956185273) (lf 936836692819181580) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 34636696870927) (lf 136347495333895) (lf 140753058463838) (lf 34636696870927)) (node (lf 33538661785629) (lf 9298122870339612098590) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332690051153) (lf 1117019159478976608) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293449) (lf 855762000834707470) (lf 3293449) (lf 3293449)))) (node (node (node (lf 122887) (lf 3162439) (lf 1153024869035114522) (lf 122887)) (node (lf 12416524455) (lf 1135033558995271782) (lf 12416524455) (lf 12416524455)) (node (lf 7047028807) (lf 837765195719196718) (lf 7047028807) (lf 7047028807)) (node (lf 1958059) (lf 1022424877887946778) (lf 1958059) (lf 1958059))) (node (node (lf 1171471) (lf 3539321) (lf 120957017243740) (lf 1171471)) (node (lf 91277957880799342247591950) (lf 918836583665713180) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 52232104501263) (lf 125351037239348) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007157) (lf 990895278759051324) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532435) (lf 783720902088310828) (lf 7010609525898806263864) (lf 118208171532435)) (node (lf 16577257623) (lf 7600842271570151194654) (lf 16577257623) (lf 16577257623)) (node (lf 119311441649815) (lf 1144026463994642508) (lf 119311441649815) (lf 119311441649815)) (node (lf 14020088513050138345532) (lf 1153024868095590412) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 105014032031895) (lf 1135009369605242938) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638576082975) (lf 9371981904228622581790) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876069) (lf 1135033558256975974) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 720660612706942996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598057) (lf 3211601) (lf 846768000148668454) (lf 598057)) (node (lf 12550774955) (lf 86864908501020) (lf 12550774955) (lf 12550774955)) (node (lf 15638143177) (lf 9298122879135705120814) (lf 15638143177) (lf 15638143177)) (node (lf 16980484325) (lf 127558583844968) (lf 16980484325) (lf 16980484325))) (node (node (lf 7600842271574581174406) (lf 3539327) (lf 7674737337554715590692) (lf 7600842271574581174406)) (node (lf 1450033) (lf 1135019264605519900) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1135043453861691444) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 1022435875957178438) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393365) (lf 837765197128482862) (lf 936852082894962748) (lf 12416393365)) (node (lf 94905178124558541550665770) (lf 1116979577059967006) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885015) (lf 1117005965339394126) (lf 16711885015) (lf 16711885015)) (node (lf 14093884496544902529086) (lf 1153003977508569102) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11208532131) (lf 113258623926350) (lf 11208532131) (lf 11208532131)) (node (lf 4228358193) (lf 963864884029063212) (lf 4228358193) (lf 4228358193)) (node (lf 108203214782563847118798918) (lf 1022413881831981068) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178789) (lf 7674674278363839266836) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 548875) (lf 3506479) (lf 990879889018814486) (lf 548875)) (node (lf 56628003282983) (lf 1135024762768031830) (lf 56628003282983) (lf 56628003282983)) (node (lf 15369543875) (lf 94565516967980) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243881) (lf 936826794463068174) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812062219) (lf 3359079) (lf 855787294031331388) (lf 1812062219)) (node (lf 97318390292645) (lf 1035922479140667420) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458639373) (lf 918836583665713204) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114718415) (lf 1044959919260631078) (lf 17114718415) (lf 17114718415))) (node (node (lf 1543675923) (lf 126452897726492) (lf 7231970450385677025328) (lf 1543675923)) (node (lf 1532083) (lf 136347495694364) (lf 1532083) (lf 1532083)) (node (lf 5839151123) (lf 1035930175722487866) (lf 5839151123) (lf 5839151123)) (node (lf 13872496542763149099064) (lf 7674485122781442850828) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 51129237069837) (lf 112155286732805) (lf 936857580453101638) (lf 51129237069837)) (node (lf 33539064504365) (lf 927828391100006430) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980353229) (lf 9371972927815693402198) (lf 16980353229) (lf 16980353229)) (node (lf 3293443) (lf 1153012773601722382) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1153049058022850582) (lf 1597587)) (node (lf 2751782949) (lf 1035953267681312868) (lf 2751782949) (lf 2751782949)) (node (lf 127007486173379) (lf 918829986595897390) (lf 127007486173379) (lf 127007486173379)) (node (lf 893003) (lf 1022407285433204758) (lf 893003) (lf 893003))) (node (node (lf 80999653353768227677749252) (lf 3506545) (lf 936857584882286662) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 1144009971319816220) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 963883575726948404) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974947) (lf 1022420481854636088) (lf 974947) (lf 974947))) (node (node (lf 10268876947) (lf 86870344859678) (lf 8117450194722365145136) (lf 10268876947)) (node (lf 12819308711) (lf 1144050653250650140) (lf 12819308711) (lf 12819308711)) (node (lf 52232775721043) (lf 8412643151291691417676) (lf 52232775721043) (lf 52232775721043)) (node (lf 9445854497302812360888) (lf 140748226920460) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 52228882882575) (lf 139647037456436) (lf 52228882882575) (lf 52228882882575)) (node (lf 139100906021037) (lf 86868935573534) (lf 139100906021037) (lf 139100906021037)) (node (lf 1585320401457348696) (lf 138546787516512) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244301) (lf 1153029266276384782) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171591) (lf 3293511) (lf 1153042461221421082) (lf 1171591)) (node (lf 15637749925) (lf 136348368306288) (lf 15637749925) (lf 15637749925)) (node (lf 5973352521) (lf 7600977388355065577518) (lf 5973352521) (lf 5973352521)) (node (lf 1071986468854513834) (lf 124806382223408) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 81604190059559036492267526) (lf 3391869) (lf 17181179998) (lf 81604190059559036492267526)) (node (lf 97318524510351) (lf 1026922976333217820) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929432590) (lf 138546787385396) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389566565) (lf 140752723607612) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 927836090298646572) (lf 936849883871707192) (lf 1253401)) (node (lf 1107986675349635222) (lf 8486285987109820284958) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 118761685827734) (lf 1135019264605814860) (lf 118761685827734) (lf 118761685827734)) (node (lf 141304224653533) (lf 1153029266142167052) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 720663361889681550) (lf 963882479503720524) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12819325103) (lf 9298275992726942973982) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 9372081023002843512934) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 828750302298963988) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384583) (lf 3178841) (lf 140748629737510) (lf 1384583)) (node (lf 11745452171) (lf 963857187447488540) (lf 11745452171) (lf 11745452171)) (node (lf 5302214667) (lf 1116988373153349678) (lf 5302214667) (lf 5302214667)) (node (lf 16980484269) (lf 1022418281489170468) (lf 16980484269) (lf 16980484269))) (node (node (lf 3288473615) (lf 95666437472284) (lf 6789194543922755797030) (lf 3288473615)) (node (lf 62125695672361) (lf 1026933971449659420) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192783) (lf 7896125300132025040954) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114800375) (lf 972891875365814352) (lf 17114800375) (lf 17114800375))) (node (node (lf 14564139161) (lf 927837185984806919) (lf 1153042463503122492) (lf 14564139161)) (node (lf 94905178124557991190806554) (lf 7600896314765679738910) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711884953) (lf 9371972923417646891086) (lf 16711884953) (lf 16711884953)) (node (lf 141304358953151) (lf 792721504877281294) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 8338730055520019054755) (lf 1035941173053407310) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926021685304) (lf 7896044227642150830124) (lf 175926021685304) (lf 175926021685304)) (node (lf 131407277777095) (lf 1022424876948422668) (lf 131407277777095) (lf 131407277777095)) (node (lf 3309861) (lf 7674728321559367811092) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 7674584207470803320854) (lf 1138821)) (node (lf 10847144904496058220550) (lf 125353386082400) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1630279) (lf 8486529189186280128556) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487591464) (lf 1044959917650018318) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 13624254603) (lf 3211625) (lf 990895282852692028) (lf 13624254603)) (node (lf 103915728511141) (lf 1144008871808172060) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939109294114947084) (lf 102262098051124) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129454063665) (lf 1022420481317765168) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 138547525812252) (lf 8117414165925346115632) (lf 10403094675)) (node (lf 12550824083) (lf 125351842578460) (lf 12550824083) (lf 12550824083)) (node (lf 16443449541) (lf 1144016568389992506) (lf 16443449541) (lf 16443449541)) (node (lf 136905775325369) (lf 7674512144379207122956) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 51131384569877) (lf 113258757996596) (lf 8117540284307098763344) (lf 51131384569877)) (node (lf 68723570860077) (lf 9150512888952648220702) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701903) (lf 1135024762163953750) (lf 69825498701903) (lf 69825498701903)) (node (lf 3482023) (lf 1153018271159943182) (lf 3482023) (lf 3482023)))) (node (node (node (lf 106501) (lf 3473729) (lf 855771900465889306) (lf 106501)) (node (lf 3288670245) (lf 1117018059967332359) (lf 3288670245) (lf 3288670245)) (node (lf 8486430125394151096454) (lf 1116988373152989230) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 1022424877619511318) (lf 614443) (lf 614443))) (node (node (lf 81000834017453136398098436) (lf 3473779) (lf 972891879459455056) (lf 81000834017453136398098436)) (node (lf 26941189349391) (lf 117653515960348) (lf 26941189349391) (lf 26941189349391)) (node (lf 1695823) (lf 1135020364117164084) (lf 1695823) (lf 1695823)) (node (lf 111830139851395718072385586) (lf 855787289937690684) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 47830836371475) (lf 1035914784774340638) (lf 936845485825196080) (lf 47830836371475)) (node (lf 16577405095) (lf 6862963501421172195358) (lf 16577405095) (lf 16577405095)) (node (lf 48934106488855) (lf 8412679180088710447180) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445854496202495295672) (lf 6936768482219049484300) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 10551960982613777399822) (lf 963872583899070522) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 16912982188) (lf 8486529181489698734110) (lf 16912982188) (lf 16912982188)) (node (lf 827491) (lf 1144052852273938528) (lf 827491) (lf 827491)) (node (lf 3211535) (lf 936826794127523854) (lf 3211535) (lf 3211535)))) (node (node (node (lf 139271) (lf 3457357) (lf 828752502127525924) (lf 139271)) (node (lf 1400875) (lf 139646903238768) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 9371864819434403758126) (lf 14027399367) (lf 14027399367)) (node (lf 7584194637) (lf 124807321747518) (lf 7584194637) (lf 7584194637))) (node (node (lf 81605370723245044522893318) (lf 3506557) (lf 7010555471708161441828) (lf 81605370723245044522893318)) (node (lf 96218744414351) (lf 1135009369000722460) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 1117018059967332404) (lf 114912858267791) (lf 114912858267791)) (node (lf 16712114405) (lf 140752723623998) (lf 16712114405) (lf 16712114405))) (node (node (lf 3825410069) (lf 1026915281966759980) (lf 7674701321951836094524) (lf 3825410069)) (node (lf 3825639449) (lf 9371729702649489375262) (lf 3825639449) (lf 3825639449)) (node (lf 1777753) (lf 963883576398102606) (lf 1777753) (lf 1777753)) (node (lf 1153060609204256988) (lf 1153035863212032012) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 855771350710796430) (lf 112159112429644) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140200551866543) (lf 7600842279266732589100) (lf 140200551866543) (lf 140200551866543)) (node (lf 128108474179749) (lf 9372081032898448162936) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326231) (lf 972865490375082004) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1384581) (lf 3342681) (lf 936845490254381104) (lf 1384581)) (node (lf 26941055131661) (lf 86868935032860) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758980235) (lf 1026916380069101614) (lf 13758980235) (lf 13758980235)) (node (lf 8523751535) (lf 1022425978070679588) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436219409) (lf 9060122652) (lf 8560118003799113007142) (lf 5436219409)) (node (lf 7583703057) (lf 1135020364117164060) (lf 7583703057) (lf 7583703057)) (node (lf 62127843418129) (lf 9298077849736501100602) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114783975) (lf 1044959922079203408) (lf 17114783975) (lf 17114783975))) (node (node (lf 102815008776339) (lf 95663954444293) (lf 936853182406590526) (lf 102815008776339)) (node (lf 105015911276699) (lf 837756399626174494) (lf 105015911276699) (lf 105015911276699)) (node (lf 1802394) (lf 1135020364117442638) (lf 1802394) (lf 1802394)) (node (lf 140754603131070) (lf 891800696679612430) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 88253503491431971867082756) (lf 113258758275150) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 9297996777246626889772) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 124803965763596) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227943) (lf 1153035863748902932) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 7674692293861860409366) (lf 1138823)) (node (lf 127005338443943) (lf 9060614240) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 9371972904725949218860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020816129425608) (lf 1022418280415428628) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476885643) (lf 3391851) (lf 936853186835775550) (lf 11476885643)) (node (lf 130304007577741) (lf 927837185984806940) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 927853678659469364) (lf 121510062301381) (lf 121510062301381)) (node (lf 13577312605488510795824) (lf 936845486160740400) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12013756563) (lf 86870344499230) (lf 7231979457584931782704) (lf 12013756563)) (node (lf 33538661720085) (lf 126451354222620) (lf 33538661720085) (lf 33538661720085)) (node (lf 14832672917) (lf 9298194943326812946490) (lf 14832672917) (lf 14832672917)) (node (lf 136905641238745) (lf 792721504743063564) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1302559) (lf 125351036878855) (lf 1153042464845299792) (lf 1302559)) (node (lf 8389107765) (lf 8412679154799943008286) (lf 8389107765) (lf 8389107765)) (node (lf 52232641437727) (lf 125351842578528) (lf 52232641437727) (lf 52232641437727)) (node (lf 3178761) (lf 7674692289463813898254) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1155205) (lf 3195205) (lf 140748227035162) (lf 1155205)) (node (lf 7046832169) (lf 126452763590758) (lf 7046832169) (lf 7046832169)) (node (lf 1646665) (lf 7896044228741662457902) (lf 1646665) (lf 1646665)) (node (lf 1941707) (lf 124804636852246) (lf 1941707) (lf 1941707))) (node (node (lf 918813498284261508) (lf 3424633) (lf 140751448309840) (lf 918813498284261508)) (node (lf 25841409253391) (lf 7516618780) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535523106831) (lf 117655261069364) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023651) (lf 891816086956720188) (lf 2023651) (lf 2023651))) (node (node (lf 10256777031044749778950) (lf 1134993976442454046) (lf 1153040263674527792) (lf 10256777031044749778950)) (node (lf 12013854871) (lf 9297933719155262193694) (lf 12013854871) (lf 12013854871)) (node (lf 103367511432038939215151126) (lf 9371909871923351961676) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 1153018271025725452) (lf 2072701) (lf 2072701))) (node (node (lf 88521357582479) (lf 1035930177937129530) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341883) (lf 9371972897029367824414) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 1144039658134306916) (lf 1876195) (lf 1876195)) (node (lf 3326223) (lf 1044913185855619086) (lf 3326223) (lf 3326223)))) (node (node (node (lf 335889) (lf 3440975) (lf 90170691665956) (lf 335889)) (node (lf 3959808043) (lf 1144052852743716988) (lf 3959808043) (lf 3959808043)) (node (lf 14564270277) (lf 9298086850338686091310) (lf 14564270277) (lf 14564270277)) (node (lf 7315693613) (lf 124808529707088) (lf 7315693613) (lf 7315693613))) (node (node (lf 113811198828687) (lf 3408255) (lf 8560118002699601379364) (lf 113811198828687)) (node (lf 8781442908838841073806) (lf 112156629106716) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781587041621250719886) (lf 1144040757645852724) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2007269) (lf 124807723860036) (lf 2007269) (lf 2007269))) (node (node (lf 10805780631) (lf 94565516541959) (lf 7674737350748855124028) (lf 10805780631)) (node (lf 16711622825) (lf 963857187447668766) (lf 16711622825) (lf 16711622825)) (node (lf 12691792317210438467608) (lf 9150548944137946316878) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1139544861982818492) (lf 7674512145478718750734) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 10805821584) (lf 1144026464464650316) (lf 10805821584) (lf 10805821584)) (node (lf 17114325151) (lf 9150368781461153497132) (lf 17114325151) (lf 17114325151)) (node (lf 9003056068993060733092) (lf 1022401787203895308) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391773) (lf 140748226986004) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1646737) (lf 3473761) (lf 846777895753318456) (lf 1646737)) (node (lf 26941055082509) (lf 783720896249823260) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663171) (lf 9150620984139798331438) (lf 1663171) (lf 1663171)) (node (lf 7449927759) (lf 1044959919126413348) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940559) (lf 113254932381703) (lf 1153024869840420902) (lf 14026940559)) (node (lf 797232803100295312) (lf 1035945568885194780) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553901350691461164236816) (lf 8486430117691059191866) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023655) (lf 124809066037336) (lf 2023655) (lf 2023655))) (node (node (lf 12550660251) (lf 1026916381478387758) (lf 7674737355146901635140) (lf 12550660251)) (node (lf 855787295844155546) (lf 7600977379558972555294) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810525) (lf 1026938369496318038) (lf 1810525) (lf 1810525)) (node (lf 141304291885304) (lf 1044923084010487822) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 125905692565667) (lf 1144027564110495822) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 927836087681400876) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 1022399588314824718) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391789) (lf 720660612841160726) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 155655) (lf 3408175) (lf 855771900197453846) (lf 155655)) (node (lf 1026915284114751620) (lf 1035945571099918422) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940561512800755716) (lf 963864885774172204) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66527500755045) (lf 846754801915494414) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1138699) (lf 3424613) (lf 101165807943736) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 963864884028997660) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 51132727140421) (lf 9298276001523035996206) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718439) (lf 1022425978204897318) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071633) (lf 9060483100) (lf 8560118009296671146032) (lf 14027071633)) (node (lf 97318323159184) (lf 125351037239324) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912791199888) (lf 963872582355566650) (lf 114912791199888) (lf 114912791199888)) (node (lf 13872496543863466164280) (lf 17181728862) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 33537051025429) (lf 1135002772535476270) (lf 1153049061109858372) (lf 33537051025429)) (node (lf 4094124077) (lf 9298077834343338311710) (lf 4094124077) (lf 4094124077)) (node (lf 1810637) (lf 1144031961552781398) (lf 1810637) (lf 1810637)) (node (lf 17249042680) (lf 6936723447322287325198) (lf 17249042680) (lf 17249042680)))) (node (node (node (lf 1335435) (lf 3473723) (lf 8117504223624242528278) (lf 1335435)) (node (lf 15503581351) (lf 139646903238752) (lf 15503581351) (lf 15503581351)) (node (lf 113812943986883) (lf 1144008871808729132) (lf 113812943986883) (lf 113812943986883)) (node (lf 1117020815994978472) (lf 1044959918052671508) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 42333143932939) (lf 3441009) (lf 936856485370658884) (lf 42333143932939)) (node (lf 8707655931444491223180) (lf 95665028186140) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960629901) (lf 1117004865827602484) (lf 130306960629901) (lf 130306960629901)) (node (lf 958547) (lf 140749300326448) (lf 958547) (lf 958547))) (node (node (lf 10182728842672787832836) (lf 927828393717252126) (lf 1153025970023153712) (lf 10182728842672787832836)) (node (lf 12819308723) (lf 138546787516444) (lf 12819308723) (lf 12819308723)) (node (lf 134154915709076) (lf 9372062984415078187066) (lf 134154915709076) (lf 134154915709076)) (node (lf 141303956054201) (lf 990879888347725836) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 52228882915343) (lf 136348502523956) (lf 52228882915343) (lf 52228882915343)) (node (lf 68723570810925) (lf 9371909846634584522782) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690018385) (lf 1135033558256894048) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326217) (lf 7305793436785970806798) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3211591) (lf 1153025968546758682) (lf 188423)) (node (lf 15637749927) (lf 1144040758115811430) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 9150422825756193669166) (lf 5436416069) (lf 5436416069)) (node (lf 1859787) (lf 140752723329050) (lf 1859787) (lf 1859787))) (node (node (lf 43432789811215) (lf 3187075) (lf 1044956070567280732) (lf 43432789811215)) (node (lf 91277957943850287122169870) (lf 927843783054671900) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644900102929465414) (lf 126450683084852) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 8389599349) (lf 103360737558588) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642899) (lf 94566925893676) (lf 7674692312553558081592) (lf 14429642899)) (node (lf 855785096216887446) (lf 7895990176750040891422) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 135804250415255) (lf 9371972922318135263308) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852565098911132447113276) (lf 7674701295563557027852) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 105014032031887) (lf 927853682350473292) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216705583) (lf 1116979577060458526) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731139018789) (lf 1144040757645934694) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293461) (lf 1153006176934510612) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605869320014184452) (lf 3244369) (lf 936839992696242214) (lf 79791760605869320014184452)) (node (lf 11611234443) (lf 837756396002066460) (lf 11611234443) (lf 11611234443)) (node (lf 1663051) (lf 9371909855430677545006) (lf 1663051) (lf 1663051)) (node (lf 15906676941) (lf 17181728928) (lf 15906676941) (lf 15906676941))) (node (node (lf 7600842271574514024582) (lf 8926265351) (lf 936838888755429412) (lf 7600842271574514024582)) (node (lf 3288719405) (lf 1144026463994478620) (lf 3288719405) (lf 3288719405)) (node (lf 53331750412365) (lf 1144050653250650164) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800679) (lf 124807858077766) (lf 8523800679) (lf 8523800679))) (node (node (lf 14563877013) (lf 918829990421299246) (lf 8560226102284798001212) (lf 14563877013)) (node (lf 94905178124558541550665754) (lf 1134993975837884446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564384921) (lf 1135020364117311566) (lf 14564384921) (lf 14564384921)) (node (lf 14093884496544902398014) (lf 720660612304289806) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11476967587) (lf 113258758144078) (lf 11476967587) (lf 11476967587)) (node (lf 4228325425) (lf 1026915279751774252) (lf 4228325425) (lf 4228325425)) (node (lf 108203214782563847118798886) (lf 1022418279878557708) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195173) (lf 7674692292762348781588) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3522863) (lf 87970997321750) (lf 286739)) (node (lf 56628003266595) (lf 1144031962022789206) (lf 56628003266595) (lf 56628003266595)) (node (lf 13758963909) (lf 1116987273641721900) (lf 13758963909) (lf 13758963909)) (node (lf 66528037642341) (lf 1022431474152505358) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9597722763) (lf 3408231) (lf 882808891795603516) (lf 9597722763)) (node (lf 97318390292621) (lf 94565516541980) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827939109294114947140) (lf 963872580610506804) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718383) (lf 140752723427366) (lf 17114718383) (lf 17114718383))) (node (node (lf 1812111379) (lf 8926396444) (lf 7305757426680649449520) (lf 1812111379)) (node (lf 1466531) (lf 138546787385372) (lf 1466531) (lf 1466531)) (node (lf 14832836805) (lf 102262098362426) (lf 14832836805) (lf 14832836805)) (node (lf 141303956299993) (lf 720657313635139596) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 51131384569883) (lf 112159112134708) (lf 1153035867104346182) (lf 51131384569883)) (node (lf 33539064504349) (lf 8412643126002923978782) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690001999) (lf 1035945569556414550) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326211) (lf 6936768483318561112078) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597603) (lf 3375425) (lf 792721505682587674) (lf 1597603)) (node (lf 3288670247) (lf 125353251962980) (lf 3288670247) (lf 3288670247)) (node (lf 127008023044291) (lf 963865983540690990) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 1022408384944848918) (lf 892971) (lf 892971))) (node (node (lf 81000833945388945089052676) (lf 3539313) (lf 990900780410830918) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 102258474123292) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 113256140750900) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974899) (lf 1022424879901212728) (lf 974899) (lf 974899))) (node (node (lf 83572884127876) (lf 86870479077406) (lf 1153029268558086192) (lf 83572884127876)) (node (lf 12819308695) (lf 1144052852273938460) (lf 12819308695) (lf 12819308695)) (node (lf 52232775721031) (lf 9150512914241415659596) (lf 52232775721031) (lf 52232775721031)) (node (lf 9445854497302812229816) (lf 7674584201973245181964) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 52231030431767) (lf 918836587491065914) (lf 52231030431767) (lf 52231030431767)) (node (lf 12685099180) (lf 1116979577060327454) (lf 12685099180) (lf 12685099180)) (node (lf 1585320401457348688) (lf 139646433362016) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260685) (lf 891790797853736974) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1237127) (lf 3342663) (lf 1153049058291286042) (lf 1237127)) (node (lf 12416589993) (lf 136347495825415) (lf 12416589993) (lf 12416589993)) (node (lf 7047094345) (lf 7896125293534955274286) (lf 7047094345) (lf 7047094345)) (node (lf 1941613) (lf 124806919094328) (lf 1941613) (lf 1941613))) (node (node (lf 81605370651179753903570950) (lf 3416479) (lf 140753058922600) (lf 81605370651179753903570950)) (node (lf 105015240155303) (lf 1035930175722176540) (lf 105015240155303) (lf 105015240155303)) (node (lf 100949364644899552838074382) (lf 139646433230900) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8389566517) (lf 1022424880303865918) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 963864887183458348) (lf 1153035866164822072) (lf 1677910037)) (node (lf 1107989974287171734) (lf 783713204097630238) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 135254427492502) (lf 1144026463994773580) (lf 135254427492502) (lf 135254427492502)) (node (lf 141304224653501) (lf 7674737324360576057356) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 855771900802187414) (lf 112159112298572) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12819325087) (lf 9372062969021915398174) (lf 12819325087) (lf 12819325087)) (node (lf 130307766132901) (lf 1135043453861691504) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227927) (lf 846764700808478740) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646727) (lf 3211609) (lf 828759099197292592) (lf 1646727)) (node (lf 12550758563) (lf 86867861291036) (lf 12550758563) (lf 12550758563)) (node (lf 13893214411) (lf 1135002771931267118) (lf 13893214411) (lf 13893214411)) (node (lf 15906480301) (lf 846766896543399972) (lf 15906480301) (lf 15906480301))) (node (node (lf 5435957263) (lf 95666571690012) (lf 6936768496512700645414) (lf 5435957263)) (node (lf 7583703085) (lf 1035941170838618140) (lf 7583703085) (lf 7583703085)) (node (lf 53331750412305) (lf 918836585008037946) (lf 53331750412305) (lf 53331750412305)) (node (lf 16712130791) (lf 972891876976427088) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 927837189810274350) (lf 140750105591868) (lf 1269787)) (node (lf 105016045559987) (lf 837756398552432670) (lf 105016045559987) (lf 105016045559987)) (node (lf 1117012018962432152) (lf 1035941171509903438) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 141304358887615) (lf 828750301896310798) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1351717) (lf 113257214492677) (lf 1351717) (lf 1351717)) (node (lf 175926021685296) (lf 837764095133827116) (lf 175926021685296) (lf 175926021685296)) (node (lf 131407277777063) (lf 1022425976460066828) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326245) (lf 7674737328758622568468) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 6936768487716607623190) (lf 1204357)) (node (lf 10847144907794660253702) (lf 126452763508832) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 47834058006599) (lf 1026915280557473836) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835916005) (lf 140752723230734) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10403045515) (lf 3309929) (lf 103364831199292) (lf 10403045515)) (node (lf 97318390243469) (lf 95661001654300) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 1116994970222805044) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577312605488510992464) (lf 855780692867924016) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 139646903238684) (lf 846773493277622320) (lf 12013707411)) (node (lf 33538930286629) (lf 1117018059967332380) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564237461) (lf 1026922977138868282) (lf 14564237461) (lf 14564237461)) (node (lf 141303956283625) (lf 1153002877862707212) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 51131384569869) (lf 117656670355508) (lf 972891875030270032) (lf 51131384569869)) (node (lf 68723570860061) (lf 9298086841542593069086) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332689936415) (lf 1144031961552912470) (lf 53332689936415) (lf 53332689936415)) (node (lf 3514795) (lf 7674674275065304383502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 3522881) (lf 891800697484918810) (lf 172037)) (node (lf 3825541157) (lf 1135032459349426276) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 1144009971319865390) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 1022425977131155478) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 95117487743115) (lf 3252619) (lf 990906277968969808) (lf 95117487743115)) (node (lf 34637904994343) (lf 6442876956) (lf 34637904994343) (lf 34637904994343)) (node (lf 44535523139655) (lf 1144027563506122804) (lf 44535523139655) (lf 44535523139655)) (node (lf 2023669) (lf 1022421581634715708) (lf 2023669) (lf 2023669))) (node (node (lf 10256524826167014998022) (lf 86870344990750) (lf 8560226095687728234544) (lf 10256524826167014998022)) (node (lf 16577405079) (lf 774706003769131038) (lf 16577405079) (lf 16577405079)) (node (lf 47834326425623) (lf 963882477960216652) (lf 47834326425623) (lf 47834326425623)) (node (lf 1024123) (lf 7231916387398939181068) (lf 1024123) (lf 1024123))) (node (node (lf 88521357615255) (lf 102263507648570) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564735) (lf 1026907583976079390) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 9298194966416557129828) (lf 843875) (lf 843875)) (node (lf 3244303) (lf 1153035863346249742) (lf 3244303) (lf 3244303)))) (node (node (node (lf 204807) (lf 3490125) (lf 846766900637040676) (lf 204807)) (node (lf 3154485291) (lf 139647037456496) (lf 3154485291) (lf 3154485291)) (node (lf 14564270279) (lf 7896134300734210031662) (lf 14564270279) (lf 14564270279)) (node (lf 7584194605) (lf 124807724400708) (lf 7584194605) (lf 7584194605))) (node (node (lf 96217938911371) (lf 3539325) (lf 7674638258362913259556) (lf 96217938911371)) (node (lf 105015105872015) (lf 1144016568389681180) (lf 105015105872015) (lf 105015105872015)) (node (lf 131405666967695) (lf 1144039658134208564) (lf 131405666967695) (lf 131405666967695)) (node (lf 2040053) (lf 1022425980218163268) (lf 2040053) (lf 2040053))) (node (node (lf 5972893717) (lf 1026915279751708679) (lf 855787289602146364) (lf 5972893717)) (node (lf 8120639541) (lf 837756396002246686) (lf 8120639541) (lf 8120639541)) (node (lf 53332287348809) (lf 8412679181188222074958) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153060609204256956) (lf 1153042460281896972) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 88521290481808) (lf 112159246647372) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551866527) (lf 7895990184446622285868) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074085041039229124) (lf 1022395190134030348) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162395) (lf 990879888884596756) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1646725) (lf 3318163) (lf 990888685782925360) (lf 1646725)) (node (lf 24741897609229) (lf 1116979577059786780) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 9150611976940543574062) (lf 13893198019) (lf 13893198019)) (node (lf 7584211023) (lf 936838889090973732) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 102263641554972) (lf 1153022670817132582) (lf 9731956877)) (node (lf 91882494582086001678942224) (lf 1144027563506122780) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192777) (lf 9371864826031473524794) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114783959) (lf 140751447810128) (lf 17114783959) (lf 17114783959))) (node (node (lf 10671579283) (lf 95666437881902) (lf 1153035866567475262) (lf 10671579283)) (node (lf 105015911211163) (lf 9150422816960100646942) (lf 105015911211163) (lf 105015911211163)) (node (lf 14765605018) (lf 1144027563506401358) (lf 14765605018) (lf 14765605018)) (node (lf 140754603065534) (lf 936836692953399310) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 88255274378863047984037892) (lf 1135020364721520718) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 7896125292435443646508) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 1044959917515800588) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309863) (lf 1153042460818767892) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204359) (lf 3309881) (lf 1153024868766679062) (lf 1204359)) (node (lf 15503532199) (lf 136348368306272) (lf 15503532199) (lf 15503532199)) (node (lf 98531217785703672605851654) (lf 1035922479812231212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425576) (lf 846758100450377748) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 13624369291) (lf 3457387) (lf 972881983854805054) (lf 13624369291)) (node (lf 103915460010125) (lf 963865983540641820) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 963882476215304244) (lf 114912724033677) (lf 114912724033677)) (node (lf 13577312605488242360368) (lf 1022431476434206768) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 801725406134829203) (lf 86870478716958) (lf 7305766433879904206896) (lf 801725406134829203)) (node (lf 64324987297813) (lf 1117019159478976540) (lf 64324987297813) (lf 64324987297813)) (node (lf 16443285653) (lf 9371981919621785370682) (lf 16443285653) (lf 16443285653)) (node (lf 136905641238713) (lf 828750301762093068) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 17044242358287) (lf 126452763508788) (lf 140751447769168) (lf 17044242358287)) (node (lf 4094009373) (lf 8486466131094915432478) (lf 4094009373) (lf 4094009373)) (node (lf 69825364418591) (lf 1117018059967332448) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211529) (lf 846754801579950094) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1220741) (lf 3260741) (lf 6936768489915630878746) (lf 1220741)) (node (lf 7046897705) (lf 126451354222599) (lf 7046897705) (lf 7046897705)) (node (lf 4899528773) (lf 837765194645454894) (lf 4899528773) (lf 4899528773)) (node (lf 1941675) (lf 1044959918186889238) (lf 1941675) (lf 1941675))) (node (node (lf 7527046280383705464964) (lf 3449251) (lf 990910676015480920) (lf 7527046280383705464964)) (node (lf 34637770743823) (lf 136347495333916) (lf 34637770743823) (lf 34637770743823)) (node (lf 52232238784527) (lf 1117010363385823284) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023603) (lf 936852083230507068) (lf 2023603) (lf 2023603))) (node (node (lf 10256777031044682629126) (lf 1134993976576671774) (lf 1153042462697816112) (lf 10256777031044682629126)) (node (lf 12819161239) (lf 783713200071098398) (lf 12819161239) (lf 12819161239)) (node (lf 103367511432038939215052822) (lf 112157703012428) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020088513050675347548) (lf 7674674273965792755724) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 105014166282391) (lf 102263507779642) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228243487) (lf 1035914783230836766) (lf 4228243487) (lf 4228243487)) (node (lf 1892579) (lf 9298276031209849946212) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 140747018584078) (lf 3178773) (lf 3178773)))) (node (node (node (lf 598033) (lf 3457359) (lf 1044925284241702948) (lf 598033)) (node (lf 3959775243) (lf 1144052852877934716) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 9371873826633658515502) (lf 15638012101) (lf 15638012101)) (node (lf 8389501005) (lf 124809066578008) (lf 8389501005) (lf 8389501005))) (node (node (lf 6420178585566483398790) (lf 3441023) (lf 1153024869706203172) (lf 6420178585566483398790)) (node (lf 8781505959783715651726) (lf 1035940071326973980) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1071971074416656526) (lf 136347495825460) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 2023543) (lf 1044959921273897028) (lf 2023543) (lf 2023543))) (node (node (lf 12416393367) (lf 1116987274514333740) (lf 1153030368875036732) (lf 12416393367)) (node (lf 16711622809) (lf 86867861471262) (lf 16711622809) (lf 16711622809)) (node (lf 12691900403601495359512) (lf 9298122896727891165262) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2089087) (lf 1153002877996924942) (lf 2089087) (lf 2089087))) (node (node (lf 88521290481808) (lf 1144026464598868044) (lf 88521290481808) (lf 88521290481808)) (node (lf 140200551768223) (lf 9297942734051098345516) (lf 140200551768223) (lf 140200551768223)) (node (lf 9003074083391570215076) (lf 124805308317708) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490077) (lf 6936768486617095995412) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1384601) (lf 3490145) (lf 855785095008075832) (lf 1384601)) (node (lf 33538393350157) (lf 94561490010140) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663115) (lf 9371981913024715604014) (lf 1663115) (lf 1663115)) (node (lf 7449927727) (lf 140752723410980) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715085) (lf 113258757996572) (lf 936839988267057190) (lf 10805715085)) (node (lf 97318457409704) (lf 117655261069340) (lf 97318457409704) (lf 97318457409704)) (node (lf 114912858316945) (lf 927843785336537146) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023639) (lf 1044959922616074328) (lf 2023639) (lf 2023639))) (node (node (lf 12550627475) (lf 1035923580733145134) (lf 891820484667686980) (lf 12550627475)) (node (lf 846779546229620890) (lf 7896125284738862252062) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 68725987057741) (lf 1035945568885276758) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304291885304) (lf 140748226936846) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 125905692598437) (lf 117656670437462) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953832472922519257092) (lf 8412643133699505373228) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 9076843046387410583718) (lf 1022401787338113038) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440941) (lf 738678309885607958) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 548871) (lf 3440943) (lf 891800697216483350) (lf 548871)) (node (lf 1026915284316102788) (lf 117656670568534) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 13758931139) (lf 9371909854331165917228) (lf 13758931139) (lf 13758931139)) (node (lf 66528037642343) (lf 1022424877082640398) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1006739467) (lf 3457381) (lf 1044936279357980728) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 94564442800156) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388872717) (lf 9372062977818008420398) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 936839988602601510) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 125353386082332) (lf 1153022671488221232) (lf 14027202705)) (node (lf 1466419) (lf 126450683084828) (lf 1466419) (lf 1466419)) (node (lf 114912791167120) (lf 9298122885732774887482) (lf 114912791167120) (lf 114912791167120)) (node (lf 13872496543863466033208) (lf 140753059471464) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 51129237069845) (lf 1144009971790233646) (lf 7969930297422576746566) (lf 51129237069845)) (node (lf 4094124061) (lf 9371864810638310735902) (lf 4094124061) (lf 4094124061)) (node (lf 2072797) (lf 8486529212276024311894) (lf 2072797) (lf 2072797)) (node (lf 3162371) (lf 7305658328797149446158) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597579) (lf 3506491) (lf 936831192174034966) (lf 1597579)) (node (lf 8486285992611741450374) (lf 139647037456480) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 118211393167559) (lf 9372080991117006307372) (lf 118211393167559) (lf 118211393167559)) (node (lf 909421) (lf 140752723279892) (lf 909421) (lf 909421))) (node (node (lf 24740957921293) (lf 3457393) (lf 990899680899203140) (lf 24740957921293)) (node (lf 8707709976289488486540) (lf 1116988373152940060) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 1135019264605519924) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958515) (lf 140752723509296) (lf 958515) (lf 958515))) (node (node (lf 10182836929063844724740) (lf 963857190602063902) (lf 7674728336952530599984) (lf 10182836929063844724740)) (node (lf 12416606375) (lf 139646433361948) (lf 12416606375) (lf 12416606375)) (node (lf 134155184144532) (lf 9372080998813587701818) (lf 134155184144532) (lf 134155184144532)) (node (lf 136904835801273) (lf 87970326233100) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 52231030431771) (lf 138547391594548) (lf 52231030431771) (lf 52231030431771)) (node (lf 68723570810909) (lf 1026907583170740254) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555800657) (lf 1144040757645852768) (lf 53332555800657) (lf 53332555800657)) (node (lf 3178765) (lf 7674728318260832927758) (lf 3178765) (lf 3178765)))) (node (node (node (lf 319495) (lf 3227975) (lf 8117504225823265783834) (lf 319495)) (node (lf 11879653541) (lf 1144040758250029158) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 9297996778346138517550) (lf 5973286981) (lf 5973286981)) (node (lf 1859755) (lf 124805576917028) (lf 1859755) (lf 1859755))) (node (node (lf 43433863553039) (lf 3219847) (lf 140752253616220) (lf 43433863553039)) (node (lf 91277957943850287122137102) (lf 963872580610506780) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364581849158054887438) (lf 7516979252) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8121131109) (lf 1044938474623098940) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429708439) (lf 918828890909671468) (lf 1153024871048380472) (lf 14429708439)) (node (lf 1107989974287270054) (lf 783713203023888414) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 135804116066455) (lf 1035940071998275660) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719069) (lf 855760901323079692) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105014031999119) (lf 927853682484691020) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216705567) (lf 1134993975838375966) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304280644) (lf 9298276032309361573990) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 738678309751390228) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1187975) (lf 3424599) (lf 91270203293734) (lf 1187975)) (node (lf 11745452195) (lf 918821190502694940) (lf 11745452195) (lf 11745452195)) (node (lf 5302231115) (lf 1035923578652721198) (lf 5302231115) (lf 5302231115)) (node (lf 15906676909) (lf 1022408385884373028) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 86870478536732) (lf 1153035864822644772) (lf 1187857)) (node (lf 62125695688749) (lf 963883575726948380) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434573) (lf 1144052852273938484) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523800663) (lf 1044959921408114758) (lf 8523800663) (lf 8523800663))) (node (node (lf 12416458905) (lf 927837185984806917) (lf 1153035866433257532) (lf 12416458905)) (node (lf 94905178124558541550600218) (lf 1144001175226843166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 136903762043033) (lf 1144027563506270286) (lf 136903762043033) (lf 136903762043033)) (node (lf 14093884496544365527102) (lf 738678309348737038) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12013838499) (lf 1026933973664432206) (lf 12013838499) (lf 12013838499)) (node (lf 4094107697) (lf 1116987273641361452) (lf 4094107697) (lf 4094107697)) (node (lf 108202919607636519910162470) (lf 846753702403866636) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3227941) (lf 1153024868632461332) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548899) (lf 3309873) (lf 1044923084547358742) (lf 548899)) (node (lf 10846892702916925472774) (lf 1144031962157006934) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 15369609413) (lf 1135001672419639340) (lf 15369609413) (lf 15369609413)) (node (lf 108807456308923179341512744) (lf 1022438071222370318) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403029131) (lf 3424615) (lf 936852087324147772) (lf 10403029131)) (node (lf 103915460059301) (lf 1116987273641295900) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344237589254090412032012) (lf 102261024309300) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040714415) (lf 1022418282294476848) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812127763) (lf 9060614172) (lf 7674692308155511570480) (lf 1812127763)) (node (lf 1466515) (lf 139646433230876) (lf 1466515) (lf 1466515)) (node (lf 16443482329) (lf 1116994970223116346) (lf 16443482329) (lf 16443482329)) (node (lf 141303956299961) (lf 6936642381429482881036) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 33537050976269) (lf 112155286732807) (lf 972886377472131142) (lf 33537050976269)) (node (lf 68723570860085) (lf 8486430102297896402974) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 9150621006130030886998) (lf 69825498701911) (lf 69825498701911)) (node (lf 3416479) (lf 7674638246268285353998) (lf 3416479) (lf 3416479)))) (node (node (node (lf 7158066364012550996100) (lf 3408193) (lf 828750302701617178) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 125351842578439) (lf 3825541159) (lf 3825541159)) (node (lf 127008023109831) (lf 95663954493486) (lf 127008023109831) (lf 127008023109831)) (node (lf 909355) (lf 1022413882503069718) (lf 909355) (lf 909355))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 108862389338182) (lf 81000834017446539126980612)) (node (lf 26941189349415) (lf 112155286732828) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854107422429315212) (lf 113257214492724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811091) (lf 936849884207251512) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 1026907585385365534) (lf 1153030368069730352) (lf 1237015)) (node (lf 16577454265) (lf 6420241643651337650206) (lf 16577454265) (lf 16577454265)) (node (lf 65427317923927) (lf 9371873843126332932172) (lf 65427317923927) (lf 65427317923927)) (node (lf 9187586568371679461560) (lf 1153011673955860492) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 52231030431759) (lf 918836587625283642) (lf 52231030431759) (lf 52231030431759)) (node (lf 16912982202) (lf 1134993975838244894) (lf 16912982202) (lf 16912982202)) (node (lf 1585320401457315920) (lf 1135043453861691488) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326221) (lf 1153030365788028942) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1368199) (lf 3375437) (lf 747687708834709540) (lf 1368199)) (node (lf 15637815465) (lf 136348502524016) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 918829987938271278) (lf 7047159881) (lf 7047159881)) (node (lf 7584194661) (lf 103364831240252) (lf 7584194661) (lf 7584194661))) (node (node (lf 81605370723237347941498886) (lf 3441021) (lf 6789194542823244169252) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 102262098051100) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912858300559) (lf 1035953265466703924) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852564533) (lf 936853182742134846) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410071) (lf 94566926254124) (lf 140749837156408) (lf 3825410071)) (node (lf 1107989973884518550) (lf 9150368773764572102686) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1108004270018969750) (lf 9372062994310682837068) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 141304224522429) (lf 8117504218126684389388) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 855771900802187406) (lf 1026932874152804428) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 17114325179) (lf 9372080983420424912926) (lf 17114325179) (lf 17114325179)) (node (lf 134705812644037) (lf 1144050653250650224) (lf 134705812644037) (lf 134705812644037)) (node (lf 3277079) (lf 855771900063236116) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187973) (lf 3227993) (lf 846773497706807344) (lf 1187973)) (node (lf 12550758539) (lf 1026907583170199580) (lf 12550758539) (lf 12550758539)) (node (lf 13758980291) (lf 1144009971320225838) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 1022420480512458788) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 8925904924) (lf 8560081975002093977638) (lf 3288473613)) (node (lf 62125695672337) (lf 113257214492700) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418185) (lf 8486421110491804434490) (lf 62127843418185) (lf 62127843418185)) (node (lf 16712130775) (lf 114355853836368) (lf 16712130775) (lf 16712130775))) (node (node (lf 32437673631771) (lf 963865986695086126) (lf 1153049060572987452) (lf 32437673631771)) (node (lf 105016045559963) (lf 8412553054010376405022) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832722075) (lf 9371981930616901648462) (lf 14832722075) (lf 14832722075)) (node (lf 140754603131118) (lf 846764700405825550) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 55528894308389) (lf 113258624057422) (lf 55528894308389) (lf 55528894308389)) (node (lf 175926021652528) (lf 8412553061706957799468) (lf 175926021652528) (lf 175926021652528)) (node (lf 135805324288199) (lf 1022431474018287628) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162407) (lf 8117504222524730900500) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1153018271696814102) (lf 1335429)) (node (lf 10847144907794593103878) (lf 126452897726560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 9150611975841031946284) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899593) (lf 124805308383252) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 3342697) (lf 1044938478381236284) (lf 11476787339)) (node (lf 103915728511117) (lf 837765192095219740) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 1135009369000722484) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577312605488510992432) (lf 1022424879364341808) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403111059) (lf 139647037456412) (lf 8560136023695180660784) (lf 10403111059)) (node (lf 33538930286613) (lf 1135032458745249820) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443449493) (lf 1035930176393625658) (lf 16443449493) (lf 16443449493)) (node (lf 141303956283609) (lf 720658413146783756) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10478164998020038606868) (lf 8926265396) (lf 1153040265822011472) (lf 10478164998020038606868)) (node (lf 4094074925) (lf 9371873817837565493278) (lf 4094074925) (lf 4094074925)) (node (lf 69825498701855) (lf 9372081014206750490710) (lf 69825498701855) (lf 69825498701855)) (node (lf 3547567) (lf 1153022669206519822) (lf 3547567) (lf 3547567)))) (node (node (node (lf 303109) (lf 3547567) (lf 936836693758705690) (lf 303109)) (node (lf 7046766629) (lf 1144039658604183652) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489772093574) (lf 7527109347266800336942) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1958125) (lf 1022431474689376278) (lf 1958125) (lf 1958125))) (node (node (lf 112711552868493) (lf 3375481) (lf 114359947477072) (lf 112711552868493)) (node (lf 26941189316623) (lf 125351036878876) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523139599) (lf 117654187327540) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007267) (lf 882808887701962812) (lf 2007267) (lf 2007267))) (node (node (lf 84023517438318590189256710) (lf 86870479208478) (lf 1153035865627951152) (lf 84023517438318590189256710)) (node (lf 12819259559) (lf 8412490003615593103390) (lf 12819259559) (lf 12819259559)) (node (lf 52232641372183) (lf 9150548943038434689100) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040507) (lf 7674638245168773726220) (lf 1040507) (lf 1040507))) (node (node (lf 88521357615247) (lf 102263641866298) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228341807) (lf 9150611968144450551838) (lf 4228341807) (lf 4228341807)) (node (lf 811075) (lf 9371981942711529554020) (lf 811075) (lf 811075)) (node (lf 3260687) (lf 972855591146553358) (lf 3260687) (lf 3260687)))) (node (node (node (lf 204805) (lf 3359055) (lf 855774099891798052) (lf 204805)) (node (lf 3020251171) (lf 1135043454465704056) (lf 3020251171) (lf 3020251171)) (node (lf 15638012103) (lf 927837187193028654) (lf 15638012103) (lf 15638012103)) (node (lf 8389501029) (lf 124807858618438) (lf 8389501029) (lf 8389501029))) (node (node (lf 113810124955787) (lf 3359103) (lf 8560081973902582349860) (lf 113810124955787)) (node (lf 7010555477762724118670) (lf 927853678659469340) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1071971074416656582) (lf 126451354222644) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16980549861) (lf 1022431477776384068) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155865) (lf 1026915282100977708) (lf 1153025970828460092) (lf 5973155865)) (node (lf 66524279119913) (lf 918821190502875166) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769431) (lf 8486466157483194499150) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609204125884) (lf 1153049057351761932) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 88521290481808) (lf 1117004866700378188) (lf 88521290481808) (lf 88521290481808)) (node (lf 12819226783) (lf 783720899605282860) (lf 12819226783) (lf 12819226783)) (node (lf 9003074085041039229092) (lf 1022398488668962828) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244315) (lf 87970863104020) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1253521) (lf 3375457) (lf 96767761432624) (lf 1253521)) (node (lf 33538124898317) (lf 1134993975837704220) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695947) (lf 9371972905825460846638) (lf 1695947) (lf 1695947)) (node (lf 7584210991) (lf 936838890701586468) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715087) (lf 112159246352412) (lf 7010609516003201613862) (lf 10805715087)) (node (lf 97318524526761) (lf 117654187327516) (lf 97318524526761) (lf 97318524526761)) (node (lf 62128917192721) (lf 7896134307331279798330) (lf 62128917192721) (lf 62128917192721)) (node (lf 2089207) (lf 140752723771472) (lf 2089207) (lf 2089207))) (node (node (lf 102815008776331) (lf 95663954444295) (lf 990896377935134782) (lf 102815008776331)) (node (lf 855787295844221098) (lf 9297996769550045495326) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14765605018) (lf 9372062995410194464846) (lf 14765605018) (lf 14765605018)) (node (lf 140204243271870) (lf 990879888481943566) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88255274414891845003001860) (lf 1135020364855738446) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 918828888426643500) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 140752723214348) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326247) (lf 140747421237268) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335431) (lf 3359035) (lf 7674737329858134196246) (lf 1335431)) (node (lf 11745419427) (lf 136348502524000) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821732469624815622) (lf 9371981911925203976236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 1022420479438716948) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7453250302387237781643) (lf 3285391) (lf 990896382364319806) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 95663954444316) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301325) (lf 112156629106740) (lf 121510062301325) (lf 121510062301325)) (node (lf 13577312604388730732592) (lf 936845487771353136) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220629) (lf 918821194328277022) (lf 7674701315354766327856) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 1135033558256893980) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134155184308420) (lf 1116994970223247418) (lf 134155184308420) (lf 134155184308420)) (node (lf 136905641107641) (lf 846764700271607820) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 34636696870935) (lf 8926396468) (lf 1153049061915164752) (lf 34636696870935)) (node (lf 8389107757) (lf 963857189192777758) (lf 8389107757) (lf 8389107757)) (node (lf 69825364353055) (lf 1144039658134208608) (lf 69825364353055) (lf 69825364353055)) (node (lf 3227913) (lf 1153024868229808142) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1351813) (lf 3293509) (lf 1153018271965249562) (lf 1351813)) (node (lf 11342766245) (lf 126452897808486) (lf 11342766245) (lf 11342766245)) (node (lf 5436416071) (lf 8412553062806469427246) (lf 5436416071) (lf 5436416071)) (node (lf 1958115) (lf 124805308432410) (lf 1958115) (lf 1958115))) (node (node (lf 918828891447050372) (lf 3473785) (lf 118757993988184) (lf 918828891447050372)) (node (lf 34637770711055) (lf 138546787024924) (lf 34637770711055) (lf 34637770711055)) (node (lf 52232104534087) (lf 1135024762163740724) (lf 52232104534087) (lf 52232104534087)) (node (lf 1859763) (lf 1022431477239513148) (lf 1859763) (lf 1859763))) (node (node (lf 118207768879251) (lf 1144001175697211422) (lf 1044931877553291312) (lf 118207768879251)) (node (lf 16577454247) (lf 6862972508620426952734) (lf 16577454247) (lf 16577454247)) (node (lf 103367511432038389123694614) (lf 1117004865827766348) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 14020088513050675347516) (lf 7010609501709550452748) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014166282383) (lf 102263641997370) (lf 105014166282383) (lf 105014166282383)) (node (lf 8523341871) (lf 9150620975343705309214) (lf 8523341871) (lf 8523341871)) (node (lf 1859779) (lf 9372063007504822370404) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 1153049057485979662) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335897) (lf 3490127) (lf 140748495519780) (lf 335897)) (node (lf 11745468587) (lf 774706000279355420) (lf 11745468587) (lf 11745468587)) (node (lf 14564335817) (lf 963865984212058158) (lf 14564335817) (lf 14564335817)) (node (lf 8389500973) (lf 124809335013468) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600770206283894702214) (lf 3473791) (lf 7674701308757696561188) (lf 7600770206283894702214)) (node (lf 8781505959783715618958) (lf 112157702848540) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1071971074416623758) (lf 138546787516468) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523817079) (lf 140752723673156) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877015) (lf 1135001673023848492) (lf 7969930291925018607676) (lf 14563877015)) (node (lf 136351858360472) (lf 1026907583170379806) (lf 136351858360472) (lf 136351858360472)) (node (lf 12691900407449987383320) (lf 9371909873022863589454) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 69826975096895) (lf 720658413281001486) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10805772432) (lf 963883578881130574) (lf 10805772432) (lf 10805772432)) (node (lf 1144019321196232862) (lf 9371729710346070769708) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1892455) (lf 1022407284762116108) (lf 1892455) (lf 1892455)) (node (lf 3408159) (lf 7674638249566820237332) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1646745) (lf 3514795) (lf 882806692772347960) (lf 1646745)) (node (lf 33538124849165) (lf 837764092583575580) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 1116988373153480750) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 1022413883576811558) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456909) (lf 117656804573212) (lf 1153035864956862502) (lf 11879456909)) (node (lf 797232803100295312) (lf 1117010363385823260) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 114912791199944) (lf 9298086856935755857978) (lf 114912791199944) (lf 114912791199944)) (node (lf 2039929) (lf 140752723837016) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 95666438012974) (lf 936856480941473860) (lf 12550627467)) (node (lf 855786745484361882) (lf 918821191845249054) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332555702301) (lf 117655261151318) (lf 53332555702301) (lf 53332555702301)) (node (lf 141304291885304) (lf 6493992582353198022670) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 774711505958748292) (lf 117656804655190) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 97926681079912863791333380) (lf 9371873825534146887724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 124805308334094) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457325) (lf 792721505414152214) (lf 3457325) (lf 3457325)))))))
set_option maxRecDepth 524288 in
private def p39184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x190c4d2814716c603241e4859f1f46039404a837f192a096c16488090f26237c3b352358c020fec2e285d919a51e8644f87a0a4670c3c360523187ea10ca917c03f047e078c101522d8206077a05cc03b052e02e2915c1150d8148a637e8148a44f00f4187812c83b71bec0ed5225889e112c85c5223807a058c041522180a20fdc2368430a43f013c12f8261044d4876120823f054542a690e90a9088a42e290ec44d0892429290dc2630c954176343846d0c95413e827906904564172827c231046e413a90cc23b046e414290bc04f0486020a90ac11302c604b2909c25f0cda11c4325521180a2115c041520fa19a1a4c85d520d852e0c12905c5bd0de61b02904c29d23b9481e089812ca40b477405d866d0545480e1b78180a40303f40ea51f788c21c8c31151dd807602e23f2c8c70fc9476e0b381dc8003002c001800100ca106c3cd8843918a210a3efc821119a1f7a8dcc3c3019206ca6c6c6630dae1d526a3c461010518a6314874511921e6440f88af06c618c435946298c5218b43598363116222f44114c1d963646e45de8dc51a8e30726b6c68f09c1351e1da83cd07ae345c63c838723b6363437e81470aa2153422a86fd028e154412d8a3f147647740b691ff0b2635b42148d4723e705d40bc802e9a8f17041868d46a3bb47242bc847b0865476e12d8681070e1cdc373876311b61e3c41091dd06c5351e39b8a3f0dfa051c3608551086647240b683671a8e476646c881ea3af087c17051b5a3ca16a2282c8d910ed13fe27f807b0a0946ce27284670925351e39b88c91a8e1b646e14d478b020e548f94c1d963646e45de8dc5183a20b43cc881f11ae46d46a391d72366345a8dac73702da05ec68b8387077647641b2862f0d5a1d8a60ecb1b23722ef46e291b51a2e0e1c1dd8c1d0f020ebc8ab5155885200ba60ecc1d1b8a164c6b68f3f88ee469a60ecdc523722ef458d91b51a2e351c0b6838707760fb4171873723fe31e460e915523b620843c788db0ece428433781b705b9351e6e283bb16360e1c6a38f3ea2f315fc8bbc4e50b59351e8fb8d4723ae45543a791769e7f37143c08d47a3ae45e260ecb1b1b8a46e45de91b51a2e0e1c1dd83eb04be30743c083b122ad307660e86d11b820d5466b4c1d84be307413586490c8e190c31e8b1b14763cfc3a985891a8e02fc0548f48a36b05ec185837f04d231e41df91b506163074131837ea36b0b948da51b3879a1cdc185837f04d246cc63c51ff8e6e0f14340825b0ece47a41b351fd828e15322eac5bb0ba947ee3e688b50f6947e637e86c0a3ef15ec2b951d98e6e0d8c1b386ad02da1d948ebc593239235b28e7c4710aed471647183ed106b1e5c41a51b9a38a37046e291d72372370c368819b163647dc3ad91cf23b147de6e291d72372161c6e151e5a37621da8efc30b0d81476658d86d10eb619a46a381d90afe424a8e7c66b073a30728dcd1b91a2e0f1c8e791d8a3ab1d0c3168362a39711dc2b851b98b2e1cdc8f291b9239623243cc88d70ece1a048ef51cb8e6e47548e591f2a3eb16ec20785dca3e31b3432f91f0a3731cdc8f7826904c631e460e86810ece235c3cc88c9237147c61d2873ea37347548dc51ef86160dda8ebcdc5078247146e08dc50e6e475c68b91ef0f3220b446491f11b8647541c091f38e821b3466b51f183361b441d58b1b03b230748da82e518f20f2c18586f11ca61b028f7c8d71b8a475c68b85970e6e1d9c33f86811ada31e41e584770ae245e48f6c74f0f0147668f58b1aa3a71cdc8ec87991192474c410878f11b61d943b386a10c4e1cfa8e9c3650d4e474a8f5c5970e6e05bc2c091d90f3223243a086a10d4e1d941b291e991b6479e4668820a3b31cdc40f88d706ca1ab43b251d78e6e476440f88210f321e3c43b87df11b6165c39b87650ece1b74373867f1b1a35b458d816f036204bc23b854d0ae2154c2bd85aaa3a30c241b151c59b8a475c68b91c523a247961da83c918f2478e185826906ed474666b8dc50b2e1b7c39b876511ae1e6441691d71a2e47148e88dc30dfe1e0c1aa83eb072e307433591e18db21d528e2d1d11b86371436f86ff03361e0c0ec83c1238a428c8efc3cb18f1475e6e286df0b2e1cdc1e3876511b61e3c41091d723b347648edc38123bd475e6e285970dbe1cdc1e3876511b61e3c41091d723b605b48efc36523bb0c2466b51db8dfe47643c19042a3b305bc58d51d799ae0e3458d51d1a3a247562c08b1aa3a70d9c316873ea3a3371436f85970e6e4744464879911ae0f043b251d18d8a371439b91cb0e81473e1ca8b1aa39b117431151cb87422c6a430c7b1118a21828e4c4770af1471e466889aa38b1cdc1c083ab183a335c1aa91bea3871b1432e873ea383155c37187078d920d5438351bf85ca1a041df83e90ec646f641691bb91b2235a8dcc65f0e860ea458d51b78db21d6a8dac39d07d946ce34083bf0ecd46c63ca88e09e7f28ec79f8d1704d2192c334866b0e961d346a38c1d0aee05fc0bd81d9163602fc1ce91af81523c7a8d6c39d0152066279fc3bb0ae228ec3a7874b0b12192c58d8d4704be09ac1c38c1d017e02a478f8f3f07ae07620edc5bd0d1208942ff41d983b201dc0ed51ab87ee10e28d4c6f70eed469e2c38570a34b163423384190989187603b807d0609186e30d80810c39) (ReplayFast.packedGroup 6 0x49dc0f4926ca4f710bc0ed52798cfe1d9a93bd27319922af42bf8ca524eb11c48d352738f0a49ac0f4927183b2432a937c3ed10fb232c466882e8a0b141442b47958f2a21f2936c1d9218549ae93183cd0c920b0a44dc3cd113549a636c85228beb0c2c2fa526786160f341bc525f87aa1dda92ac6fd0aa107a692a8ce503d219242bc817b24b149560f483018c8632f217ec30100f20bf20f4c1e924be339465ec3cf235107a60f48cbd24be3394320868b1962166c9318b6283d3497c67281e916c6499c34592551961499e92f8ce50dea49961e7877683d30c2c0f4526382f615e20f4d25f19ca1bd41ea877703d2498637e8147069d497e92c925f058511e623c8475005d497e1e6925996c6165c6645251896a4912925c42f0df217fc27084d705aa03ec06e52458e6e1b9433c87628bd316d42f452418b7a1a1c21786f90bfd48e623686a8a46b0f4c3b8521d87b21dc289fc5bd0b82089a44cc799113218d2891c7450c6a232446c8898a23711f488d511d813a05f488dc47b005d11be239846f005d434e1d5866b05453e8e30185e49f23497446e4ea38b7e1704017489b86160dfa429c6e70b321d82410c8a910a5203632a84e708ce02a4249480989c61372403c6970f2f232c46688a28f2746ec45047918caa496c34b880311b22282354c66d24351a6633985e78e6e1d8a25bc2ed0d350b1e2dd86d70cc6175a10ec5bb0cce486a10dc6fd028e0d220f4c1e9043a339492f86370c7e07a4122823f0436338c163865724a2334a25ad23d11ad0b1e31b863f03d2091411f821b19c60b1c10e8ce5096a1cd4120866f0c861d8c46b879911921cfc1c082a317ce0ea455e42c78d861b2c2eb8cd2843b086c67181e9047e0914120808104121a346198643043a0ed41db83bd192a2d8c161c30b247d087666e86510d0a33643468c330d1632c439a866f0c8618fc31b89a505d2087464a83cf06160ddc89190d30702180c91a8cd3223644842eb92310d86447439f84c311aa49043cb880c843b1cd41c4825b0582200c40287990f1e2324410873f0d4e0d8a10dc1e9047e091412080790c8618dc4d2821b17ce487464a821d19ca1a2c3468685196233746198cd905d249641db912307b62d8c07180c91f21087631b864303d2086c5f3921d192a1ce411f82452496334c2d9820924be12d410e8cd9043230cc1618cb119ba0ba416342c38e7219bc7d192390ed2032446e8b630f22223c2f484130832491c65e421d843a07a210dc1e904360b0c67284b58dca087466c42c384361aa40f4823f048a492c669865b0b6619bc104868b0d1a1a146588cdd1866336412a82e724b20b0c4018805100e1e643c787911142226c44786990c6a12d42f342c383d208fc66e868519b249643468c330d1632c41228241010201e43378209058644fc25e85072269086e0f4823f048a492c669865b0b660904337820904363394345868d0d0a32c466e8c3319b2095417392591d461794445888d111e1e643c787911142226c40386990c6a12dc161421b99ba1cdc0f4823f048a492c669865b0cde0bb492f876311ae237c3cc87931142202434b92450c0630cc10d8cd8a4bf0efc10c8c32a43b0eac90e525d917a223a922c1e90cde190c31b820924b62f9c90e83ab2489496e12a82e70581496630086032496334a8e3d1c70c69495e20c85e8858f16d433786410ec6235c46e88df0f321e443c988a1111e20242f482c1058e104c31680c309b2494e271869a8beb0f341bb41e98bea07a41118cd89f7718b4319869b056613220f4c5f503d2078c01680250c8218fc31b89a50bbe494c36e86e50dd2339465e821f0d1630cc6588cdd0d8215c492b9259086601ec228845708aa03842ec854d19a6051c3018b6301923eea92cc6e9197a1b742878548a4af1a2c6589259248e495a92cc68b196200b44d2843308aa15340a3925796c649562ca8cc8a4a7177c2fa81e30c7e18dc92a8cd324a6188c22e86db0bb9495691b8ce319ba19442da85f503c619bc10486030d96179444587991102228446485c90ca21cd433786430c6e1cfc34b838104f20b8c1518be6a4a717d40f1863f0c6e494636d85d6a49718fc31b924aa48f1bf40a38550a46f19048d347618e6e1d822fad247197a1bf4928833b246e17d43448cd90d1a339437287370b6a3374337863f04121b043b088dd0f22223c2f286030db6334a923d2370bea1a2466c868d19ca1b9439b85b50d1e32c433782090832491a928d2370bea1a2466c868d19ca1b9439b85b519ba1a3c658866f04123324275876111ae23743cc879110ee223c2f484130a9e493e2a985aea49b1b643a9524b8dae175a924c16b06bd491e2f4888f0f2223743b052378bea1a34672868f19623e8e2c98cc88beb269411385f50df61a1c3428cb119ca3e8c91b85990aa232f291bc68519ca1a1c6588cdd1866082491b52418cde0ba41635237877e19bc39b82e90ece235c46f87990f26228440482c10c5a1a6c2758cc89f471a1467287370d0e32c466e8c330cde082419e833b1f4632f43738599246e03245b183bf0ed2237c3c988092482491664a924384b60ba416052418c8648fe0bd837ea47b236446452378cde0ba41df87370ed248dc163523b9152202291cc73704b60f141648769246f202445488de9f471cdc6588c330cde)) (q (ReplayFast.packedGroup 6 0x463c680108f171e2c00847898f120042414c829106e238c3b44fa38ce216d47d152798e6e49e21b1c73906c50dae39c836a86cb1ce41b243698e720da239ec7350e791d1639a87448e871cd43a151c38e6a470a3b4c7370ed117262d985c88b9716cc2e5537580964dd2960c04b25814a8e34692a2a453013491440b981fe02e2918c0512461434e13190d290a719fc4295215807a4852903c03d240d47de12891f6a413023c9044227809e089a21ac051086910e6028843888670144219443180a210c221bc051086d46ae02891aa840300fc10051cf8b12473a05fc03b017d02ee01d80ba83d717040f543f98b7e0fe2096c03d0259038602580e081cb012c07245ff8b7a17fa0a4c04d0291038e02580e281bb012c06e40df8096037a05ec03b0179030601d80c08baf16ec2eb45db8b76176a2fec5bd0bf917ee2de85fa8bf316f42fc41ff807e07fa103c03f040d080e01f8202840b00fc1024411808210428f8c73523e117662dd85d88bbb16ec2ee44cf8096133a89fc04f227d3cbe13e82791e5d1e1e3c38010984702643254bdd98460ba41768bdc984732041728c22a6f710d42df86c0a6f31b0408e91b18c8e191404f8ea290bf1cdc33f84c90ed246c442f44cf81f6133c9ba53778d6e1aec39453758132037a9b9c26907960b729b8c65b03e20a0a9b7c0510a954db62e0864704060a929b5c46709ca13229afc35d26bd4da69b485930b1e35729b4cd650b32360a9b3c6ef0daa4d962b1872c8e671bbc2a647318e621ad4399536382d2077a9b0c46d09b94d7e1ad8082a0b7416c7eb831921094d767908fcf0322427a947c735251d48f612d83c524794b1e2d888cba58e232a91ec681103f1cd491e47998f32207a408c5b3110220442e4831f0c020d44395535b8d96195c39fc7350e7d4d6613182a4a6af0f049284815902a1ffe45487fea6ab43747f38319228d4d4e2bd8526a6a30774732534f9c2e37749a6c1831c7d4d2e20c8ee4a69346f41f547418e6a1d028e8c25b23a14d1e7ed81831e554b967ed8f2b030640ea91ec73f247a4b9242ec8a910b94d1638e86c0a68720bc1f653419e3e060c818533f8daa1caa947d28f103d4cf646a883507d1494639a92510e7d4cee378830b26731b54360533583e24cd299bc31f110f221c4548814a66b1b3c2d9865b05ca09541cb85c905061ff644288bd0ff94cce999830b075d4cce37886c0a66348ec412532f9eda0c647ac532d864a1b02401c8d910054cae0f88e6ea6531714783532784563a2a988d31100c94c960329311016541fe01f804120a6421c2e2907ea6474764416488f807a010429285270aa615ec2d4485b911e22f442d48d791ae236496253218ac6152298fc8a9110d1ec602188c50f62033298ec6790bc51e7e45a879f00c94c06032930103e54c6e44288bd119d4c660ae8082a62f0b34113531590d61f2646287c8a60f059c98353138a662782436c86d0f7f231c3df53118f521e72987c10b026d4c36026804f069d2fa61cc839d17d122c645e88b10d6521be45a886ea61723143d847a9918e1ea2984c169260f040c0415305809a013c1a55303820a020a509ca111426020a980c7e50f394bfe2af87a180ca1e8443852fd82ce077a3f3c8b50fcd4bee51b8a3901054be607d8082a5ef46f41f452f582d6020a979c5630a994bc612c839306cd14ee0a781570a754bbe1a78347022e05740a452ed8b0216b2975c10503ba01fc28352e98742424a971c65f073e1d0a970c313062211ba91ac68d24694b7e37986850ee149362c3924ca54b040c0ee4867917a219a0f4d2a503d23252952d2a519c618ec8d352dda302171487352d790fe217a968c83710514a969528ce525c24b4446488d911ae4b7c35692d707764b7296fccdd0ce64b8a952d2df0c6e4a92448c8a911214b8631d92e0a5cf0b9416252df8c76469c96f877aa5cb235c40f87638e6e1d8c3568362a5c71cdc1dd8762a5bf18ec96f8ce30e9615c296fc1e9192a4b5c96a8b630e72193431d863723520ed41ec8c3304b64b7c40f88d911921d0c970c57b0ae14b7e39c836702de2af296ec7390c7615c42bc857b02da4b441b292dba3b2232296cc69705c60b6296bc39515794b5631b92d387b646a2968c7390c9a1cf43a186cb0726334c3338be6a59f041c28492cd81020c12965c7550d720dda964cea30c954b1e4668878a4fb49f446552c590ee16b242bc8d910ad495e2da9256a5871b9433c8760a58303e406f52bf8c8a15da95ec4190bc54aee35c83110a3e101c01752b98c061a5a95bc57f0cc202a48d942c387a209a416152b5849a0d7a959c39f25630b941f652af88ba020a956c4710b0a15da88dd2a906fa15dc188831322351f5646287d4a5571e8403252a98c9215da953c17b24cd207643a881ca54b1bdc3b752a387a61dd2950c5f30c411e663cc87f8913b19cc3b04635913a18d294fc6f50edd4a7639a86e70ec94a6e3248578a5330dfc94bc3110626446c2bc529588e215c23c7c78f11954a4e273869aa5230c2c10d528f8f32232439f528d84d2192a945c0db09b94a2620784a68beb098c2fa528784d20f4c34683770d7a1dda942c66b236d4a0e41683eca4e7076479341e9a4e6161c0f447678e6e1d9a940c26f02fe0df293fc07b00fe075a93ec78f24ef21e42d641e9a4d6) (q (ReplayFast.packedGroup 6 0x21c067548fa91e1ed23ebc10f02e204dc3e687d6a95b023407a80de8ec746ec8ec8762a95720bc41691e723761d8aa54c6bf0d760d2aa53c739294e18d441288df0ec5529e35586b1294b179ca51d1e906c545562a6854902864552a50c2470405527e403873ca93b0924100549b8206476a957c041255d52664428704a92f1ab41b1549581d641caa49c08b019952460768f6aa253112c2229128a91f1f3409a548d845a0852a45c6fb0bfd52260f08212a90f162c25654859cc639242f08e56a9071b949228f91115d520612d82c482671144099547f83c207caa3ec295040151ee1c18397073229fa3efc3c304b646e43ef8366a8f3235c3b3547787320faaa3ac30b23f151ce25a8742a8a30c2ca2854718de24ce2a37c4b50e814ba697482dca8db03f4060546b8d0e088c2ff54698f7e1f2aa33c6870c95519607a80c0a8c706747b85461877a03247b8545f84c60ecaa2ec4e51a69516e11b92aaa8b31b143a054578f5a1f0aa2ac30907060d92a29c077060551461e5826906fd513e36f8764a89b19ac1d58754a89708941a754498cba1d0aa23c1170291511636a8784a88733f42728cf0a8831a2ca1fc6f7079e1dc2a1ec6870df210bc2fc543b88c61892a1cc1f10d9e17221b5c3c70ece1d9431786ad06d550de1e49432a86b0e3c45a54338d021d9aa18c3510691487637b868d243950be368872ca85b0c34113542b84be0a9aa14c25f05b9509e12f864aa84b1a341e98776a847328c2728caea8430dc4360541f87424262a0ec36f21314f6e34393daa837197469e54198dd61dcaa0bc08d005d505632f873ca8271bb42ff53b78d9a4edaa08c26f06f5503e30085faa81b0e9c3668740a817032434182c48f471e8c46454098f3e1ed2a03c0c90d064daaa02c6c526fd500e32482a6a80303f425552c980f201f40eb437582fe05f41ba92c8a7ff01ec20853fd8ed61b029fdc5230a421b6c20853f9880e147a9fbc42b005d4fd603b8508a7e705bc1b253f189c616b214fc29f0c954fbe2cb9176a7db1efc3cd53eb8cce17729f4c25906cd4f9e347864a917b0f1c45e5205a55a16140bf9204a7cb098c1bb53e387821d929f0c6570d961cf29efc09701c94f763ee8198a7b710bc26b53d9a34e18ec92653d78de61a143b753d58cbe0e7c39f53d3896a1d829e8c5570b554f3e0ec90a2a79b180420985f8a797154c38153c9896a1cfa9e3c30726714f1634485f8a787079c0ff53c181f60b729dfc3f508614c962c29395264a103c231856d02ca149a983c57d26fe139498388d2a77b1cfc9ddd2db06c94ee608b9228a76f0e9c3a253b587fa20ac03253b38cc61b5c3a953b1918e1c0c9d7c849116d1cc63318730a75b025406e53ab8daa15a439653a98f1e22e2891c46722454e9e272919ca74b094430f53a38d8e181438253a184a2188a9cfc79d0fea083a9cec16302594e6e1848364902307c44085399812a0392992c66526494e5e915812ca72b1614207851ea7271e243d9539182721f243c652e38db61752398c6d70ba9159e377807d0ace1cc4971872ca5131994944538f812a4b029c6c09501bd4e2e08b8180a7131a349c3c6eb0edd4e1623885850ae14e0e346929ea7030c241b5537f8afa4df632e873ca6db199436d9325881e175245dc4e511754c76345929ea62f19a42c58752a61f04140eb53078f2a16a2891c73504b60e5489152f1848e081a977c24f0c3d4ba607b8082a5c71b4c30f52bd84b60daa95dc24f0c45496e375924b8d161dba906c0f901c5136632084d882670fd421a4131826204cc3c3878c90231b3c408520586264aea8f5c6872495475601993249f771a0c7dd46298e6a18a28e8c73523a946fe2dd936ca34b4c34977479185ce1e4246cc03b2409233639b91be918f1ba495e48c58b024ba245ec39523d522ee33d91a4916b1ce48e848b3808a4c3a457c5b5263922a60279316914f0934983489f8e724bc244bc73525c5222e33b925a910703fc90643678e720d9a2e3c5b30b8d048e01a81228bc716d42f141f5806e07d20fbc03703ed07ce01b81f2880700e420143ff80720ffa1fec03907f9100601c8400815f00cc05740b1806602c2055c033015502b601980ac816700cc0594139808a04e209bc045026d04f6022813c8277011409d4135808a04d2093c035024d032e02180ca819f010c06740cd80860332069c04301a5034602180d08423011c1084213808e084a107c047041d085e0238216825300d40944405807210120fcc03703f108560238214824b00d4092441d8092107220fc049083d106e024841a884701242114421809210823b2c7370ec917962da85e48ff723343fd47db919a1f6a428c8cd10a121fe46688828f4723643d1484991b2222a41ec89f10791fa644f87e88f5b227c3d647b7913e1eda423c89f10911fce45a87f28f9b22d43e647c1916a1f0241bc8b5108d205e41b8816900320dc400485590fe21523f0c87f0fc11f7643f87dc8c6b22a431a48959152229a442c8bd1175204e45e8812908322f4442482b9056210243ac82b112d21ce4158872909b20ac426483b90ea2252407c875101d1fd643a87f48fd721d43f54789918e1e223f7c8c710751e1e46287868f4b23143f746b391661aca3d1c8af0d6501963d280648f3b1e8c032479b8f3a01923c6c79b00c9) (ReplayFast.packedGroup 6 0x1de43b75565aa922aacab28aa70ef24932ab8d32307d1215642a88aaaadf0bb41f455658d922a52aa4d54915421b3c54a5549952a559c55486632a921a84361956511be236c552889523ce19cc32984f10d360bb453d85870eb60eac54b83bb28aa55b60b68572aad719cc32984f10d2955a612c8362aacf1b3454a5549aa92236c3509565954a19cc3b085e70b2e164c1dd8a6115362a5cab0c17b2391552654c86c30f1e55845549317152a1b243678aa715425524390936caac718041718696aac35504552555f8c024db2aaec6fb0d81556e23d8410aab3550432895590e7e1b346175559874e30baaa0c6512a82555e2c083a10e8521fe43f88a2aaab526446e55538c1a171aaa8c169261d553e8dd85e68c33200445646178cca129c25785d50202186430b8082aa9b16041ca8742aa97225434b5549a72a2a82aa3c5bb26715516366838f0e7d550e0bd92acaa8353ac54a553f8f261d82a9ec5bb28e154ee2078526aa731e4c34a4c1d983a3682a9bc3db029154d627f850901f61382a99c1192a631c6c38886c0aa5f062c0ce94b6827f04fc2a6552d863207caa33c43508624884a33552b82321b02a94c08d01ea477405d94ad01ba549e236868f273d1eee42687ba906f03b405687ab106e12ec20d55258d120b62a8bd5170f19548e0af8543029154860858126a82718dc32084aa8963187ca098624895312c431d84a8aa3f129424c864aa1ff10f41f9812521fe0ff2a8ec7eb107d546e2f08210aa33199c2eb55178f921e9409a820f03360ab406e5515806603c43c655138bde150421a5511805200940da8180aa1f1184284550d8e460d7aa85c7a90fde02bc20282710b86081aa80c84d0fa5137e1f983fc89b3136426f480f8d0a1dda17ac79d101e0bd2146d50b051a432aa29d21d06051ebe1fe882b0f5d42c6311856780fa15b2146c567051a0ba490e86f724961dcc1ed950d0b2a54342c68b44a0d71bdc1ed8772851b542c146921d20d50a3614684b30ace4f5c21b90b10a0e041c07d912f09863e4a858c28d09d6542c85d428daa160a3423f84f1243a41ac85d8d8f20f141ae03d8081060641e26c7c1070a1113de03b856c851b542c2b3828d09ed1f9e24f85088eeb0404283428da0f203fc14690bb0b4a430490e8303010201f4127824d2a2615b2146ce65243a03fc17e830329de0a34040868b069a142227bd50b0ace4f5c3ba80e709ee41e479590bb01d23df4a88830329de020403e824f0482093492d84d30ada433483590892162363c8604775aa16159ca8787751e563df43f3819b034a06ac81d9011022e48740a4905f80fa514a3f3c087019a1ecc3d480af04e2487417e4775aa163cac07c951106060904123824f04520bf4138950b219a417c83587e70f5602bc042808901c2037481d868b038a1dd23f3c7e70fe60784a8055138daa1bac39555118d1a0b443ba550faa1641e2a86cc550b222d0aa85c6f712cd363e29687010bc2363aa84c6f70ee5541e0b48bd32a0701ec0ef54ff8d1a0f743ba54fb8c6e190425654f18b4a44daa65c6f724954e7e3369426a1ff20ac3e34bd382d215b24b5c07f03bd159e2b386f512cf53dc3b947b1a3b220b41f545678f624e0c98e90ff0ace0bcc17882e92176432ca82920f09d613d42d28251048a092c4b3896b21824224835905f03c253fc9cf4567a1fe1ec41749383263a4f5c5e990bb2196483c27585a512d225b486084632996020c2b3862297a743fc3d882ed05d24a7c32086430c6e4e0c98e93d700f60b8c85d920f09d613c430f8bd3189602dc25585d3054943fe3d882ed05e60ba437a931d09fe11fc86590ff0a0e03ec0808f7d1e56021c05787a72616032c2ca94aea1ff114c22f85488fc7020403c85068f631bd43b99383263a1ec4a7794f12276117c283810520f11ec69c194fb0f6213dca8347b1a7061bd43b994fb2a120bf413883b5253e19bca8184f10ca642ec34d8103115a0c0c41a807d0452091c12083ef07da077487390ff062a066c0dc81bf03c207cc8248fb50fc6022c3d8550989d6541ea7e90baaa074e0ca7d86f50ee6540ca7e9505a19642ec2d190c6aa0753f486590bb29fa0bf4138852909ea16948609503060603fc07c8f2b1efa00cc0218087015e1eac3d3883726160334a5781ab2022150c858832d067a1084844906b041653fc3cf550384520934127824704824224866905f20d600dc0f0804729fe1e6c3c687e50f4a54060fa8603042553fe0a985111fb553f6081830300fa077aa7dc6f50ee653dc83c54f981fa4d8aa7bc3db03b153d6328949ea9e7110c3cf54f18aa641e49758105037a141c229854aa9df041c28394ed81020c0aa75c6510d9a0e6c39f54e98df61a2411285fa892f2254419434d892e12843254345869a1af41a254e782aa042c2998138a9cb15b436a86ed0d81538e28986c0a9bf053408581ab024a537c06654e189a60382a6fc7c10f69537608d86c0a9b71a1c37d85faa9b3042c09254d7824a51a445954d583ce080aa69c1e70d81534612580292456533e2e88202a99b174c31254cb8e4e188aa64c0790c3d531e19a83290d81531619d86c0a987515c09254c18ba6080aa5fc0fb0a0552f60868183024952ee04780baa9731f2409c54b7810e033405694b58f521ecaa59c0770a0152c6187802ea95f)))) (q (q (ReplayFast.packedGroup 6 0x18346d0560d8c0a181c6cd560b8d6e147ab04c0230175581e2e28e54ac0b48bca545603907a1f3ab00c5bb0b7a186aaffc023025957f635d854cabf716ec2de8b1b0c0a2c4aafcc5872ba957de2dd85c10496080aafac06f00f2040408391beabe717843498b1a907720ec3ce55f1856e0bd2477c8ef11e6020aaf7c49b2bdb116420855eb8c8a15e2af4c245068d579e0898526a60b1aec35f9304abcb15dc7dfc03d1f7d578e35d86bf0b7a17041a4834b07ae089aaf0c5bb0b7a577e58a8b230c062c72aeec041007a149aaedc5a31cc1576677d85bb0b7a2aec55c8603156d575e22c8101093a1422aeac6450ae1574e46d95d1a3ce0d92ae7c1bb0691573672f8ddd0316064471f95ab1c2d572e583860316111f9e08087e6ab8705ac041824d2b85572691782d8ab87092415255c182021402adec227069553162cc8b8aa6cf05e49b34f838b3e354a50bc6bb0c7e19142de804d0096014450b855109c227fc7c189e4a7570924101536782ea3a8a9a5c16d0af13bee7268e470632385a71dcee51df614cc71d52a18d6e148a7dfc113011e3a8a7dcc5bb0b7a01fc03e861e9f5701e408180fd237d3e5e03c81de9f1719ac9264f838b324d2a7b1c74f0ae13d7636b875a94674c8c1f649a38ce61b7c2f3499b88ae4a822fbc0450bee3d8a3d0c7a10ab517de0238f8b1c2a01247d7899b0bee53140248faf008e3e2c4cd85f31f7e17dc70a86b90db60cc49178f971f06268c7dc94e30a2e3eacade8f5c9337011c7c580491f5e013470a834306760cc47cb899b0a86151c9b38fb90db648bc9d58f8313463efa4cdcf97008e3e2c0248faf02663eac51986d50db648bc7c193ab1f7e268c2e28fb91336145cae053ab848a570a519c0491f5e04cc7cb80471f164dec040845508ae4eac7dc8a332b8f48bcadc95c58cce1752519cfbf1f563e0c2ed8a32ab87115c31049a38db61b5451987011f56268c28e95c186323d72adfc11102594a8612292a094671c042e28a32ab7b0c642e2899aab7711dc26e45478a8e1b02adcc1e303fd4c5e36c9316ab6f03fc8ee55b5857e43b2ad9c31104da0ddaad8c161025956be2ee824b0ba9312e27884eb189548169568585240956b633682a8a40b006435c9205080e149cad5c165240d554e3639552a8030414a0055a981fa12b2ad3cf79201a06a485055a581ee4eb2ad1d5a30b3e164c5a355a39686165c62b41d3809a012c0e955a182f64a5c931559fa5360df2acec30b24c5562e0819362aa1b059ca86437586ea2a92a26c6d12899562629284a30a451f663db87d8a90f1bc41a45445a7921d829d8c29d0951231e2da88c6a4fb056c0a4525f8d16497a550c785263929ee9ea87972af123ae39e93a90e050dd6a438aab06ea1b744758aa70dc2562c55148eb86ea23ac1ba86dd061629ec322933891d72a7436a88ea94f7511453d857891d71b74374958915451dbe3688779262d0dd654f876f153a521c5558375154e1bac4758a9b09d6163455086410af205ec93e4aa1953e2a6c27594872b3a2aaa475c6eb15410dd654f876f153a521c555954911d623b437f855727622a6c34584770ae215e42bd817b14c216441ba8aa30ce2181c38188bf118222443ca85e30b52104c27184d686eb1bcc9eb880f06ea1d2c3c253b1953e1dbc54e8557290e2aacaa484b309d616349d88aa30de61a14aced25f24f94ec633a85b50c0e4ec2acdc68b2351527e42488c88edf1dbca22d48715561bd4476866f0ce219d43bb925f15462a6c2de8477239205fc8f5476f8616521c55586f514f615e432486410c8a0df43b786c10e925112932c8d1112a1a52550c68b24c929eea438aab0dea0c2c0bf88ed11d605f475186c12a922a7cacd84eb09e22a6c54c868b08ee472c55086a90b121ddc1ba857b14f62aa432682ed293d566ea438aab0dea0c2c0bf88ed11d605f475186c12a92566c54d868b249611dc8e58aa10eee0dd42bd87470c9a2aa434a87970e79566e54f817b14c212cc2ca927da4fa566627f959783b242da93ed54908e215c42bd85891552194493e873cab2b1bd434591c906e61ddaa43d487153d564e21786f90a91564637891deab1f199c153558d88ce1312ac4c5bd23bd561e300869495431804a1e8aa30c0e180c55386d31541498e931817b0c920dfaaa0c60d0e05521ea4386e515461b9c54e86df2b0e2a9aa43c6732b121d8446d878f2a822aa4ac78aa70da223843ca88df112a1ffca43958d153213c4329869b05da29ec335875b0af616b2ac6c6732b121d8446f87ff112a236c3c795411552563c55386d1290e55d6334958ca90f0e041d58a7b152a0bb432a95790d36180427184eb09e22a6c54c866908da55d414480a1290d563e33995890ec2236c3c795411552238c41a88df112a1d7437f87832b1e0e041d58a7b152a0bb41aa83f0ab1f19cc6c68aa10c1a55e4ac0866b14f556362c591b6ab170f3c40755898b26165c54d956114c1561e2de95858daa51d282ec5bd20b947d636d91f4ab07180c3389578ab03161c8db557f8bce18bc1b1557d8e0a55ee44288a4aaf319541768696aaef183434b557583da07c42eb8aa0840f092c1035549aa922a7aab9c6150e5d559e20c88530b32237c42e84c4aacb0fec2465549aa92559c5545549aa922aacab286370cc62a843638aa70dd6) (q (ReplayFast.packedGroup 6 0x442c22b8fdd005255742e181ff2dce17342e18457029a011401a81ef0212008c0158e932dd2101441c87ef0f921e6ca7082910176519cb75c5290271538679982a701e203a412f910f29c23e32b74c02308fe02ec79984872a1e443ab73c14d008a00d40f7801d01ce0194415840520de5b9603b9679020a3ccc243910eadbb03c488740c58a660534022803503de0424011802907e6080c2e1840110721fbc42187c9018a1e6ab64c533008a07bc08480230f7a1f0c42187c92556031620d966701ce12cc062966983365b22169c2d329a310f42e8910a85a73f740a68045006a07bc169911108c6174488583f329a20194415955d0b861002aaec0290405534600e801501ce020c2f8c16920dd17b609c9501083d174601494c085a700a416994c122150ffe0a6804503de008c230845d221e442ca8a96691e650b4e10185c32c0507be2e8901503de440411e911705a6115c8868463222214cc22e910b07e61184887806300be042409c87cf108e106c19fc4b922290b4e0f79101047a445c11a90d1045e43b42e8901500c6017c02d8229021200a40158e930bda044ca68903d0d6a17c4aae82ad0de21bf419f8621086a44242e185cd0ba644340cf910b07e604d43e587cf0fde1edc1ff965708fe3e3416996ab054e07fab01c3f329ce580c200551f82d259e22f6c029004607bc880823d222e08d4868822f21da08a474981ff0406533c2e685d30a4a149cb6e82a7061e1b04a9886fd0bda13dca8f555d8052089c187955cadbb487c2f89232aa3f0a44a8f80ba8bdb17b43115345836e54a20f7ce932dba434411590ed06660c3c11b911703de1b0438e86db133507beb6e90d1045643b41998237222e0c3c74993452dba434411b911703de36260b596a483df4434b6e90d1045643b41998237222e0c3c2e8901500c6017c0848e93222214cc09c87cb0f9e1f4c3df87ef108e21cc2ad86c10a9e1b6c36c96e52216147428c8fdd2226049c09281ef0b023622b72c06304520fcc20d841f07fa177c272862108c2443ab6ec5d1202a017c084802b2dba1bec19986f10dfa43b411891172dc24444b71910d0a6604e43e587ef00c608a401482030b86174c88583f308015b8e22b8434adc305acb6fc4630ad95b76187822900523a4c36096db8db6080ab6cc1ff2b8a080ab6bc1831e6603f4b6ac4a301755b4eb678f328ba308a474985d122020cc419a90ed046208ac88b96c521a11746749822f046a08f487690d1222e0d0c2e856d1803a005422c9302ad9f11fcb66c0fd017517462e8952a8e3f1c7ca9556cb81fa4772b64c0df1f195b1e05d8f32ad8b00a4a67952aad87127428056c181e2121c05656bf8dea59bab5ec43f08355aee1288082ad7305a4b5bc0f703b958be24484872226143488542cb829a0b2cb1756b581d2121c25e94b6ad6706d4a2356b1810e03a406656afaa5605221a0c33906821b02b56c45508615aae04680f501754cb629b841a865f0cbc99656a9a95a0f44af856a7849648424a0c941127e020ab52c25106bd53ce02494f2ad47005400e8082ad43004c00d8082ad3f1c94b109362ad3b117c0828500ad3704b436a922aa76b01241f993b4ad330944310569787ea04cc21896958d0e17ea048c0910126192ab49c5d308215a4615f80caab7308fcadc568f89760332b46c19d2d170adc0655689833a524ab21c0352c855a1e01a81550896590ab42c1bb2a515a0e1f985e108395a060e293acacff0a6417e40af810e121c05747578db21d5ab3ec15f288d59ee07a91dcacf300ec07e8082acef117c2845675887a0fcc20d967387fa59c63f78844acdf1a2c3bb566d87060edc45a566b8d8a1cfa3b1c3bb04b21d8ab34c43b00f620e426f847f0175599e29981368513043418c812285030a043168288a99b1174a6645d18ba248bab32c1e10fea1fac0f982e5041d598e02384430bc21e74b30c7f5042521b60aa812510da156ab2fc22b03c207dab2ec5632cb71b5429254d7829a042c0d0818729ad0b2ea348124812f025c16580e09a8f041c6a356598072111c95556578116032ab2aca7914ca0f14530565385460aa407f80baaca32bdc5838ae9083239aab27c0951d453aaeae58b049cd72c3c5828b072b96520a70fc6472c9d386e70f8e6b1d560c6c70d564f85525284153564d8d26396ab25c6b707f61492b24c31702a6048ab23c14d2c5f042c09a562d8d761afc0df81bb069d4c9eb168edd088a3bca73dd62f264e39eab22c31b28fd590e95587c30249590601f803b055158fe32385bb0b82080c151563d811202aaa50c5bb0b825282a81c07f2a0558ee2c5875aac73162c20856378d7e1aec1a3563582c2077a737c15b2951387e7378e1f062a3862737c317063239bab19c81b06b158c624f80baac5f08dc1188e66ac5b11342248ed6a6030784980562babae1f9c22f8524ac53006c03380baabe302340704e8b8d2657c273fce7f1d4208b47454e7f847608c473f56279cba39842d28e5aac4b1f3c09b5623abc23c1ab10c07900ee0d7ab0fc07f01020d7aaf0c5bb0b7a5782b0ec15b2c3706f40ea4fab80de3eaab0cc1b9036a0d22afdc137262a156aaf0d5e12bf6585e303860d1621335e668860519ad585607492aaac27481c0348fbeab7f0564adf56118dfe5802b07c5bb0b824eaab06d60d1b32) (ReplayFast.packedGroup 6 0x156c3d0886b01e203b43e482d28a8f066c0eb43ff8336076208cd01507fe04640cd81d920dd0ffe022800f222e0004888844f014e3f7401a81ef003a00543e787d3255621cc0738083222a14c4837816722021c042ae4119a02a029c08c4001800241ba19fc1012c6108562f0821485231c5c386952a8233042409a4001a22a0a448868119202a0114007911709be443c2268169014e3f7401a81ef1d2614dc25c800108b6442c1f9841b108621343c695150fa603b4169cf3311663e340cd9528800312e429b804503de007400a967901063ccc07380f72a2a00047c6930b03565a3a148c119202a0114007911709be443c2268169014e07bc00e801508aa59e40418f3301ce03dca8a8f8d2616021c88a81ab03f312f4066411982d200ac749811903f2443422a82d283f3003c88b84df221e11340b480a71fba07bc084801d002a01240fc910b08b6174404180e72c8507e60248117207a113401a81ef03f23ccc0c1808901e24c44b6041f9822e40f40b4803503de3a4c07e833f03ae5a140cd8f8d01da53cc3da9492814f3f740a58061029a05540a9906f202a44448808117207a029c799818301120ffc8858291221a0fcc0fc910f09bf117c2e642919d2611542a182910e3e15b21ffc1191d26116ca7182918e2615142b641f9890e1ebcb6040a79fba053480a815322020554888906f00c2052c007911700460074b3c845508b6117c886910b221e0fcc19f96cf2ce65a0c19890ec801f3f7400e83ff001e0554053400f87fe007400780a7a22207e4837400f8a8e0ffc0538fdd03de042409287bd0f861e9441e829108fe17bc885844709be10141fe910d0b86003c22b899b0c4243b42ef821285233f74053829107fe58240f7810901ce0404b43910e8bdf042409287c710e60a440f7801d09461274889910f2d0e112c2d380e70ab64abc837815b202a173e29891148a8f0ffc00e8547222207e439090988a8f17bc88583ff0522029c7ee81ef0212151cb4395d7221d151e2e785530a8e0ffa2f7cfdd014e042409285cf0aa61f0c1ff829103de59642a3c0e70046562405d43ff87fe151c2e7c7152231151e7ee80a705223ccc1ff85472222055438d8109024a1f0c35a81ef0be2173cb51911101e203a4837910f1f1a056c2f788d922191c6e0f7810908761184b6e96428be304240aa81250f860a440f780e70b9f596488585cf0c49151e14881ef0212007400a84630e36144c8858547202a05342f8808301ce43fcb21454788c60a440f78109003a00540af808301ce151cb21843d221a150c2b64547822e40f4044801508c600740af808300c2054c83791010b9a5b9407b96e1221e3e342948543221a0fcc41b43ff9fba3a4c1ff814d02aa054c80a9111220254cca72952a87ff3ccc0538fdd0212007400a802b024a151c07380f101d241bc8878f8d08c21734041911102b6236488684d307fe17ba46cd0150f7a1f24a7345ef8056134c09f84308a8f3ccc05381091fba0a440f7802b1d26590c21d88d92d0e1104887910d24663a4c35e85ef086a10cc2a384b309a6405488a8f8d010e537a46ccfdd014e3ccc46c8291021207bcb21843b222258bca3350ff888a519a46cc291021207bcb21843b024a1f0c3d6802b1d2602b40058089010e40f47c681170236405436088d92222544c886843f28cd236608481ef2c8610ec092803500565a1c894910f221a134c1ffc5ef08650a4602294e1202907e6231951e814f41bc7ee83ff0ba240540a6829121a200d40f78e9321fe40f408d88d91e66064488980a72d46039c082910f03f24444a98856d0a1e58bc28686c12216150422293b5221907e6082910f01ce0534022803503de042422592ab0f86049c18c91012a1a4462053cfdd05220ffc2e8901511b23ccc0c89113029a0114868803503de042403b816902ce44448808319024e1f0c3e287e9103a029c0f981f928fe003c2e190ed225244344cd86ff06b144a622096c8814f07bc05392ab2cb2112c885910f0557126c28442a1854218f415548d9829a43440f7810900460074b3c80fd23ba05a40b388d904e244448808319024e1ef43e187c90fd251fc876921f0be6539c88650ff8ba240540a681ef004600740c181871e66444cb3c80fd23ba02ec24f96d702d2059c138847f221e442c8809129063254843e187e9107a07cc00783fc8ba3007408b903d030641bc799815b2cf10ffe03d843b08ae1184231845d221a443c888910b02aa0ffc80a85d120dd0ffe231911102aa11748858457221a0fcc230910f087601ec08480230a660ffc42187c92d7a599c25984bb2cd1174601a81ef00463a4c08b903d03063cccb4280bb1f1a11fc87f42919fba00d40f78023003a3a4c1489015022e40f4a68906f02b655742e88183030e3ccc889967901fa5a1405d849f2dae115c7c6847f221e442c88690ff81da4ed22e8cfdd05224054aae94e120de056ca6881ef0212008c00e80150ba2590c88580e701064844230910d221e43fc078847f2d8d5576749815502a6444488095332d8a53962a296e0a9c300ac0248047221a43b40a284570be610d2a68c291202a04640158e930876534488685d12216111c888815f05a7150ca72843485230b4c88684570ba2442c1488447088a4444a33d10f20de17360b481052d450a46169910d0ba2))) (q (ReplayFast.packedGroup 6 0x5c1e13483d106fd5c1604780beae0755e42e4c899114109e698f88950b9209e434b5701844a1beca7483470c020d4438255638d120b64ab185faadff180434b559f82f6567ab7ec11102915bee9ad88c923b246ec3658657277a0d9c356862f0bcd5be632b86cb0b9143fe33b90feadef11f401756f588f615c2354c4710d515bce327860d263e2254aa984850d295bc6aaa89a2addf587c1288624addb0e5c17296e984aa4dc2b73d43f0c865a1a96cc68929d2089430092d8acb323243179658adcb098c8f756e183b653a4b6ec45708614ae617492b8adaf19f430190feada71a0417491c50ecd55f6abe8696ada300941309652a59719ac13192ca874b0e9412a82e723e25b3e9b8880111a94f269e485e6ad93551496d9434a7e70c241c693f2aad30c241c595688263011409846178da6185a8f5c5bd23d5599611a9664a76b10f49da56638462598ab1fc6392c7d4dee028937aace70e0cb3954d1889e5342885c651221543fe32890fe8ec70e143b141ef846207ba3d7c6df0f5d003e076800ead1b022cb4655678cfe559a858c46321614c9636d9324a37f18e48df47918cee1e422afc44f0abd4da60a99368a2270134889428982a60a22250c49f0941000e0768002ad071124b41569788a25a5ab33c1512ccd02be07680ae933711ec4cd564584565912a5bc0e9296d546e118951aaa5b08d4a9653a38dc24e8aa03c595280d58be07f962ea983092ca6054cf8496533ab54c0f52d51533612594ccad271174b494fab8c723eaaafac6392be9554e32795529c3f18e470f48c78cf6231aa35c6fb28d552be07494aea8fb091ca3e549581da5252a48c0f329214e5636d93949167053445948af8dca22ba454c2411151220e1268882952f0dd454b567b811a59ea04bc0f9012d17de02185f6abe303d4af856c787b6566a407c6f3101d4efe22893bea463114491856c58d1e036c17056bd87060ba4b39568f87360ba499e94eaad0f0f3c8f75673876e55c4b365669a5a223543a05659a3b20d8ab18c6270c5a529297ac24d25e958be12382950609582622580f30f19547608080c0aa271b6c2ed44058892171405d91dd08fe09c4202951d2a25147628e86c0ac071a3c9d6555d83824e32a99c08100f60c0aa97c04502a21e7aa89c2310b8a54360f081f4a9e71b4c2eb4c2381f2038404b8c22a9cb002c06754e18d1e136aa6fc10d02aa53660c38124a9a308f4a5cc1570f3d157e0ab87010abd51fe07f8836a8cf03e49d653918c8619242705369863204a2996c10503bd4c0e080849f2975487e31b8643054547d63778550a3cb04149b144df8202137a6a3c24f1a8d026e04e809b0c95463e08285088be304042f851298af205f4017511382b64c0a886c39b06aa4d6c9d493a2891b119c246510b85da4f54880c7970d3543fe1748696a1db114c21944f782c2075216fc07b09ed0b5e16f864305ad434633b82c4a07b16d43388898a02b1854a744fdd990e076c6e44f5d8cc63d727dbc8e30ecd1286250808f257e02427cbc89d23ca16ba799c0f72719266e013802b030215da46cc6b9069120f607e8837811e47723eac6512a891ebe36294448e3f4da46d9471b9f6e465425d918e8e2b07c486845ef82e21f543de42cb82160b2a2e8c44507e612e499645cf829a53622e6c6b50a49137e24e80bc87fb01e40eb42d388625a5421a42ab89120644062c08701890006000906e842b19948fa41ef857e0852000c001023301f47cb40c581d202b2053c039088a4aaa000c00120dd001e22a80828007022cb4740018002045400e802b1d260584001910f000e5a8cb3c8f33014e1134222844b087e445c8859111221a144ca8986c0814f044c81e8111202a03dc7c6819d011200cc073804503de029c88684bb2d1e003c3da91130f3e05442889110814f044c81e8111202a0674019804503de042401580a7222205443c6930b0f92524c09b84b30a5210c2053c111202a044c81e9115097a003c2889112801f1224a97400780f658d40004003800205840889015003a005426f81052da24444041910b02a210ec2308453222e443429983f3000e20e400140078002044480a81092971000e01485cd080100060f781090046007400a8fdd006a003c88b80a70002444422780c5022e40f408c906f02b6000c88781052da2020c8858453221a01249da964308fe060cb634003a0de04640628117207a003c88b80012222113c0538fdd006a07bc01180291d26000c2e88183030e01ec79991132d9a5a14b6a847f1f1a442c02185ee80070314837815b0232003c88b80012222113c0538fdd03de0424011801d002a590c09280490086000c00387c3221a3e343d6883d01ee020c228910b2d825b4c1fe411981ce031400e8015023201fc07380c50282075483741198106056c83740c5800244440538fdd0212405406285cf024a52e43de40c5a02a011400791170002444422780a71fba00d40f781090232443429980c522160aac0739390818b0004888800f222e113c7ee80c521a21714b0142ab9fba008c169910f08b217c479981910556444a2f8c49d01750b4e0079117000244440538fdd089e07bc1694119a02a003c88b80012222113c0538fdd03de0464229910f0b9e0b4a2f7c79b0fde10142e6c5c30b8a080c86842d3808a00d474991150b4a) (q (ReplayFast.packedGroup 6 0x954173974eb10b5c7494f5883ac624f22c40c68f284d61fe0b793bcb0fb4e647de587b8c0e2ea2c3cc36325b61d12c3bc63b0aed21fe306887eae475c8c2ff58758ca21cf2c39c24d244561c6339867f1ac161be026804b039161b6020803b095d61ae0148180a79b119c34a93cd0989558e1339562b0d31e1cb04586784b62262c32c5890ae15d36233974cb0c71d3cab658618c0e178ac2fc6df113961768f489a2b0b716f430d8f068ffb1ff49b857bd8df65ef2c2cc08f2d99221e0f89439110e0c8a1e4c3c90bcd58ee334963ab0af0f1cab454a5878a1a0412d94a497ef19543298bf6b0ab4a2c32482dc91034764440585386123332c28d829309f19042b848998d06119c44c584d8c860a9ac25d4b1309311ec2bc58478b3a317ab7bd6f52dee15c2abfd1bb23b255fab34c6790bd150c609794309b3318346cc5545871e59a23d1c3090f465512c22c3c32d9160ee6a08d6509ce36aa64fd83b193d47f637e91fca9630c34a5858438776474ac20c16f2f0560fe2b88641253d60f607d9680b077331c2738cacb07302fcb8280930aed60de0bd85728ff30bb43b187f92e9d60d637a86c0b0671bd42b885730c8a11f4bc458318ec61fe22bac4770ae923361aa86df119960be3c28772b05b18ec2b8582b8d1a60a637a8776b04f05b48e456fd82b25bf2c0fc3bf3035303ec0f8c0f07422a1ac12c0db05ad5fb6bf68c0b05ca31a2c11c3a1070e3442c10d7fd191d5fdebfb8ccb07322c32c0fc39f073a2c32b83c17b2e0d517ebdb817b28bd607632a84b6b0371a042f354c587ae5c027c1cf830b3a53127c1cf83173160662dd86d723bd605e3398651279151de1aa9476b02b0e843a05813affa60461d08ac8919b0e5c466580f90462374abf580d877e30f2c05c1d1039a02540705669acd222d2a37c681077e0e84a3785e6b0130eec1db8c6ea51b1a349465751906a5d42c03c17f02fa3a8ac02c09b2f1150761d0941cb0071bd43b958018d1a484ab47c3552d1d5ff61c197fcafff22d463657fd870e2ad2bfdc16f0fbd5fe643e83eaafef0e841cd8ab4afeb45b47cf81ab2039498e1ea9262afe75d8c5a357f187720d8abf7c3b906cd5fb617682e917ad5fae1d596e49e33063c78c57e994c25b1c54d57e786160f3c1d593e4afcb05a40ee45f98d0a17e2a13c66b2bf2509abf1c2e92e51464e8af874f23251ec61db838306aa1ec4b3657e18dea5f4abefc89510f55f761db88ad106a5e7abedc6630bb95f5e17497d6afb30d54b5e57d78cee1a6abeac041007e1772be9c68d07ba1ddabe8c3db028e0742be7c067005d5f361db8b52af974b0410f911caf9311c425657c7828a047240bc81711a905de35d830b079a226c0bb930d02e63a8a95ac15d25695f160b78198af87191436057c19136517ea2f9266af7f0f5c96c57bd8d0e17e2318c6310d620d8abddc6012f7522c629788b0aac70884ab1437b87660deabddc3510e5d5ee6226879eaf6f05ec44d57b58c020fec2ea57b39836180c60f57b18dda17e2bd7c6b90d7a1cbabd6c66529e55eae2338634af5312e42f157a78c0253a2bd2c16d28a95e8e02780510bfd5e8632482a48bb317644bd579f85d20fb2b9ec6712e795e760bd8300af3704cc26b579987420faabcbc6710c0e1b842f257958dea1522ab7d3d510fa55ba2ecc6670bb15e4e30386e10e095e4633285d8af1f0e84566430186160c02ab7c39f2add4ebe1e793aeaf1b098cb43578b89ce1232bc4d4dd03015e1e23b928aaf0b0f5ca255783876e096c1b35781828e072abafc25b076e5d7abbfc02d08125c2abbec6fb0bf95dee33a9552aef31a3c23b864aaeef0ed49305775844a0d1abb9c1b903a9186630c869aaee3193c3068694aaa7139c34a487faaa621fc34a576f876e4422a07d23b112a0b0434b8209281d5db61048351068d55c612d82e92ae20d8a3c5c7eb0f155dae34286f30bf55da631d864905515d9e17683ecaecb00fc01d82a0aec71a341ec91a8aebf05bcbaf9750aec3137423286348903120434d575f905e479c1b3575d870e0e14548575b804e00ac0c0575988da12b2abbc64f2aed5d5e0e08344aeab0e048f15753ac42476aba8c3bd07d95d3e0548661050902f607f80bcae9b198431a574b849a0beaba4cf6f200606ac84a5747831e06448495745978e0ba45a857439eee402c0d590c2ae833f047eb81ab1eb15cfe7938f0903563c5a949c67525255cf63038696ae770e7459d573984d20dea94dd29b252e0df2b9bc68b19795cd66e68db99b7218146e14dc78c1a371a180c3cf06020dfab99c09101755cc6b29808f05515cbe1d585f4ae5b03fc060572ba3c60bf2b94c6770d2d5c9e30a86ed0bf5478e1e591e2ae4b40b40c48f1aae2b2f341aa8b6697bf5c545ef8c24ae470144216802e8e2b0e5c38a57218486089ab8fc68d19795c763208578ae37193c301958310fe50e2424c84911415c6616c82d70d1e4e32b8bc15f029154961129524ae2b0bb41728c82a8971beca2557138c0e36dab88c04d00960742b87c10706092f7e1748bdeae1b050401755e986e215da960c2d925820b82ad7d5af0c4617529d7d1ef0c8646a29d0c6e10ce2181c2f293af0e09473632a82848baf175c2ee845d239a4e84af45299a5364a62b85c5dd2b5e07fab84c3c10b3a4a72945c68f2515) (ReplayFast.packedGroup 6 0x5e346d88b0b199255d46d783a70cae19b4367826326b623248dd830b06ee0ed49288da320ba358cc7d959f175965363359580b297023c0175949a3c631aaca3c681077e1da2c41c75d0f0559661dd96313106596439f5945a43a31aaca1c5ff322617eaca0c2ed165d44e63a7906ea22344443a79138892f125c1f652dba5b662eac9fc78527ad64f6b8e8776b2770f3cc1757f987425fe243ed3d510fa4acac3fc39530fd554e33a9552b273115c21959378cfa178ac33c73930cd64d689685c521b14bb62c0993525d93cce0db8f32b26b232c9f059338d0e10bcc4581c109c164c6a7489b8b25f0e241dd93c8b25b19cc36f88d1119e232444a888523761a5c38283e513450f2634083c8aaa71834aa9592b81e603c414254c58d861ae4a625433877e50cac94c3cd2b41649e2cb9436b24b1b9c57f546b896a1d9a9edc42f31164f6ca35814508f1525e3b387650c5e525ac91c3cf2d7d648646f9436b23f180c5df56fb87765beac8ec3951645646e3398766b1ff63fc9be59198c0662fabd4d7a90d29645e27597d6a7ef1a1c11184dd09ae035c9fb5915ae3a4b4abb6c8cf110a234444886e10d861ae435a85e52eda1c12c89c45704961892c88c68525a55dd635c86b52ee9643e02480472cd15e6643e979891d71b84328860711d564363289797293e1cf2c85c413041259a2aabc3872ebd555636f955530bd45de33a867718b936f6468889521fd347630386031b7920ee36a872c8c2720ec3094d1b89fe42ea68bc68b09ad342e04a938a99df135c648c455086931062ca917696e316548614acd85d24a4a4dcc9b916e2342c5668c911a36160468b8651270a33bc278955711a2234c44a87950b5a165c68e97632fae3102aabcd0b1922346c68b86512aae2b32c84c0950301641e377872e9923324468b85871372342c566847f0afe13c48e584ff03b242d2a27c355289d64163c7937eb20719cca9c889ca89f0f049a4944eb203515c2e758ff8f2e5f5ac7ec35507d163ee1e0859f24f163de32e85830e855aee23096ba937326e46854d1986aa1b243824cfb88ee63124dcc9b919f63cfc68c58f38dd61de492558f18aae1c1a681c2ed252526e668c8587192213944dc8d030b1a12cc23f8acd0afe13fc8cc58d98b1e5b4e373889ca7e30efcb6953d38de21cba68ccd1b270a33bc32e8acd1a364f4c6858d191a3a26e4681858f07421d0c46488d331b21e549f858d99a16346468e89b91a061b9c2c791bb10a61d8467d86812f0e3102bc7c4eb0ca216a4465873c9a33346c68c936187b645e637b982e9a33345c9e98d0b0ca20a348bc83dd0eda310468c8cfb2f1e234444a97d709e233bc9b081c523915e3e328978e9a33194468c53d3a7a6342a8bcc6510dd61ddcb37868d19f6310468cc4eb2fae228c3c798f293771b7c3b049b99a1663dc68e89b90b2663c4c6c8d190dbe1d8447087951376346c93a8cef22f22b32c6cc9b91376346c25985630da21bbc2c385492462147a9e9c581159926ee4dd8c91a70a33ba4ddc9bb31ee34724ddc9b931e2164c4dd8d190dbe4f4ca0249bb8dde26e42c984e508ce63c42b18acd0a92324420998d8937333ec4dc89bb2d8e1bf40a38d1d24c23104685938519de15342b18d190dbe607c46d878f280a3cfc68d5261828e1bf406d83d703a2615493082190a9a05a4041845508be1362930c3d7248e4984b62842904d652c2c2ac0db0d1e04140819854b1f31e3c3a158f787b6345cc7b8d0b270a33bc68d86f52cde33ec32984eb2fc231045668c9111465f5a648c57d0f1e503464858f78dea48dc3bb536189c613ac9b08cfab1eb0e04aba578faf1e1d0ac79d4eb192163c668b86730cee3474bf08c40b1df1bac3bb58ed87822b52980c22b2601032e04380cab1d70a5ca3f58e988b6010402580f925e9639e1d59284b1cb0584903589182aa0434c4857f9aff24d6ac71c02300ee04b29f3c26927cd4c6eb7c931b27c1638644a8824b1bf042cb2158dd8af61d029d4d3a926b5616e2dd985ab1b70f54ad0577f8cca5dfabaec3892eb95a36075968ca40b008490256698dca59a20bbc64702ed50e632d9438a5970eac96553ab83ce4eaaa8bc0472a2d636642c84c4b1af01e431253378cb650e40f89336b1ab602c07c81d0b1a7430c7eb81911e4d63460b68364b19f08a4108450188be14022fcc6f30bf152ce03f94b2b19b0ed4b3758cb8c0e181466858c999022f1c6b980c90b2a3de2c63c6632fa9631606d8d6cb187165498355418c9e1834aa0957b318319d42758694b17f19c434a58bd9782181c5e358bb84b60d8a949c65325255dc633a84eb2ee14eee1c493bb0e81622e37c988ab173469c8dbc63b236d62de98d873cb16b0e1c1c18abeb1670fd420858b18db65712c57c4eb0d3562b627886530d3562ae3398694973750f45cd58a98b7a1a2490958a789d6352ab2fc59322ed5636272958cabf70544afd478b806e1e2cb2f57b58d2a5ed424841e383c65302bd5c65d2f5562962088526aa831b1caa058a3910a603a695c4eb09e234aac50c4f11935627e2c38756b13b116c293589b8f1607d2c4cc68f2851625e918854eb12b153437c9230b12748c42925891a7da049ac47c607118d62362c38572aba305b4ae8588b885e1542c44c59309d616a29eed3dd104d563e131958eb10f))))) (q (q (q (ReplayFast.packedGroup 6 0x4fa4610988118fe47fc1c68cdc8fbf49d429ec1311b9e086c6e6853d0262373c10d8dcd0ef64e145918d490b020e5466488c9237619f46b884ff0b264e9a33ec50b0262373c5278a4b08ee4724c998dc1248a14fe1e2926118fd14f65e288bd1645142e0988dcf043636442c793851a92142c6e6857d16460e541dd94108a1704c4234c78327b104c6098878508d213b60b6988c89d312cc2c684e509fe4652266c5790c8260a2234d76318fe096c23486410ae215ec5918cdd06120e341b492d111aa50348d38dcc88d311a46b8976318fe086c9698bc50b2a528c3ef4469826211dc8d38784841b4ab427f420b89fe1394acb4131a3a641ac5e282ad02624c746b880c9041504c609888270fc241ac5e2821b1b22164437b924b1ae236bc8dc413182624f5c6e04131a0d62f14156821b0dee492c6b880c9041604c4434885d280e11a46a4420b978a086c37b924b1ae2165494f96dd0c82352427f857909ca4e647d94131a0d62f1437b924b1ae2096c1e1970304160834b86880b2816032410d867d0b6a1ce45268a491b221ba420c813110b211a46a48467238e193432e924d1b9911a68358bc50786096c956931702da3734c8e83668263165426584cd09d213b42358469026214fc29e850b0ab261a2b86cbc50dee492c6b880c904360ab496b94071a925b765e2821b0dee492c6b885952db95c0e5e286f7249635c4064821b0b2a19f415682c910164b5ca038d492dbb61f495653e987224fa2b38d62125f9567e344822528960704170554f91b6479ca72c3bb2ad11e66b3687992dd9528e1c18cdca823373c60684b51991474e90e8c7e9f1701943cf884d0f6a539420e4db1872609641e2881f8d02207a6d4c3c702de36a26d7c16f164536a61ca91d29ac70d1c0e1834a999333243a04d3face2107a687c0dd275a5042664c6cd19b930363b38765248a49e434086e71b8235c463f927b1b212eb69c28d489617164c2cb8b928c33194c33b82e70c325d3a10dc21b08e21ac4c328dae8ff31a842f3421b9b522eb46d886731a7e2c2c10d8d0f070e332460682590ff133265d687830d623e2c6d74bad975a3322635c8332f3d2eb6a51976318d636a4174821b1a1e2c2cbaf8bad0d6236bcb368825112a5b1c9698d630c824a4cc328d3ea9472c2c10d83871a1d51fe2298434a4af0c243669878a07b1b9c2ce87688d63086c68786b1181a197c81e8c6b24ae553c5d652578faa1cec9b0503d8faa1a34969821b1a1e2c2c5d6816f24ae1ac4606865f0436343c12c8b0b072a0ed481e8366a4af1f5434691a8a07b4b4446a938528fe1d0a6d1c6e924ad1ac63ea873b0d6231ac50fc78524391ac6585821b1a1e0e54a5186b11a7e160c3a188c90faa1ce412d959f175a5b1c9698d630d0a119c6d1903d1b511ac63ea873b0d621a34635959f26c22eb2358c7d50d62287c63546b18d621f54c0086bb2fa607641ec8e52943f287cacfd4a30436343caa7d8451991528e32e8d3f0b0a197494a8d3ea51f5f0c2bc46b18436343c1dd83b72b3d1abe32a97028c534a3c1b444958d5e1a8c35586b10c51123e24a862b091d4d76b3698e12fc54ace2de85bb0c4148f61dc9179870a5d9a3eacda91b62086c68786510ce61f546068d9d84b20e4c1dd881f903e367435394a29b3b179c350881e9b036314c8596c48fab36c4328821b1a1e33243ea838f0d9a2344464923d112a46ec635825f0ce6194410d8d0f077664bc92286e71b46360496c927b07ae358cc7d8bac943f4b4c5d64a1d87724fca43ec6510e7d17ee1dd949687ef17fc2fd83f72db9175e12582008437086c9ae9450843765341e6821a84df024405c421ba2f2303463582e50bae086cb10974b25fa41c210dc87d1b5e33245858c6b2a9e36c434092b322f230341728255329a4d742eb8a1f143a0c2c44d821b04de09b46c086e7303e237c3ff923b2dda5d3c1608d9d1a7e082436b977f2e1a0d1243ecc6b2a9e36c48bc8c0d0bae21f2aa7ca1f2ea26532959d179181a0e74585487d8d024acc43e882d0d42553aca6d179181a4d74a288c6b05ca175c0ec82fd20e20f3c3c19078a6bb45e4606817b16164d741b781d9073a0f2cca68c6aa8ff160c69f535d961645e46068cc9074636a40bd85d703b20bb48459071076651fc30e8f21240e02a49ae85891a7d653617282fd20dd652636c94748e9b102c29345d7b29a31ac18585d71b620f04b838bac8baf1bdcca68c6b0d1a4874185994904d20ed48bc83b30e921d342eb8347069e4ad416c45d79b52332437b8c0d2b7208942eb8da32e36367292bc67b24ad6526ca4994d877a2eb41df8db1143e5d4650e98daa3d711ec1fc5179a3d636748bc8daf07563634bf38782a2f349445d6917907820ef4acfcdb12ec631aa8bcd25103b21cecacf975122f236c2ca2c6db29b95d4639d875d0efe428aacfd251175a33241cd83cb18d636a4a7593b785d25d4446a52818b0619749db525184c65eda8f5d1eb07561e148f583ab04c64944bdb8baca4a3066c0ec925125020f3c8515281877a6512928cdaf070236c41e0935b214623241b791bb31f647246b151eb99921b3c50f959f1a7e1964bc68db10bea2eb41e091e318d61a04ca68daf0efe0e6c928915726b64f246d188c90dce0c2c8dd8d8131f6358c940847723d5653e8dd8698ab3f) (ReplayFast.packedGroup 6 0x371430d8fb90e5a118c30f83fd1cc90c7e2dd85bd0d761afc35b831f2522371430d8fb924c61cb41a3834b08c6187c73280792c354a46afc87809b8b16ec6dd85bd1b8a1aec35b9290902b07541a381bd06950c7e67092f925d20b8c1a892e70b7636ec18f8c251c3e03fc97392fd1ca10c7e18486cf04b207c49b88815063d4e2e35b932b88b6148a974d2e925f30d84afc83aea5cf0e2497352e98b7636ec32386392c1e3384151838326563092973d5f91ba14af6396846325dd4a7e08b964ea5231cac28586051e0d49ce31f864725d244fa931c6bb0b7616f435b861b048a1cb4231861e843318fc323821905b5492e22f8506a32316ec8c851ff88c24aca8fccce519aa181466d51d396422cac3038b26a37340ec0c58f2aa0cf419c7ed51918db651d2864c45f25f1427ea4c88cea13b1b14a37506783223caa7ded13721ce09ec7a94fb3879a4a440a386fd30061c942a64f718766478a7a2c2e505da25fa798d09f0e9e422a6e7c3890e852ef65de90669b9b52c48fc4dc18cba1b14303926526f936be0c080252ded36467da8d7189864632475c6c511d535268ce919109763ef268fc6fd175933f637a8bac99bb4b0c4dc4cc988ce559a4ddc67f137531fe34286f32f45308685684bb21693036945947f31892ef686485e1215d293e36286510ce61b7c5278bbd07c20f8cabe4bbd949e1b1432886730dbe268cb7888df07ce552a527c6510d8a64b4b3543f78d1208941fb942694975bd48f98572892f0ba424b97d6902f0e9c43e4323874e503440b8322943700fcb5349bf9e623d141958f3c8cfb049c00681f6884f095497342bb8576109c33e8a4f137e292c5de858f1432286cc944bbd940e2824c9449bf949e36545de89bf17912ef652a8a533251293e5de8dd10dfa294c52a830b0db2293a5e2c6d12b212ef6526817b239262346d585931ae529365268477234e2f1c2cb8daa949b29345d58593172129362cb859f1ac1292633381fb2da119f621382bb0cfa29245264bad809a01442a84b2393e627bc0174a4fa8ea601c9474a499492293c49b89351756164c5c891c9239605f40bf8ea316462ef4ac9850f28e92c8e527893714922eac2c98b91239205fc49a817d1d4629cc8e5857b0cf20c2ca3a8b23119246ec92283b5175a51c45e24badaeda181436d8bb4949f29242cb859f1ac24e145848a1b1432331c1d384771a7a19745278da127b61a1c217959308be54d2527ccc70d9a4d5a526c2bb084e19f45248a4b94962e7c2cb8d7e9497163c2ce8baa94932f244df8d95270a35345298a5519c21b346d6937f0b2a233c6ba88852392472c0be817f1d460c2ca3894750a16143c36d83552b2636ec9d18dc4937f16446d648698dde4a3a33ec4272b3a0f342134429a7260332213c2bb1a4626f44df84271a4234342c785970b2634145b98cfd08ee472c8e4857b02f264cc56789b90cfa21a446888c9112246ec9229247082610a4b3494b104125dda434c7430cba4e14678467d874234822f4c6fd061a1b02213c2bb1a4634342c98f3f19f90aee15d83db057619f45b98d0d0b2216546828cfd23921a2c98e84770dea109cadd80952716292a213ca49084e17a49c285088bd3472452484270d1621a498e84770dea01e42f48a4b8a9a469c2b187848bd311dc08b9523065a0ce48d387850bd21b542dd861f0e5d292623b868b2392135c2709763307921a6c45842f067a522a33ec3cf057517a63b593390f090aee33e8869149260acc0198512d7e293415d859518b22bbc2f48d730e9e076465783bd0732422a2f4c2bb149a292426696bf0b2a60ac62c939914962924b5f85e9270a13fa2f4ca49149a0aec0d7873b0dea60bc2b181d9213a169484d42bb949a2924c14863f0cde61442bd84cd2d7e60ac9cc86f5101e2ef45c88b4d14e616d42c39385178e13fc5c08735149e130c59188d111225eac15d85e906161b8499c8bc4964750345b04a4f89ca07647ba4a4d9756292426696bf30564e646b08c690192292e0ec83bd1ee129265248a4b149a166c6bf4a4d94922eac525c5950b1a2e7a524ca492b362e442c88d589493566c6b048bd8c8246a2434c67d16e621a468285911a1921a633e8b732d7e33f42ca8d0c8cfb19f468686f72cde1ddc67e86410b1a15c46828587305e202e2b191fc8cfb05ec93186bd327914fe24484bd296d001e02880068a7b192431e986c8a172eb4098c80b0a1614f429f8c210262347c33e83d318fe0bf417281d920ed202e285853d0a7e30840988d1f07aa0f443c18c7f05fa0b948a0453d826214f468f450b8a7e308423f81311a3e293c52595a12532142cb828b23015249ca3efc66b0eb514fe3ef853f0262347c13197eb2f6e1e1493847df8a7e04c468f83cf079a19f63c192708a7f292c52781311a3e142c94c853d84360f3c1e68dcf0b2e2f12285c1311a3e086c5278a4b02f605fc0be8bc51d46165c2c885951b9e36446b886f52b2a492c8e586c10e8e1e121c8c39101524f749f441318fbe2c8c29e81311b9e086c2c985971ae22f1423b91c90cfa05b446d91e70a164fa4610988118fe4af41848cdc8a1704c46e7821b0b2e2f142c98d710a16293c525853e8fbf04c46e783bb04361f7c6a48131101635c427f84e50f064672405c1311b9e303446d91e7164614f423b91c902da)) (q (ReplayFast.packedGroup 6 0x3b5473883fd046e3b72a46c2332919083e3e5820f264f0cc41958e331d9a47feb2381ad1db539be128872723fd105e2dd85bd1dae112c9938ed90e4e5a62107ce830fe2105c1968e6f1dba08c4a7394c9041d539e76686bb0c7e1ddc1df80d8a9930784a46d60f1ce1105e74180470fe21f2c01a86bb0d7e16f435b8e33029a042cb2381390a5255a474b822d29ce565403d80e729924dec3cd8e071daa0adc20b948ca9cf053408581390a521aec35f85bd0d6e01fc0b5937b1db2539c76a54c98d761afc2de86b700f6039c07d937b29921e6aacac19b03ba3952ac9c5290b7a16fc29885371db2324476a55698336526c72a554b808e08c43cd4edf808e011474183311c6539be2dd85bd1dbe1c8c30d4815841239bc08183510d761afc40a4e6f86a239baa64ced7087e3b52a54c6051db9528e6b58ed4a9330ebc0ea81bf06fd51be14b82fca84f0234adb40b9811a02e28e2d1c52489504630286030a15502e025804f05c1501e34b879710f94af635d85bb0b7a1adc95e872aa7d35024b2b53dd81ee13da9d3ce29033a37fa9d1c03d0b8216fc04a8113005d4e4e7168e3d0bc238d29b9c5bb0b7e57ba774c16724593a367468f069ce73b542e28e729d1b3a342f08ee8a6bf3c1c76f85c51cf94d462588e62a69b06fc8ed533d8b7616f49d24881a8722204ab452e9a5fa077c0ad81d900fa578a948c3552ce547e62dd85bd04a247e2931d589082147e622e8620a21b3774725827b1c8d3f762e085bf00de5f3a7d5c1b5069d3b4e370910c9d6350e442088cf23e13a9e9a68e169cf3090489f4e27836a075270cc235047239a26dbc5110aed362e24e84109adf1adc2934d6b8b7a16fc2a184349a8b399c2e28e8297ff15f43a14a47948a181452c4a39a67a4d6a2e3c6bb0d7e16f42e08349115252a2258d6071c8d0d6ea1c8c10863f118c258417781ae13720acd8b70b8d036694880d917fe03640bb8f07063e0d6c9bb8a3902b20bb475383050206399251cc1770b76291c18f8a39146e35142b4935e9a8b3eac7324a47863e583c73e86450b7618e42de85bf0c0617145238a4519b63b7c0f8845b0a1a10440ac935f2bea02dc2564bff97fe4bf473240d98d761afc06c8fb917fe4a4493183470696586c7324cd59cfa3a9c13d8df69907091489f4c778d761afc35b81bd03724de260fcfb903bd2ffe2dd85bd0b9701eca6443fd8b7a16fcc9c40d982ee1aec35b80d90e56616c18fc5bd07f9036606c878282b316ec2de97b281b31aec35b872f0ad603642e581591cc603dc35d86bf03ba06fcae7415982ee056435d86b70e5e1afc2b185bd0ad24dec06c85cb063e18fc3228bff09c2141a5ffc1051cc50c7e7098ee70c7e19142de84db1de612ec6b78bff2e3632d206cc6bb0d7e1adc39785630b7a15a49bd817702b218fc32285bb183636dc6cf8d8b05da036418f84db1ad610642758ee0863f16f42dd8db7190635ac2838419020e3a6206cc63902b21adc35d872f01b214342dd85bf0ad21044322967b1c3212b206cc17701b231dc2dd86b7063e149c66a874f1c350c7e2dd817702b2306c17686bb0d6e1cbc2b18d8b1b3e16f46db86bf0ad24dec2b586450c720c7c2888c1f1d3210646b58c831c32129c74e84f11a89386607d93852ced320e31f864509c1307e64182fc8b9705dc06c81590d761adc39785bd0c06307c17685cb0b8a39a4ac58e4699070eb490394508b970bb432785bd19b61b3c1cb81f10b9639c444485150a1a200470c8e79050206445904c778f021aec2de86b70e563c1c1fec3fd0c1a180c6e443fd8b7616f4b898dbe84331a4c75341598d761adcafc8d632bf2036498281770c8e18e43be8f0704320ff40ac8c77028e320c15292011cc9320e0bb80d92bf21df4783821907fa4c1463b814702b24a94afc877d1cc931de088803d1d625bf463b8e65036a06f40dd8ed323620f8414b8eca98ef3ac47328ea7037a0f9476943fd8d76191c35f85bb0c7216f42e08349295222a41528e651d4e03f40b081d505d20f5c63b860318f908662dd85bd1e0e39f47588e27063247e206cc6bb0d7e16ec2e08203245e01e403e834b2bf203640a092e90efa4d4206cc5c10b760814afc86bf245e528401f93050c8e3a8c06c829d011e0df464183fc81b300fc9828ea30b8216ec10295f90d761afc917834b068e080c03c8081294216f42df8e1f043246c40e392e90efa4be415680d908663c1c7588e8d1dd247e41aa85e11fb94be68e480e2a5d31aec35b8d638f021caa10cc6bf0d760d1c1b780951ac608641ef52e78d761afc16882cf068d0c7e35d86390d6e0c7a8dfce511c9a0f9c72542018b76170414982470401371689f81d90c7e191c1eb95e303760b72641c6bb0d7e0d1c1a5815b037a18fc32383df2d6e0b6a612ce632c9a392a1fec7811cc90c7e3c1872f0a221d6c3c0417799c2294c18f8d2302ee0ff4b078c83184a39947d591da984b16ec6dd8c2503e239f2641c3fd1b8a1c946414dc5abf21df2641c3fd2c1e16ec6dd8a53063e348c0bb835b190637146124c8387fa0d442dd8dbb0d9e294c18f8d2302ee2f2431f86470d7e1adcafc8dd10cae0e6c39f88d5106a0fc41f582e3076a0ef48df837f190648549b995892d550ff694883fc9b8b07c40ec8e4687fb294c18f8d2302ee16ec35d85bd0d6e) (q (ReplayFast.packedGroup 6 0x143420985bb0b7e2bac76e8ed90c021174b1c815915e53b7672e84130d7638a42a7853315cd3b662de8aed0b762bac35d86b71cc652143028af106621cba738c0051ce257542dd85bf1daf128ca8184109ce3001404f8645082618fc06184e309b657ac738850d0d76152476d8e3515cd39c63228639095a39546b44e4387261d126b4c5bb0b7e1adc99584109abb15ecaea496b848a0b6a27bc0fd09ed13f607e97e4813f00143228d5d013e38fc27e85771b16396c0768043018618fc32285bb0b7e143428d84a31cba3a5c70b8411244a05547318e65006a061403d84511ca2030426d8e570e9e09c414e82970976391c7259219184a62446b48d7305ea0c6415c97f889fb38fc6ee8ea70316146c72f409f9aba00144b592bf0a36027a10ccf0704323bda04fc00501861914323809f00821aec35f86b709fa04749bc8fdd1c7701a40ef44fd8186010402691b10282076203bc5bb0b7e01fc03e807702d238ec208413f8c8e191404f80410d761afc2dd86390b7a17042df86b700a2114409991b1082212b427e813f03ae050c8aa851526f104fe0b4813e92d7357400280fd0b7616fc95f84a312d6104271dc6b7081a148c0b096a30259362e2dd85bf08b2362a6aece711db2357400286451dae15c26aec0050c8a16ec31c85bf0d6e35749c584110a4647942564d5d8186001431f86450b7a4dcc26e92311aaa355e7218ef109763b926aac0050a1a16f491886bb0a923b6c71a85bb1aaa355c6a98d5d0c0635626aec0050a1a1aec2de92310a9216ec6aa93730af616fc71d845d2c7235740acc6cb02b138ee7818ef30b4a3bf20acc65702b138e677b8f050b4a3bfa71ace3b1c7214b42988e349c733b8c29b8e389db7056cb594ed99ce2030c00286bb0c7e19142de8e611c2e3ae426e8e5b246212f472b95d50a1a3974b1385490a5a354a76bc5bb0b7e023c25193ff2da93b56026811710293ae62dd85bf08b24dcc2088e5f093a3ae2766ce171cbe3ae60c88ddc9d5b16ec2de92ee9d2f16ec2df86b708ba498a745d5bf0a9d3a0e03b85069ce3001472ac6450a3615c2721c4bd09863b82719d4b5015538863ec81709c0f012ca0b4deb8b0e1dea6e2c5bb0b7a5832167c49f2a39001632285711d9a0012107c161265907e602593a282ef16f42df947e800b39541078ed71db6001471086bb0c7e19142de85bf02c207640ef819b00f603dc0bb8e0709ba390c25e843303f23b542a88e330a6e354a107ced71db6001471085a5041d07e676b8edb000a388401e863f0c8a013494f81b51c0e137425e8b8a82ef00147108ed71db600f40b685111db20b3c0bb886b26161f246f58e33009a04446e28ea3011a021470380ed03f137ae0879593026d37160b0803d009a04448d888f183765ada167c0051c420544adf8e32841f144476c41779dae3b6c0028e210896156cac98177022238ca0bbcedb000a388401e863f0c8a16f42df85292b2614b47198ed5009a5bf421c81771d4500160028e548173154c2924005800a37ac07e92e8800b02e400281831c863954107828983720762107c20f0172001414481831c863954b1b86bb0d7e3714b0c92c88513395408192e88173083c7568239046a3a5ca508e70800b3b3476b820f1d5a054c0028e3302160a246f582cf024602e407985c71d2d0b3e1078ead0b76170418c83171ce23ae414e820485130014719810b1d9a3b5c1078ead02a616ec07880b902460c64b028e708173042c0228ed7041e3ab40a980350b7a16fc3de87c30f924aac21d843f1daa5bac21a40059d9a3b5c1078ead02a600d42de8fab0172206c3e182cf000a381c021879b0fca0a247388319024600340fb8ab906b25844a5448158b8216fc01d994a85133b3476b82cf1f560014703820f29423a5c0218ead02a600d42dd85c1245e57dc1028e831dba09c474540059d9a3b5c16780b90f863eac026820f1d5a054c01a85bb0b82205474b80051ce200fc94f8e43021a048c18b922f2bee081475c8e831dba09c414e954b1bd61ea476f400581721f0c40a8e971d9a3b5c1678fab009a083c7568153006a0c6414481231c860014006929f0f3600ec3f28deb04f607ca40ac20f1d5a528473882891c8607049739466859f083c75680e701e603b40788e971c0e37ac72a8815011a06ec74182cf01b902e67668ed70fd223c407980ed01723a5c7038e8323ff0904167913e91e300d47668ed71f56083c75681532556011c741820f1d5a16ec9178e71063223c27d5c43b089610fca518ed89dbf022407780aa9d9b395408292e8841f3954107810525f9105e1689680841f395497e8edf1d2e3b347418417041e1f9405c87a90d761afc07e80f71bd6381c8ff80870156060c7218fab03b1105e08f841700de019c07e80f718ee076220bc1671d9a3a0c76f8e97045a083c3f280b9008e105c01a977303aa390c0de81bf1c66381c0a694092d194c9e07b91daa3ff16ec2e0827104f652747384edf9dd2395205cced70b76170407980ed01e23a5c7038deb017251f4a138eb91ce209c4b224ecd882e3b5c121913f1d9a03cc0768e97059e381a20bc43b082d3b3699383311c6605341958ecd1dbe00d495587cf23fd4c9e121913f055a0cac76683311c6616ec2e093270f9e1edca468e97059e381c0d480cb01a237ac25984bb28fa) (ReplayFast.packedGroup 6 0x398c0588e47046e00dc72d844d04021e7c432879b0f7e012c2df85c10082023401781091c2e16ec2de847f0946397c9509643024e3bec39298e92bf21f5c6128db90b0213ea100c5bb0b7e1adc02480451cae38a42288d6b24c502c6731804b008219142dd86390b7a17042df80b11cb61134b078e4d047a229c72f82011c2e52846b4803502a6392c61284ad01e603d4046802f02122c6c72e823f0dfe184cb218a3d282228ba309c1932cf60a74728423f88b6396c72580f3184a398c22680410b7a1f5c2b1856b0266020c72b823f009252143094b1b9c9a398c35d86b70aa61c0439787d68403229c72f960f1c9a398c0588e5b0d7619142dd86390b821adc28a8e5d0e5e1c043eb947d040237742568e51032a122457048a79cc6583c72680b10d761adc2868e5d0e5e1c04a5087d7984a142a058d60f0b7617040588271040902c6726823d0b7a357472b8443009216ec2df8459082211fc6c58ddd0162145470b94a11d72054c72580b381de4752058c5bb0b7e116420893730d6e148c0fc92ac813f01dc04f8e648013145470b85bb0b7e104423f8ddd00821f5c3e187ad0fd202cc05880ef0012392ca9698e91c991f5e70b804b0c8e18e42de85cf26d238a47268d6b02be570c90b9485151504a66c584591d5a175c6ee8e4b01de16ec2df841108fe14547378e171c9a3ae40a980b30f561f0409495f71df5175e2dd85c104e2175c88641ef88fe396c731844d0b7a03cc27d88650f8204942e7814b02a638a40418e4d1ad6090ca428b1a813f001435d86b7114e07bc3eb845d013d1f5e45387d69bb7371420841ef800a07bc45386b726e6148c6c58e1503f23c046fb818b1c8937163228639020a56a24b5c5c10b7e012c046896a83df00140f788a782d24cb44534d5d89a648c2453c50d0a2a35a402086450c72229c256496b90fe00ba453c0fd02d217042df8e150096023401781d710ff1afc0dd81b7023907be00281ef0b76117435d85bd0d6e58049d2872c8faf4ddc7838e391b8a086a16dc1bb2df9027eb00933d0e5901de002807705b6027a26dc64f10fd0b6e00282db09b51e9e35d86bf0d6e019c07e937889b716f425992311aad0b6e002820f26e60414068c6b726c6148a067cded098637ca04fc5bd096648c472b84c31cc101de04f800500ee033c72b80d10b7a48c4061813f8c7e191426e40d18b7616fc72b8451082211fc2de80510082191c9b98d8b1cbe377473094b7034a06ac0d7819b1c7e38a472981171b5e35ac1b78e5d0b425a1c73540cf800a16ec2df80cf08b24dcc0828d8b082211fc0688ded1aba52da068c5bb0b7e116420885bd246204cc23f8d8b020a4dcc0618ed9027e066c0da94b72bfa158c30d95e11be9033e06180050c7e19142de80cf0c8a18fc06184db000a034416d800508ba16ec2de861e85b7030c31f8647049e091474c8e8505b60adc54d40d1818618fc32285bb0b7a056426d80d11dcd07be9bb962282b318fc32285bd019f13749184077813e030c002863f0c8a16ec2de841302b207bc03b80cf09b63bcc068caed15d6180c57740cf8b7616fc35b845926e60414208847f019e52dc0cd80d12fca148a068c161019e16ec2df8459082211fca5b819b261d033e6c581050086030c6fa844301a2378c075823b019e1e9c0ad8e268f4f362c6ec87a71bae1ee60a698de8f4f362c6ec84130c7e191428a8df12bfa14cc2708ae6819f03ac22c8d8b0082376c0678dd9033a5a243da87c10f9a39c2067cddb011608ec0758443020a010c061804d2226056c8d881090222375cb2181531bca485c1248de11bbe0adc0f080cf2a36034e3fa87b881a3362c22c80c300821e9c6ed808b01a2034c02c80cd0f6a1f043e68e711bb201348d888a7022237940a98dd681a7362c08280d3055a39e46f082bf1bd258746ed80d1011637646f985370fad1e9e6c584130d7618fc3228ee3036a37642a884e11be614dc57340d39b16030c0208ddb01a2022c06987b50f821f347388dd9009a46c40848111024a375a068c105034606746f4961d1bb101de209845d01a203a407580771b163ab46f140d18b7616fc22e841108fe104c3d387ab0f6a031403b9373020a362c7568de312d603446aec19b1db125ae15682b71906378203bc5bb0b7e117420880c30c7e191403b47a78b7616fc22e841108fe104c02180c30c7e19143d3819b296e357403bc4db1bde128c03b88fd2cf2093c122896b1d3a0adc7444e718b9e043c6eb96671db91e9e20980c30f4e39c4770808712d63b8e9b981051db13b8606184131ce21e9c2dd85bf08ba104423f8043019e1ecc3d480ad12d635766c587c10b7611742de861f274a08a41258de51bbe00dc9b48d5d1bae3b7628a8df09db301dc0eb496b8b7616fc22e84110c7e191432384db1bde128c47e8077153625acb3c4e7188ba3ab23d3c45d055a320c3d38e89056e3ab474e4d5d888252e23d3c1051f7207720f7c5bb0b7a16fc72d84591b1610446ee847f0066021c07480ad0f561e9c98580cf055a07bc6418e49056e4bbc72541ef8f82010c731844303de397428a8e170b9e38a46ae8e4d02a608f43cf4d5d8662392415f832d1ca507be22187f300865344726960f1c8e08dca978e29065a0cc472981ef1c910566209809f018618fc32284e309b6357473880051cbe)))) (q (q (ReplayFast.packedGroup 6 0x3c472d80ef2b163a720c5c0e726c6033c07780e91bfe392c0c5815923fe52147318e571c5200141fd86bb0b7616f473085510a6e361ca5084b0825700141fd960a81af14c408781a12bf5033e09580cf1bda377435d85bd0b7e10e42a6833f08aa10cc06b8dd501d6562c6f140d780a237742e085bf10fe035c06d802f00e6128a21cc6bb0c7e191435f85bd0b7e1adc0bb843926f613749458081094744fcb16412b819e37b46ee80e70d7604acbf2854c82571aec35f85bd0d6e49fc9bd40cf9bb200141f9833f1bae042c6f98537019e57ac2518dd50356130c09544a38a6e00141f9805900ba039c9c684b3083621343e98138819f14dc00283f30826377435d86bf0d6e066c09580cf1baa06dc947440dac96001219fcddd05bb058407381de85b707e49474009869e093c01d86bb0b7a16fc16880092dc648440b2854c8257016402e812a85474bd42e3418b89a6062a100c00507f639cc2f08d4483df19140dfc33f0aed062e2de85bf21d905662308eac825704ac09b414387e6106a095c7cf108e106a094c5bb0b8239fca3e8e7a81a303e420b40c584a24aba058c63f0c8e16f42e08243044e485c19581072781027e367888680ef122406240098c7e191426b95f0800b575400480770162027c068800481eb1d3c3c240d18d76143435b80f725fa1cbc31f85bb0b7e540cb1c877f03b206fc3bb4077800a01dc00480b101ea03442dd85bf1dae01dc002800901a24dcc7068e551bf218fc32285bd1baa060c6fe8e1109ba355491884b91c1103d606893730a1a39546fc80410b7616fc35b950302b210447049589025207640cd80f502b60b2c6fd40f59c1a384c2de81df00f2019c08192731c0657cc70040d19caa03442dd85bf00f6376a058c009000a16ec2df845d082202c428d8dc52c6902ce08795fa8163001403b809f001202c4059845d1d5a03d402086bb0c7e191c35f8e9702520b746418346825307640de81b918ee1e9c71d40b388ba03d42df85bb082216f428a850d0e422f4c6fc8dc51c1e188429482451db258dc0de81b91bf637f4a6b8e108163001422e85bb0b7e104400480410c8a18e407b80b1016604a42868169095a25ac0ee4129800a002405880b308ba16ec2df84110d6e161429140b381ee012c22e8ead0b7616fc20886450c8e1afc31c816103f2146c95784ad2cf6092cafc9499054502c6004809f000a11742dd80f50d761afc2de86b726e6357430f861b048a1c842a4852305b60d2a004c09f00ee001435b8dff001211740588ead01ea02cc9b981290a4503d639191f88167001404f80771bfe02c42dd800908ba16f430f8e4d1c96396c70b81530b7e16ec22e84110096010432286390b8209141258e491c8e3bec0598e5d0a1a12b4046802f0212049cb3287c48167011c72580f31c2e00d42a9844b1d2e175c98040b18b7616fc004845d0822012c02086450c72170428a851b1cba02c472d84ad089603d4046802f021204440958e29255e57dc0a88229048a093c7238e491c9600dc0f080f32a2d02c62df85bb0012146c72f81f91c7e145472e845d082211fc2de8d8b1aba47dc7568ddd0c3e395c7268e4b0bae062c11480490882055c05940098096050c22c80fb001202c4c398d8b1bba4dcc72f81f91c7e062c28a8e5d0b7a357400491ff290a398c35d86b71c9a1cbc3808b1c816302c40a180091cc64dcc35b8e170a463ae4c7495d88013116407d8d8b26e602c472386b7221a07bc70b85231d7200220f7d3730c8a07e42bb41439cc602c47238237006e396c22681430a2a39740f78e4b184a03cc100952f2b7e38a2100c0f310ca146c72f85151cba169c27d847f09125aac6ee41ef8286396c02580410b8216fc0f780f11bba023401781110b8e050c02585bf0b82010472d81ef01e23774046802f022238a428a8e5d0a36397c2d391ff01f21aec2de824d2446114472b94850a9e14cc6be41ef8162391c8ff8e4903c203e40a185151cba07e47318e5b089a08dc01b804b008217042df81ef1bba02340178109022238a40a8951683df392402385151cba398c72d844d1c8e08dc01b81ef255621c41008e4d0a36157c2d38e5e8403398c7238e49006e07bc0f0824d24461144b318e5683df145472e81571c9a09349118451290a103471f85bd0a36397c244818b15b9050e7318e5b089a385c0a18ddd01e207bc100815302aa3934c748e5c840302c472391ff1c9207840238e63046e00dc020879b0f7e0804a5e8e3e840347fc72480f9009617042df8095253e00bc71481092a2d07be72d81431bba03c470b8e63089a02c47238237009601043238639184a4434152895b03de4a7c71487b90322063c72f8e510e9e0eca0f7cddd1d4e2a320a1ce171cb6012c02085bb0b8216fc07a808d005e04240a18153029a05547268e291cba4a7c22d850d31d238fc2088e5f1c96309425195db03dd050e02585bf0b820104046802f021203d470b8e5b1cc602c472382370d6e08040798e4b23fe39240f08143055a0b4411f929f1c7e128c30981230f7a1f0c3d287e92a3607cc72b827108a235acac494648c27385c723831b1df6220c72844a3830e5b5472f423fa3fe1aec35f834e828747fc02585bf0b820104046802f01ea1aec35f95f101ba050c08e9681069d050e31f86450b7a050cbcd4201ad56) (q (ReplayFast.packedGroup 6 0xb8c44291bb1f7a1c0c2d2985e85b71cdc01d803f0082221c16d8a5104eb19cc2788f5321ce460477a8695090609d42e442db8dbe00f402086c5280a0b6c467488792be2564a02867310ff13c4932487990e21fa431089cf0eba01bc03980750c4a28b428484f1233e1f143bd4871807e01043009513146228b430394e9145121962c989ba902b53a452047fd8b2619fca2247e980ea01bc01d80410b0a1e9e25491cb0a0d188601e803f00e601d4bb187a714b2294c3f4862113b6085451b86250d8e1ff440a8a5b13521dec7fc90e906360c6484f935a902b00f402086d90b16149a310c7c50c411ff6bb187a714b21b84a748a448fd301c4037803f008201cc03a86010c1a544c97d4621aec6294c3d38a5914b61b14038806f00e601d43f4987511a61e543fe86db144a06fc31047fd94b2294c23f806f00e601d451b86250c1a2894284877b09e2467a3f4c57d14491e9ebb18041007a1b54293858513b6161c52d865d0af614942a98a250f4e5974506807100de00fc039807514a61424278978713f21634bc78675111e1b2c43d92fb112a561ca8947a7aec6010401e965d141a24fc51285910daa1e9c52d803d0082149429385530af616142d5891513b621e41d0865d31f11e9e36a87a68faf19443a147c58db21e9e2c395dc8c4313c4447461f834a067480646139ef206847af45ed87725d7484545d7a0a60c6c83d455f871262d227dd03328c64012258c6d327d5128e33682a48873036c9c896c4882f1bd42a642a38cae197c4a941d3810e03a471980ca837f06fc04181d3082e10e406d83d7003233ec21a822505465b1221cc1d3082e036c1eb814703be074220bc1bf010600640e983d70872051c20b91fd248e10cca7484052d4910e621c81bf0106128625089df0b1e278a250c5930b3227f221cc1bf01065d8c4fc8439141a16345124439837e020c0e983d7007a006402081470dfa597420b855108665a94a7444178dfa0d1411284330aa11016a7482250e4e0d1216ed43907161ff2151c2d704be0c120e9c1bf01065d8cb5096a303a625041518477007a01049c291a7123e24ac2bc893b0b1e249c0c0927b2cba0f2c8c88931127224bc3728679280a1b1430288cf2eda0b6e44293cb0a490a8e49185931255074e0df8083007a0104bb196a12d46074c23b82a3144a4e148d3859113b615e452d8a0d0afa49ecb2e81d70302291452c9191280a1b843628621146e233c4d48a47263622147ec83190e090a8ebb181bf0106074c23b803d007e0104b5096a30b3a165c4fe91c924f6472cb2e9385234e28542bd821b139a288433c81d703021b1432e83cb23221cf43108a110c0a4d44bb6947483a7074c2cf859713c5074e4fc85951449072636b98c6837f5d8c025805103a606fc0e489fa837f0144bb181d3037e25049238a0f0b1a289a0f7c04f0096192432082e083a701440ed804f009607bc68f823f07ae0b5c0e982e305b627ac0bd88fd054626c216dc23f0b3228140bd88ff13660a8e1c383bb238908fe11f89290b32249211fc59d0b3e27820f7c0510096072623b8d6c837f0144026859b24aa283a0c5c4513165056601980432c2901f603c807d2bfe4772095c3c107723122067c5170d81031e56780c70daa2b42063caad06aa1bfc36d86d915960ebc56987850c1a0e6c8b796ef228d016e3068a4e80a7014c8bf84bb22f9014e26184bd22f5002602980091c52039c60f40538012033c07380050b76170471e80531c6e03b40798dfb1c5e02348ff947d1c5a10147154053801238a4067800507f61adc0639303093e016c02940c7801238a407393630255016e8e4969c80a7083c292401185b60012004c0110012039c00283fb0d6e4d8c292401185ba002606780e7000a1aec35f85bb0b8208fc00480cf037e08fc71f810f0022008c0f740119c7e033c01d80e70b7617040c58dff01d6022c725947d02b2391c029801100a205dc22982a32bf9014e2e085bb28fa00141fd815926a238fc0c593a7007618fc2de85bf009e39e4454802f28a207245b78a6f072a394414b84a12a3900460028e5707e6398c029805b00723924a4281e100221e2442687f12d06031c108423f819e00141fd85bb0b7a170411f8e5b082e20540c5804f00a237fc0758e4b28fa05649a894851455105e00280cf047e396c981811305b50cfe002930305b70fec6b7423f81ce08fa0dfc0e7037e0b6c72d823f81da03cc6ff8e4b082e08fa16dc0cf037e57e400283fb0d6e4c0caf385bd102a062c036804f00a2290c6ff948501d63ab472541bf819e00141fd85bb0b820b6c0df818b1bfe03ac725947d02b24d44afc8e3f274e16ec0e58bb8837f191406782db004606fa16dc0cf01ce001435d86bf0b761704004ce5b01da03cc6ff8e4b011a47fc0c5947d1c92047472384050012398a0c5c03b0b8216fc70340cf819e062c19f80ef01d2380c35d86bf0d6e0b6c206433f8b8e033c07480e7067e47fc97e8dfe867f171c21c8159031657f40bb80cf01d2016402e805b01ce001419f84a31cba3924a428e5707e614cc20f85ed10960034b3044a3a3b6128cb168e148947476c12686bb060657e4be98780867f171c06780e901ce1aec35f8e29067e37ea21cc0cf01de03a407880e71cb6383474e85c723fe1aec35f833fa69a0d3a0c5c0cf0316) (ReplayFast.packedGroup 6 0x1bc01d804100e609c412a865503e20bfc51a912d1e763a9436988710bba228c4ec8483238d21e640f88790392295c0388073134e0d7c1aa910690f300c40378073060521c601f80412faa176c32696fe903f1d743c047d58912449a3d3c30929491ac601881c90f8a2612250c03f00825e421e4c66d0ca200ec01f804105425da417184af095615ec271910130e90bae018806f007600fc039866d04c60c0c15242db878a207a0e4c871006200f402081c905b623248dd82eb12ca2734c6c89c92cba275c36f89a307920f1448f926b13590bae2c282ea85b70724175857b10e200fcc3a93e10d9a263410a89988393072425082db11a221e49bf42db80de01d4438847f0a1200ec0e484f10e761d74250877b1ea601048c08483007e439c77a867305d615ec16d86510e6e00c444a86350d2a1a6c30085c52a2628c44bd82b1134512860e488710ce60bac2bd82db31b213c43288031007a0104b2e896f132a1b34c7f42db89e21944018803f0082237c46d88950f1e1a5434d83930e86180417183812a265d944bd82e712a507263ae803d00821ac43ea965d1206072446d878f2502265a0e4c9fd0dce00c44ba8871113a1a6425082db078a0722358c03112ea0bac2bd88710dbe1b14c3a88c92376607a175c8710e761d74038806f00e601d43d3847f0a12229c3bd95dd0db6189417588a9110e1ac2454c57d09e2466a453c03d0082229a3d3c03d00821e9c453c6d50a4d1e9e3d389cd007a0104290855310e257744eb86db0dbe273caa091cb1389221e3068a128f4f01bc03a804100761e9a438c99f0d9a00c44bf8681110e28649bf88c92376476440a89bd114e281c3738870914f00c44bf803d00825974935850b126a1b7c1e4488f8dce163ca224887910e00f401f804113a6267c4ac82150cda28b432b88a7111e1b7c373850b2cba281a453c031077e25fa447c6cd006225fc34096c9279226f41c082632c81207e12d881e910f00c401f897f13a6267c12a8215073647c417296cf145921e636286cd134121c62c78760902b0f14a1a47e9913a1ee625a98748d8f28b44e986d30bb9196646f88953155177601f80410cca1772310d2f70ecd170e3398696896309a41e59524894719ccabc4279807e01042584131a6823f32018c0310c4200f402087c52cba04c450586e70b86237c44a82790cb22884363895f04be2944339864f094618043018814894700ec01f86950d2e13c417184a313b11b1e13883b28cb304c43108041006200f4b2e8a0b0dce170c46f88950daa00fc51a8a512a26177433986010c9a199c34b82ed12bd09e60988621008200c401e965d14161b9c2e189a700e601c40378075037e478c4e182792a9e257a2e1c07300e201bc03a81bf0c421d843398a5084f318840208031007a597450586e7007600fc12f95ad2eca590452889d905c61934339876111be225434d84f1144104c601886d5008200f4b2e81310cb2170c32882790a4e15ec39e87430d9a0e044a2899904be199cb204659826200c436a8041007a597432b827926a64f8213cc07300e201bc03a81bf0c422344464889523764b0c13c86590ce65b4cc8d894d076a097c96c465980325b84039807100de01d40df8621140e1b9c3b283b5077609d44de42798cb21882098c031008200f4b2e807300e201bc03a81bf0c4209e409892c30cb3280cb698a3a82630104018803d2cba09e4310803f11be236c44a878f23e2267433c81311332544c3009579133d04c632f86cb26b65d5409842798cbe00c4039807100de01d40df8621202a53a4300865911be236c3c791f1133e266433986cb04f24d6a32cc6591d62267cb6989948cb328b4b698a008b8700fc0208a2d0bba199c4ac44ef808a1ee21c9c6cb26fd0b6e2c7859d12550726ab089b4826347c439f8393131102e651a860d14a100c603980750062170c31287e9039200c409886c70c421b7c038806f007a01040398075037e53a44e886052586237416d888513b21c0c36c80b88393072401881310c1a181430086210eba53a460e42eb807601047ab9185090e467a0e4c2eb0c4204c4018807100de01cc03a81bf039201cc038806f00ea06fc31081310dbe00c42e1875d0c4a53a43e28c1d14a20b6c96142eb806204c436386210dbe01c4037807300ea1f1451082eb239615ec9be88c9237606fc44e8a1885d7278c2778a152f4e18843e28a210dbe01c4037807300ea0baa277c6210f8a288436f807100de01cc03a860505d70b6c0df89ba85b71b1c01e804111ba236c442878f0e064f842a9857b0a4109d61349451061649ec11286fb2d8a46920e4c6590ce61834278953930bd04c6310875d0fd200c410d87c513ae170c037803f008201cc03a81310c4a14243bd84f125ba467a018c8710fd218843ae873700de00ec01f804100ea00c410d8a3113ae072436d85dd0ef6193433381310a1209d44ae403190e21fa4310875d00de00ec018803f008201d436f82db11ca28444e681c90db617743bd8a212bba18ec3338a190a121b142bd894f0ce653d4a0a82e305d60bbc46788c91f7a22148dd84e709de1c0c382985f13c6055c3d0859d251624aa16dc6210dbe21c43f4875d00de00ec01f804100ea21e40e486db0bba1decaee864d0cce14242bd82db13b2251c4e986c5282a19cca7a88cf1192))) (q (ReplayFast.packedGroup 6 0x11fc28181c9002a01c401e803f008201cc1588017101e00ec8708feb063245241af872306565daa01dc03b0392005c4078031055e25fc27386750f8a261432e806f00ea14f423f85030026038400a803f04f2234444a86950c02014cbb58f81067a0f6c80981ab123109e632e86cd0e7e1cf4245887080a700c401f80410c0217142ec403b80620abc4bf84e70cea1f144c2865d002a1b3403780750a7a11fc2818071007a00ec01f804100e645fc7a88ff121ca122c18c831b0e8a452c468889504f20d7a00bc031055e25fc27386750f8a261432e80150d9a01bc03a853d08fe140c00980e1007a00ec00b8019007e01040398227086625f402982ff098e130c7a88ff121ca43f4245831c898f00c4157897f09ce19d43e289850cba0054366806f00ea14f423f85030026038401e803f1f023d6c2638f89063b0c6c3a285e124c90bfe3e28031130a1974366803d007600fc7a68fed21c6122c18d87451b8223444c1889504f309e434a85c512f50ac601882af12fe139c03780750a7a11fc28181c900324f5c21982b11ae24672158c031002601bc29e80e11f690abe157890d00de00c403982b105fe01d429e847f0a06004c070801500760c74173890304f622a4785431d8cc20954037803100e60ac417f868308ce01d429e847f0a0600543e2803d007e3a7c7ef90d51d360c7418d91c72e9a228c468869b0e7e2942157c2b10f8a2564157895e921b139c48648a9807a00ec01f8f131e5a3cdc18c82b9056e26fa158c8a9056224362728a1885631f144548a510cba005436687350d0601bc03a853d08fe140c0e4801300620384039890d1c16131c9be88d111925eacc338303137a3e3c1e782b11f41243645487c514a2197400a86cd0e6a01bc03a853d08fe140c0648935121a0ae415e8915113223249bf8a18922b00c4037807306063a6a486c7c514a2197403780750a7a11fc28181c9002a01c4b6489bd07aa077c84d49038f8a294432e80150d9a1cd4341806f00ea14f423f85030392004c01880e1007600fc0208e7521c23e0479680c9091624d49be88d111925eacc3382bd137a0f5486f48a980de01d429e847f0a060724009803101c21f1401f84e7055e22a473a8e771f02032449d890307b6437a481c65305720af49498899114122a6454803100de00f4039830305d23f7a454c015006201bc039831911520c0c1749102915322a43e2803100e201bc039830306be0ba413c9137146a1c8c2e29134915300c4037804100e60c0c1749126855f139c329806f00ea14f423f8503002a00f401f80410e6a1b34157873f0e7a21c424590e106363faa438c03d007600fc789831b1e59131e01d80411f4e122c78542af89ce194c341846700de01d429e847f0a060724009803101c2005400b807311a2232442e88950d361a543008871098e382c20988990bf20abc1138f8890e3139c329803d007e0ae415982b711323a1c7678e231cea0cac18c8eae8d8f0b9cb7446b18d9a61d229ec53d0393072452987c514b600c44c3801529d6234444a90ff0ca25f5c51286010392294c3e28031130e0ba40378073060600fc02084f10f02276cc9a84a1146d14f601888711152260c375966f0f8a14f436382e3007600fc35882a111cb0f3c1d748a98d8e0ba429e4871802a1b2437f853d0d8e0b8c3e2803100e201cc17486b106aa0d7c4c2839b29d6233c46a8885106a5e4c4be86f310e2258cb63803112320ee41f54871806201c4037807300ea497c43881d50cce189483f897a8a7b1b1c17180150f8a00c452888a90a1623947a2839b06aa256429e89bd05d6274c4869799238514f600a87c514a21b34018897f007600fcb6495450c9a19742bd82a50a7a274a472c03112fe0ef4b63893491531bacc6686eb2cde1f14528803112fe1b1c00a8f4512b209e451686572d920f3c4de48a783523ffa363d6c70d8e1f14018898512760ef4009806f01ba01cc181801500e200f401f81dd1f9241c47b5907720a206ac18c8fff065a41b2363c01507361b1ca7588d5106a0fb445386eb31991b1e45386eb002a0e6c366803112fe286445496730d8e26f41de925f126922a6018806f00e60c0c00a8071007a00fcb6381dd1f920c6482846c787d228e441799050d8d229e00a803100de01cc18187c500e20d7c45388a90a15229e039807106be0054018806f06061f14453898311530d5445448a7802a53ac46491d900e601c41af803100de0c0c3e2966d114e22a63c29106914f1a2c00a87c506aa2704443c785287d00560e489a9002a5b1c4cf803112c20ba4037807306061f1401e804100ea26444cb850709d644dc3c2965d132a16348994015839226a4443891b002600c403780dd133e25841748073060601c400a81dd1ed641dc0d2902d079e0602443c03112c2246c1de806f133e0ba4039830300e207748384879875e5d92438c03b007e4d62419c3b72d91207e88c8f3b04fe4362358c0311e8a0ba44a144838ea619ac1d6405380a63e9c7d484b91f4907263e28483006201bc01f807303920c0c40f90d88393072452882e90d61120e0e48a510d620ba440f81c914a21ac4018806f007a00fc020807310f20c0c1df8fe1134e120c18d831912be0fa413c8833146a225432799350b8517760c1903e890721e440f81c914a21ac434087370062) (q (ReplayFast.packedGroup 6 0x24cc36f89f506161b7436a82b09407047c2914a018cce53ca4fec687291610ac06d83d705c209ac13389a9005e0504bc249f9963a2bc457f927b154d27de12c867305da60c48e649f5a4d62efa4f7c25b071219dc1748651281e209446898bb13d31a9c43e48b587da4c8c45a49bda87a49041228223085e1bec34397a3137a1524c45814502be11e44e484e093cf16a4bef869493c71944174926f0e85277e173972886471b3419149db8ca251ccc6c49d9806600dc176828093af023c0c0474187120eec2f388db23ce1e3c3a086a723a1274e273896493a30edcab849cf806600e4233865309ce12424e6c8c71f22214a058c4190b363eb2009c0130161272600990c8800f004c00349c5802637324e1c013253127060098dae937f004c52549bd80264f6a4dac01327ed26ce00997229363004cad049ad80264a6a4d4c0132961269e00991f29343004cb7b499f8026612a4cec01331b526660099112932f004c89449958026351a4c9c01326cd185e00986169323004c94b498d80264de24c4c01325c1261e009911a88f3004c23c498580264472237c01308dd260e0098ea292ff004c90b497d80264842017c013005d020e00980828fab25f43ea9131090e44aa3eac48b0fa925f679c8f37090a3cd24bdcf4304f643724bac36f075d25be009926092db0b7cb3b496ba8d621f24b4c14f0269218625e85a3035613e443096b089d311fc27449658cba63fa018c44b00610fde37d83f692c70e3c92b49618c9e554a0f0c04703c1027e32d809e929f193c4a742a989ce0aa24afc65f1c8517a62e085e8902f1b3440b495d870e61024adc6c53219048e0a6812290b7043442d453d81f614f20a1c43d028509d61e5827492b319cc8bb40cb81d2032a4a9c30f2f8d1e2e0db95a483c307843c5494f8ce24ae24a6c6cd2a89252e1c397c4929300e49da49478ca65e2a4a2c01308c6093c98441238216048a4a1c1ab029a042c29b800b2c4900c62d28030927f428c86581af1ef91c561d087149277477cbc449398dce596249ac6f7028e4bca498c781219524be009817f0c8211dcbe549278026601c95f41dd8096014426c81dc923f489c067475b8da21d6a48cc6f92f4524562b182fe83bb245451389fb12322974034806703ae245c2c081dc92371e0c9d94919922a246449389dc923324544fd8a2709ca247c2bf8916922b245448d891883bb012c0ee492b86e606020eec1dd1eed248e0d49008923f012c491491992322454010806d124a27a448f89f7124e10444e3806900ce075c47e96290afe3c9485a8487214d249e033801d003611c433485772f9255d4c7592090302434c8ee491f9256236c3c793e10b0223f248cc915123e249c49289930d9a24ac46d878f26fe24644e3492b8b2e0144c9392c313d6076c4b64927923e249c48a892b0b02246447b492b924e2454025892309d624644ea4927922a247c025857d09ca248e7d881dd80d2019c02881dd1841247e48a891b124a27dc4c985971eba0e044f983c13236236c47191e7106a0fb4176894b075623f450e89b09237164c486491988e24a2248ac9e5125a167c486c8a911011c6e299871a9207014402691f49157408425d9026915301a403381dc9103014402590b71ef212ec85748798b4e42da438c3390d81216e0c296488077004c028843108f200ea3e2d2d711551e6613e81891dbd1d1600996ba8e2b0e6c1cf8a7c80171edc42380cd0016106a341c3f3087a10022f1c03301e21e722ecc03301d21e3229ec4d301bd131e37d86fd0d6a04cc21b84550a3d12863779320879301ec03c862287171b8c33a84190c0e0cae2f1885b09890c761a2942d06910c6e2cb88d732350bfe36a852285d7117c6c742dd806a00cc78642b18026601c36042af8cea225442e84e727990aa6233867509890a8e1518db30afe2cb2151c57d0b062c3a13cc65504aa0b9c14141c98d9e0e2c12c82dd266e0f9444040b984b20e14bf84075844a5b141fb4073a1460f948444071806e516a037c151026d014e27884e719f1010633582a1054e0794101403f8026041c6a392f50e5500ee21882d3086a17ac26e403182aa14c40d5855b262a22ca00cc013009a4c6200bc6370c860aa200ac3bd20e1004e3e2803100de004c00c803f00e601d400a853d01c2072400b830300761804029898514a227d44ec84a100820ba451a80b912be180c0f8879914ae29047bf89c30bf203242188fb31275014e00b80530a7a27144e9803112ca194400a94eb11a22254beb84eb1399014e01d8601006214f400a84a100820a8c029895912862524a7588d1112a645c4a74053802a1b34018853d00a625fc4b48675221613ac4ba405380761804250801500a619dc366853d22160e944f384eb1421014e020803b0c021284018806f00e60c0c00a87c5007e28b47a283b30e2900ee00b8015007e00ec02989d30082256499a82151459014e01d8017002a1f1401f803d13b201044af9335042a28d2020c03100de01cc18187c505d621e201ecdbd29d500ee01880170a7a00543e2898512fe25a44b286cd0cea29ec4a182eb075e0f2200bc53d0062005c4b489ef0cee1f144fa865d002a53ac17488d1112a1a6c27889e2802f0abc018897f0cea00543e289850d9a139c00b910b1285005e01882af12fe139c03780750a7a) (ReplayFast.packedGroup 6 0x122c8cd4c1b9a9212f425c8fae92cf1de4375896692f701e418e481f903e3cbc4bd45dd8bba3cea2e4c73904b619dc2e497d69833101c0174c1788b2142260ad1eb005d0fe61fc802e9827431c0c38fda8e8b059c0828744981b097c604c5bb0cce192a601c65f1b61272602589c897fb03a44a14bf9848e0a4c1824bef889602ca06ec0230282037233ec153063219f25f2c49d020211640b085f12a3a58a4041802703fa57b249cc10108b25b0a45ac4610a0d0d3ea28830b04d20f6437b868d069e0b6417080f92cde55723d1c7350f45222618483830d9a24e2408c3b7070622d2400c6df27c5196e23d847d13510da6ab3869313990a1e9f991e92079027e12c83090cb607c4408809f2872476444483691002060c1434bd98ad615a490398a497a73dd483282b720e5281e03f812d140d2efe2c3987724992e7607c8082840f174c1034b37809a013c1a24b1b809e09140414a8983ce081253dc18f1fad2976b2e818b0941296e790908b031e3f3a52ccc6909ce315a52bc4f109ca2bba52acb0915b6139c574427f84fe17144a84a538dde4bca528c05328863432029c05319da13ac6744a4ba07e4124349904c947718f431b940a947313ac62848118cb62042518c5950b22357a516ca19172e2ec42c68ba494333e0c2cb85930b1e2e224abd07d20ae0c647e749519812254460c8a311512255c46d878f281a2f924abca3917de28b450c8c1a92a328e45f789511512255c2bf8a3b17f20dbc956495794722fbc4a8895714830dbcc46498791c21e54b2f495794722fbc4ab85870db225441da8a2d183658ec4c38bf902f62cdc60a8597144a235e27888d6947328e45168c1b181225441da8c15144a236c8f38a40948f1b7c68c4a45871a1e9a520cbe527e62a22512c597323525464a88b37151228945f78387145a306c1e383ad03b2422a51cc951166d28965128a39182e1b245f24a3992ae28e418594710b0e249a51cca2d1836306451286f10d86255c51c8a45077e2f62512c30b14822892522d45106165c1c0be817f130624ea512ca25182e1bc41858957148a30642c38927267129165128c1714732a241d0873b06160ecc75a9470944b28b460d86df147230645228bd9144a607a522ca391ee129065168c1b07820efc59b970717b128e65168c1b148a2f64a288a39078205ec59b4a39948a2f645208be506aa0e045168c1b0dbe0c2c1f58831105a22148dd9701147129165208be506aa0e045168c1b14871b7c1df9349303d29068f7863d2b0128f623d847d005d28ee2bf8a3a947349146094a2d98122f94bb18bd9147a28b460a82e905fa28c451c8bef12ae26740ec8a8920ea0e6489c4a2daec62f6451c8bef12ae267459b83bd183228b454481d907420ecc8454a2d947228b2518ca890afe28c251cd76317b2254459b8c1505d228e251ecc15243a2f641749509079e2fbc90e8bd907b62cdc51cd557151128b61e78bee92ab096c1e2836692a3255c4a886d90b0e25546018a218bd226fa4a8cc191442306c516857b0b0a2a245fc8c09074219744a887431806232446991bb0f2a597c5fe91c9137a05ec6098bef07764912516ca21183630648e5857117fa1914238847b08fa19fc5fc8a2d147260dc5f74a3992ae1d0436e86df13524ce460b4a2f8ae219049694a2198325e745f78389181228849b049559e7e2ff42c38c1518124e14275858d17f213fc8cc857f151125464a88b37145e236c3c789550e8528be4a88b370b1e1b9c4ab92c310a6651c6098bfd13fa2f624aac6e70c4e19743a08bf92a862fba4a8c3c112aa2fbc4a88be492ab1b9c2c783c10eca23744428955182e63c45f249558dce163c1e0876511c620d447087e111be2254378895517b228e41c08a2f1832305451e857b0eb6193433497d709e22fe251ec6e70b1e1d9447087950b5a13c451dd57517f128e62c783c10dce1d9447087e111c620d4378895517b24fc460a49558616478c1e59451070205b41f5943103612546373858f0eca238c41a88db23ce237c1849455070659b4b1883630c5e18cc60a83ed07d60d4c4a8816f15112546179816d12a2255451c91c917f928e644a885d09d6630417884c9098a110c9f44a3786120e0c1b14a2f87422a22510cc1514422fbc375942517b25e749c28b3717f20ef45174a21982a0a343bc8c1914425d8c5ec4a358b5a232c3a14a21876e28844f14a31a70a2fe2517c65309e2125a512c8db0f1e1b145128b3702f65edc93392a907026372512ca25181128b62c18a888c430b8c3104a2b8d82147c1fd80049433255c50c8b3714530f344d84a259432236c3c786c5144260545444a218b022a2250cc597033650dc9618bd904ea304a1bcc6eb2fa5072618481c882e70c4c0b98378942b277452a84f1144d27de0c78f1c8c33095430c44818ce6096417683bb070a1d8c4fb94a71142120213ac68904d20f2c112945104ea4b0404a82e0942701fc9fa4a118ca613c4c5f44b78cc212da506c4470801087e60683d70c9211e410f96c48f731ee4c6c4a0b8f021ca24fec22513f9281ec4e852293eb0eec2f391e928a9279e2b1821a925f093412482a0893319d427589e6812318ec320849901225b320b8c10f033a05c2434c26928a20f2c0f7892e856349ac37282b10dce2e7436f89f506161b5443442b18dca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x159cc5885110af25374392828906e6079c38685690ace099c7038dd900f25d8c1ed96772d025d6c23a803b0bae382c52c881100a5159e39090b080e302042b3400d9a5a413c67487bf0fca00340388fd083e734746cc8651258e1d0a006c127001a042c0f98ffc9c8b01dc721c50f0e9e0dc63c283af0e1a0dc435f863f251e0dbcc7743718d8238041b88b9dae3a63ba16ec5bf0c8a0b72333c6672b5d093e1278b9c886b16fc2de8645086a345a71cca9909e22a7a03bd1cb00ed345e34595351a2d36be72f8e51031a38fa05ac16b2c3e15b204dca6709e229b203bc0770136390c2dd86d5016a4d8c0ec80fd1c8e048c96940b580ee026c3908e431ae24db450081fd0e1a16eca71840b0a2a15ac2b48daf2c52020c05a89a89b5f1c849b684ff0e4a36bc7178df794ae13ea6d7c5bb1c71091e840909b07c2423a03bc09b0e42390c9b68d710a2a562c500962f048e13fc0fe85690ad637dc5ce85bb0e4a1b541388e451b5e01da724c6390c8a129cb1495e49c8f1de49994e43813615ac721870d2baa5a6a722c09b309e63ba4c4c989075d390e04d85690daa38f6b7a9385314938e63bc86d5266538de31c8647054d38ce00d81809bc741bc349908e9b9b18eca0141238c6e613203bce2f1bc601dc8478dcd062e048a717ce2f1c663c340ca8fd49c67064cba38f249c5f3c7cba38fcc83a30f540e84e2da12e3f640c78f2894af295452b84eb15ad10deb0b95de853f115421b428f851e0a7a254d4e3095138ae0af8dae9c4f05949cb409b813615ca45ed05f2a6615b204dc785117a19acafc98e70db21db43b5809b29ba388e1ed8180917b1e1445e91a68e1719b425647098e121a84385474d8db61d340174e158db65462709c2ed05d22f42708c63b2f412ff67f2915b22ca406c8b18f9b1e82110c5fe4de5aec60f6c4c14ccfb1961834667481185d220426e3c15f2c3e051c2b64db985d20e0cbb74bd38e425b7a2f0d6db2db1175e6f28c7721722f4c84090ab1eea371c6dc9065006a054c22185e11f150ace13982b303a50c562eb8fc71f960c547e64dc7a16e3dd426190aa9b6b19449328e0e92af255c82d81af265e3d9a68ecd1d1b8e36d2707c6cd10f93796024804700863e1a5fcc035007200cc7884267adb253546f2424787f600145fc8293048e03e4adc81ff05fa4f0c133868d29c61dac1704d2d9a5a3f040a78fca9c1b37b45bf4e0b993e13acc5047e38fc65c3a5dbc61d176d0b7621a8d1680ef01dc16e4a899bf62a226f1c2dd1fa12ede16f92cd0ad92ece9a8910d12a109fe00282a11bc63a4c750827f1cd117167058bb70c0e2eca0f0d0a51eea40248409037211e42e482c90ab20ca022c08783150b8a0fcc0f04e0b8c1a647a704c6b90a4d376e6ed8f7493071bdc18e411d823a260a703d5b9316248ba701c2e932813756311861b04965f6a27dd07321020f9c84744758d16137426c84750869068e27d81a31eca06a47fd4c7798ee3f426dccdb91ba91546b5f86f5101e48c42a84e018ed637f61b686c09b7303cc6dc4dfb847608cc11c8dd921b535567e8851121692a266ec8d54840b2a241028de58b821b026ecc2292b8e351a6aac235047a435a63bcfc90d263f623e1c3d9068917662ec930b295d1eb6a50824729a65b62120c04f0482020a2ebc5d7062e0c6482a42dd8f5a3f5416e8f591f823c347e58dd91fb101c63d68fc11f963f647e38d55029e113403896328f5b03b47ac407789c6378463b85cf0f861eb46fd8de521063c7403b8f6c9bf743147bd80771e5131de2718de118ee3d7a6fcc26907a60b824e3c4f109d6271a6cccd99043533a68548d5519d21e6a696c153029a4002674cd2d19d13086222840082473f447918123184240225cec04b173937de0738de10096020a6fac04f010537ce39087849be303a40788f8e9bcb113411e84ee9bc337946f04ded89e213ac5bd4de992463dd26f2c0f101da3c226f0cf2301d23dd26efd03b1efa06748084ddba01206ac85b4c77808600d478b900f20164004155815318ed248e491909a9bb301dc2268045029e08f49884123806a3db47ba8f5f1ef6054c0228123047a11349f643dd87ba07426ebc1490dee48ca6ead49529223e3a6ccc6071b31137e22c84de8d3f3dac7ff81ab20ed1a7634f86270d39185632886c5280d137e08084de886711741fa818b0c2a10ca6e6cfe31e7a3e5461090189b7b36f484c4dc58d125e8a6dec3e7211129666258a59189d36e60758f749b631274b49445180a211440414dafaa6e1daca954d8b821604e26c3d7d301c130860438c2089bf5a8426f4c1781f6305a148c291029135c63338d6f8da6175263bcc770f5535b62b685291ad722cca3485ce9ad311542a1815f0ad9357631c864509551eee25d80030f76050a05ec2950179355602380431ed1351e6a38d55047608b48794d559a8e43ac11891049a8f08bc11e823921dd351687a822d220d34b6118823d20c133a6834822f210d320e0af800698ef08f4bdc4c518a66599ca808420984b142c27884eb1a59123e050848e928751ec556838514f9187e0c281891e19068e27d81a3033e3d7a309c4c3128512e625c861f0c2512e67b28ffb035640e221fc43f0972250a610d90101552ff62618bfc983f307c6108f55090a3d2a610c4870912460a60fd1811ea6) (ReplayFast.packedGroup 6 0x4ff203ac6fb00e900fe22f803e865719ec1954dc18ce237024d9c6f9136525ee6b384e71a85229e892903f034e45022a8d071114e3daa095c3bd025507161dc98ec818307142a880c12d3e25ea060c97b273a008c2b195bf242a37643c196212d8e03022a8c1c512f600442b187170f06149cc1a83251b8e1542723d1cb252a13fa0e2c1c50ae5391626c8543039507160e2897bb06e120a039c07320f1071672281c5038202544bd85630f0525ee37a966f2fa6203c4bd80e09c8b39140b492071c8a1c5c0dc81b50ac6149c2a887829c8b158cbe887829bb31bd437787828e2f1d2438b87848077376401d4e4385d22962609d185182644b20b8c08b02e138de028802f07ea149a719c6db2a7538ae56197d9155d388e327935c99df42141f3909497ab1a643c985c28c7b16fc2de86450c7e33ba16cc6370c7a0b6217cc2e905da2f5217bc2f905ee020a51eca3d0aed387e37387a69c1b54fc34d45d78bae2542703d03b202206848654dfb81f64eb26fbd1b9218d270671989c09be7118cad7861a9be304149254d9188c64aea6a4c6d10ea925b64b690c29837306c6c88d489abb35747ed4de381da03cc7c9400da70a00323d6c6cd1bad014e80890cb03563df2006c00d00a61eb2006cde3001a532a6f1c4ff001a4f5c6f18053216208126f1c0532a0d03be0778df08907120c36c83ae8907120c1d7469f8d3e239a6ebc651220221f26ded7432e7e0644ba0496da15a130c7bb438da6625202029d385001a375c6de925b0dd61b549c3863f09fe5064360837327b207644ba896d03b213fc85d80531c160e3484c4dd7801a5c749c34dbd801a41aa6ccc2df2975361e2e290cc8e9b004436d94dd03f738540fd874c9abb064c84c4d55862200ba609c6932301263635b86bf13190476609903a811b012ca94808d02391c2e336870b0a1a12aa6a3c183030a3d0a153c66d054d34b681590170d2640a2175c2eb1285345ea3d839d17c10b363208637020a03f4166940099d361ec10d4c7785a2483260ccdbd20f12fe612493c297e707641024bb78a2e389a5cecf3b1eae1a4c7a947ad80e20b7c3d64a8980da01a42b649839fc23fe43498ff292db295c85d492b852e5cb245ec2e921a11eb600694528c3f40b47b5819d1ffd12a683390c6886b11d485d437b86f60ec216ecfef1e9e060c8234205a41e41e203bc0770a1e14346ae86c080ef0044254400d917a0b7430f87ad03b222f4286850f05ba117c3f3898300ee1a2c0068df30f0a1c34c7782052eb6161423b84351a2e4ce419b82d2840b50941b982fd0d82551c1028bb285bb1eb44c180771e7e1a2c3c2870d0daa15a4c77896d012a0b7408d892a85bb1b0490582dc9307472403b496d8d1656ea45ed1cb00ed20de52f971b14e11eb6b6380768c3f1de42c5896c8bf341bc78d818f1f91175e3018a8a839f11b433484ac8183361c0e54077839e01dc00682df018220dc95642eb870e0e841ce8bf280ef01dc0b28511240e15ca098d4e9086d02d64078de480ef01dc0e780b5039e1e1205ac58b0cd20b7c92597c880ef073c05a82eb00ee073c4b6800d176e37dc3c281311c5d0bae0e7950680ef390c00881cf001a1e1405a83ad0db2175c7008011039e1e1436c82eb00e2203c03b45d7801a5e741d64567a06e3c8c0c18d54894f18e432284a689f70f9483744af8c721914257446f8e2a2a441cb8abe859b1434a7d42279bc6425a0e7d385039d07862378c1907f1073e2b5800d03c202fc011812d0e4200340f080bf004e5ab42fc8023004a030403c972d28da59ecb8284ff0ef215ac3868725039e54dc0e584b908ea13ec1d89425044e351c2eb41cf801a078405f80232e5a51b4b3d970509fe1de42b587250766073c0a484b908ea13ea0f0c56b03c2481c0f0827f8a2215ca0f0c4ff0e1a1c9439086d5001a159c0f082cd051209fcbb18289001a0bf427d427f94ae5d8c27f82fd14b20ba413f837314a20e1c30f427f8d82551c102827e8c3f378c88b42cd83c2159c27f87250e420034c77868d059a187c123464982f226a230fc2fd09fe296452b82e918ee41bc0c78f1a859b203c9b181d91db601e46f241e18ace13fc39287210daa00345ce85730a1a15e423d863b0c8a5ab49718e2b29ee010452b84fb05fa0b3416892f103c1159e3bc800d0765047635f811c88eb37b470684e7171508de83a909307ce420a047d7632b7901debb1898280772a246fd90cf046e4412006c077001a023c16f8475007652ea23ac077011e00ec006808f05be0dc605d80930af10bae0af8dd6811f01dc2c2800d06e2023c17580770a1a1c342879629297601e407f856f2c7e1b04a6e847506e6388a23ac80f31de59bc14f921f03ce0fe21b8c077001a143c28687210e1a35c417585850af218ec32480932ca602ec03c826685d701dc28782ea862b18fc4ba877685d71de41b8403b8b161e12006c03b00ee00343c281318e965602020c1310c3e3c647e1403b80ee03d4006c0770a1e003490587212ed60cdc4074017870e0e845bb400d801a01dc3c28e4500e214342b398b100825d8c45e400da70a01dc2878e451c3e1434386856700761eb400b98ef1c565da4360958b0e4a1bfc288827105d615e40688de117f20cdc18a800c80774e1403b850f1c8a38dc09198ef05421c343608dcd0a1a)) (q (ReplayFast.packedGroup 6 0x308e300948298270e64a2747d585da1f525f9cac9161e2c2456d8481150d18162ee8604970352ac1f645678ace424a2e5c5cb2a1d292ebfb9098933f1514c0849898ca219cc6ce492b886a36b248cc57f1a71229e5bb838316c91c2e38590c690f31b5428f48718cbe3672302d0bd2186169485a45dd8bba18122b3c56721290986130802e900f26a4a384775a98e4f4a1f0c77507c60f848364775a0fa0f9c838470ba182169c85d460590f242fa2eec5a10b4642ca2b3c5a1212115161c485448acb604c68885458706332a257ca6f14ea181453840bf99fe13946794093acf602fca8e809309b912b696981470d0a3792252cd4301523042245cd4d09ca35d2242c6652e1511ce002848b090a37ba203c3d706890f4636f83bb0612628c38343c381f6141a1bdd7ff19950db65ae8baf174e3b4c5d442999a1a0eec6d6426f800a112421e8ee684830f0c4a641cda5a23eda0e3c04b00a213620d1c181034503d62c0940c81c319742be84e51469032e1dd83bf167d02661db98ba804b0094c35403b970213945c84027804e00ecac585632bf2025e3c28e648077025c01386d90132032c37a803b05fa5094bf0983280770384013803b012e032c37a8bb701321b64c1a8e090ac20a4c70a955b0ae1038604b86d90132032c01398350ac63644407868506da4b4cc19403b812e032c37a8bb701321b64c1a8e09175a009c01d84070cd212bc13784ad08e626a2065c0970ac611a204cc587012f009c2b28561012e012c04c80cb28ce0bdc1d9409781c2025c2b18785004e0264252803b09b210bc6c890cd004e158c26c842f127e33a407a950481c3025c4ba91c88133009cac580992e2226c41d740cba392025a04cc0272b16025c0cd803b0132032c06d80d1038e417ca99967f0ac61e143ba85110a2a5d64a828df7183e2b6a065c0272b16025c01d89751c89026614b946f07a20ec204bc5650ac2009c04c80cb009631dc04b938f0bb9032e04c80272b16158c3c2803b01c225d49c280ca81c30264013958b0ac61e1401d80e1300624fc86593850ae624ac23a857b0ace29b453c859314d10386013958b270a24ac2b985630f0a15942b085110a1e0384029877481c315144384099804e562c2b285610e16012c07c809901a25574c6a82f702f60ec204cc0270aca1584385804b01f2090412780972b16158c3c28099300607341bd85450a860a6417b85fd0d22308a04cc0f905a2038404c85788e171c2c0bd83ae8e17009cac597808df337f41d7462586aa2d722eed20d05ee0dea257c68d28de53ea252c169254910d6252897b09d634ba07ac5630a1a143c4de95bb1b2224fc31b85d51b0d032e49f8434814f194440387d680ef0efc06596468077009c22f93851b1d009e013803b0ac603d201dc03b00ee08648f28e6480ef009c01d850d0d6e18e42de85631be500ee013803b0a1e158c28680a7004e158c287807702d200ec0ef806707921be4360858713220eba252c4f112f5032e8fd80ca8397051c0ec40ef9fd23d240c19044816f17747f04077804e01dc01d85630a1e1434053c0a708c61292053c6f917e501de257802700ee143c31296ab014e00ec03b8625016e118c01387e7239210d2053c0a71bbd01de07780270076158c05b81cb0a2201dc8e48e07086903be013803b0ac602dc0e584630a2201dc286850f1ad203bc252cdd50c36199c1d940ef8a1e26f42a280ef086a1b04438830b114e076c721812b22e901de286850f0b16504c25289190df20ecc385898900ed129630d86651be5072e31291c909fd02de01d80270ac6267c0a38a4b0a1a159428784630b1612941d980b71cd607340e596a9075d292eb5581ca933f066c01d8463004e158c28881470aca1dd681d8fdb20224d1c6b6454181f659da0f9c47d133d04767b99007033a40d201dc03b23ca009c25785630076138c1c085530c4a13fc08e8587287a15ec0f990cc823b143428784ff287a59dc03c845f25c6544c33386370c764f0c36085412a6903be7348772814f151408e403b8eea051c3ba8563095e34b401d94f9040900ee0138511130605340cd852911661f243e785650ac235b402280350a1a143c5ce82050306292c0db80ef0076029c6094bf3a842161c1d74775804e158c07a8bf28e2f060c52546258b0a009a01dc229249200ea053c0a70f1912be2b180f5004d0306c5e8bca801722cc00587ce814f029c224919e804f1c5c01385bd0b76030410c85630c350306013800507f61c5c060845f1cca13f4257918e8a2f00141fd8775095e13fa254ca6915ea165c574411d90e224fa013c5630e2e03040ec8e47004e145c2b8863b1cc60812013ce47018207642b18717252a009c2b08bf31cde047425494bb00f20f2431286f9075e1b6ca104e6f8182076438b90bb2396295a6c5c5cf0f7a149e3e48d8a804f4a5472380c103b2158c38b93b30ac21b643a985270c6e1044013802b005a0814a1d861b048a26ca735cdf31636490238bd5d50ac603043c1871730663804c28434993520d22734c6f510e1398e28a8e270df237ca18dc3c1063525ae339896a9463165c51849df8caa277a240c6530901045608a939c9cbb1944c60422b8456522272dc3892df539560a695209b1705346c54d898e4e3622729c22b2a19392e32997b49bb319dca074dc786e6) (q (ReplayFast.packedGroup 6 0x608c30389cd1aca4e148e48d4102da194c26e8c6d19f65e1c20984e3115e2124c5544dd878a61744aa43118c0e22bc296870285ef4e1467d978700a2284c229918f05ee0c42136c26d1afe36ac215cd0d1112331a136c29904361c7c68898230df6194436289b70ce61dcc3d7887d04da233c3438477239222140ba842b191e18046da870509c60d4426e89b52ead1c7e14c821b0a5e608c511877301de332c36487a718da53a40ed89fd0c024efc38f955506a25dd463b871dab7e1492297c29904361b1432886730ee664ba1add4e925b2180412f835a86bb236c3c78817191d0a663c098230e3a03bc1d7916d22ae45a4764829906ba36146898db3199a14ac29786510f450d76c1180ef075e455c39e8ecb22da1bc43cc835d2d360eec1368cfb0266596a3d1c6cd0f451e6607786f110751c76c1187810f321bb42de80ef06ba0ebc8ab873d2d3653a40ed8dc513fa1c749df85248f331e0437680ef0e5a0ebc8ab97750e7918a66d68d0d18d2387c663442bad2a5ef4111842b134d07ee37686d32ae507ce32882db30a618a2077c0ef03e62a244ce8799311a03bc1ed87990e2e03bc0f987990db22a240ba81790b0e203c50395ab216207ec71e479981de07cc9b047738dbe367239ec7731ce91c4674185870f06120a077c0ef03e611a2077c1f31512086c0778b0f16122c3433986510e7a5fdc36286df0e224f2239ec0ef16122c3432881f304361b1458786730dbe64bc56440ef81de07cc10d8a8905be1dec3cc817b23924ab492589270af642ecc1d892b0d8a37f436f98710e7a23248dd87110bcd249e4938b9d1bed1e660f9877b01de608c3474773b01260323a6c6e70e271b946be468f875e426217bc0db05ed18ee1d587de8c2f0eecae9876685ef1a3c17b94288ad3103c30b4311876242620f9c1f3001a2c241888205840a36aa188c77920d5081637597d318d25e749c28d0d1a7a37f41db825b0b06258c66341f383e608142b493851b1e18ecc4691c90be61e0418841f38e2608142b4988d239215e49c28d8f0f021d3432281f2868b1aec1a24711876a26c22ecc5d921290d26c0d91e912a9081631d988d04090c4652a919c840b1e0431d91c9270a13fc3a680ef040a426449889ad062108169c2863b23921e04077857309fe42ecc1d8dfd0af211ecb56857b0c8a190436a83810e8623248dd82050e221be41a4474d809639fa102d7b1040a30746d68c15258518ee3898773120a1b542b4856b02f64f640bc93850b0e1d345e9870d1c4e18ec5f947738e262c3c5848673161a2c3c57b86e702da05ec564899f30861d046f9857b23951c4e38993d902f603bc38983af14951d3606c8a1713251c4e0bd85690daa15ac5e9870d0e261e0438bc3ad1d051c4e3c080ef2bf23a0c3a78bb70e26634c0bc91cb0c7627944ff8599144d1c4e14e82c71c7918ee3a68e3c8be747246f945d994f63c9a188cdf30e3e0e54136cd011cf2344a0f5c26d062207aa1b8ca5112f60b6c52c4349ae220d140f940ef81de541a166d38529760dc2077c2cd07b603bc38987250ee60b3607787272b1647949b180f729f20d241da81b905990d269b18067136203bc39387252b1647949ec83af2fee455c8b3916f22321a4c14c43458d7e264c94740efaa0e4d8c033807901de06f40dc95e303e71bc42bc81f326710c7602185d8859b47242bc8573311a18ec320847b0a2214343c096ad1ade5ec460d96510e2e3582077d1e501dd05de31f817709c10a7e185948681df4d8c07b80ef30aa0b7c03c91c91db60c74add40efa6c60b7c077800d101e5d8cc778967161235846d08dab18d20b341d085b51bfa34f42c1944911925e74c338d0c81df4d8c1a480ef1db60b7c03389831c8a0d143cc85f3053d03be1a4936300ce26c4a7c958b01de62341d740efb11a15cc956851101dd0d269b182df0e1a1e047428edb1d0e1d3c0bc96f506913a1e74187809d0b62343c04e838b0e62e273fc0511836279273cc59919f139de2bc865b251d30566d68d7f0b3235823ccc17902ea26fc2868c1481df1e6452a983b14a202dc077839507ca451a73acc6f076e344a6c3c5871b0d2e7673a857693071bc499f471793061c5c5ce431d8d0e0c7273ac63b0c8211c4b994e73a0620684801419f833e42820d3c1a7206606b47fd4b379ede069481847e38fc613fa1a4cb37069139c6117823921e11e663cc914c9cdf443c8a983e5228939ae01a80331e1d28ae35b86bf145507fe12481fe8fc71f8cc0094ee9bdb01fc74148a7914e0e241cd8b549a1f5ce4687403b9bda00ea734c5bb3289398e497835e89f713ec860497f981a097cae447999ea644dc7f991670f32412242dc6b70d761cba3ccc85b28ae1e62169c97f05a51486290845927f5391e26b960309b1391618694869c87117458d4e15a4d20bfc3bf4e09a22a3e7415b90f89bfb1944a0d44fba196169485d41a78342069c80243e187c2422c27d907a8fb31c3c38c815d2d5d05c60b887d92d1137ce5878af70b322ba26f7c52b0f45379608989c09bab28646c28bb10b36359a6cec6e31b0936461518d42833f40e40cf900c9b0f46dc2bb4d5d9aba431a46cc6b511b135b6238847709fd35a63478c0c9a5f080c15046598cb2646a696c101297533a603d98d6891710d4245431d8de20c7263bc2250689) (ReplayFast.packedGroup 6 0x46622bad5f90af615fc4d782f5a8e20c344df40f38b1e0e6437395f904e21b4418483bb0f4e58c4abf8765105a21dc46d83ed07d6479c11c835106a651542ba85ad0b561554079858f0dce1b4479f8587100e139446b89ed13e20bd22bac3bb0dce163c3b288db23ce51540b68309073255fc41683eb06a258c42bd857f0aea201e0b6857708f611f44ce89d5100d26764ce8f970cb2154c44d499d938e201a46bc58f11ae63624c9c58d10a623843ca85ad2cbe382c6514987a326465a4c1c9831a5213c46ac498389d651724bdc5530a3e0bfc9df95bf231214cc812446b9122217420c8da3098a132c235968a92f3261c42941cd878a0734c5d497789ca629a4aac3af0f0245b2498c4670ca618d23f4c6df0d8a1fa21d4cce307522f9a493c78323c122f61728c04913718049e9485f87660bf45ef911890ab19d430397a8909f0e84a2c480d85ca095414147ad874263da3d1c3bf25611e661cc8ce68ee718043a6c6892f611cf61cc98fc8e5b195417684a32e7a1804c98471fb1c25f5a38ecf5522d6063c7fa46999a3a5cd2337c25b076e22f2321c6c50e0518a634386ed1bb117fe37d85fe8873082420984388bff37144fe45458dbe606a191d1d9076e18c4c3342218d1208842ff40ef8c0262c204fc09f2d8e027cbce80bd15d22bdc04f8b0906462c1c37483db01de0d7410d988f0c0e224445f8d1915690d763bc941881df02f45848b0d0ca20c8c5838ac915d22bdc2a280ef0436623ca4f966a81df027c37580bd01de5f4c36a8b0d0ca22a7c1ae8ab48c170edc4f745f390925cf2248c6c92af902f605e809f081f48dc9694323b222027a05ec09f2f3a02f2190ca03064102f6077809f017a4d82102cdc118cd02f610280bd0cde4b4a102c57b145d02f61bc8565017a323c6638ccb185e04861db89e2817b0ebc1bc86d50dd64e142b296c7017a13fc1028bf72fda0bf4207910f06ba296205ec3af06f21bfc9c2856507b65b1c96a91a9322a203c27f86430c7e05e4b98947103da0c1c10280bd12ee25cc6368c6714b20c8c3668db51bae457c090860b0c120bcc97f40bd8aca0ebc17480bd081f344452887ac817b36e41db80bd29fa417c9038a5a813f18a4207809f15922ad41848b0f161219cc3148af70dce03bc0cd83bb13ea5ff434c957f02da1e9cb1888db109e479ca728a370c661b6479f8587255a17cc574851f15b629541fd885f03a61242388d36d16090d261e283488c934b44471981a8c531924be086288e0b1af4396464982f618a604f8b0d156a2c3c57b88891591185668188551019103e0bd840e8a5f1b642c3851e881f161c954889a813f027c20784dd82f6161c5df92bf178a1e0a207c40f09ba3dc404f44dd881e303c3c083b305fa5fb488c448587421f5a215d169203a14c48b6440fa4a2027a1aed6bd2f764d72195c6ed0d120abe32982ae83e71064195409fa70a027c0f98f3f0db203bc2c3851f277e34046768d1319f219fc6868a510ca6332442989b911be225425b97d731562fb461e86010cd61a24bd887832499027e04f871103e5027e1c381f306ba36b437880ef199a103c637809f1b0a369c37480d9144e1bc436c80ef1e7e161c13693391ace13fc43c82ff1a8624ac187841908ce04ccadf9187203e4e74298872f0c020caa04fcccd144e1bc436c80ef202a53a41bd89fd1b3e18041fb809f1821103e36c966d05d25af44128351112a1cbc30097e313be1a74329864f1822138c6a18d9f2aea162c10a840f27610d7637881f30db203bc1ae872d177e161c90a82fe86bb0d740f986f10db203bc1bd874d07761b6479f858730e2385451586c10bce489c9158307061a236c03495d114790dee1eb86f129d2076c6e2872313fa31dc9df871c86bb07cc077835c86e3161c95f947086bb1bc436c835d1afe317c65b96bd0f4e0d443a681fb0e5e35ec3008e2286bb1cf437886e70c521a6446f88db112a479c1ae8371198a30bcc5d894f060e551c66143718dce1b643d3897918ce57e479f826d14b2315c6648c4e86bb1b9c34c88db23ce1bc42de835d185e4f1cc5d435d8d32236c8f3830909da0d92136d2ad0b0a4fe432486c0841b08246d141f383e60834136435b85d20a66303861484db0f5c6d98dad0ca2344c1da8c6f2d923332106c1f3076a08346868d011a2219cc373835d0bcd0836c1181f3076a08346d58d830dce1a6446d91e707ae0dea106c20d085635fa106c39503e60ed432882db07ae317caac86e7329e23220f9c299043609b46c28d131b6636b43628651072a1cfc4688891112a07cc6d38607311e5e5cb9e8d6704120b8cc1290ff18dd07ce1368db31a260e5414c8dad03e608341b88db304361b14328873f119e22144688d670cea33343448895263e1dcc37d81db25b253141ad9563055e4efc12f8d9f090a350a106c1f304da36cc689829904361b143b9877b01de0dc41068ccc86e3289c4fe420d9b5a19446c29385125613fc77a8def232d07ce1368db31a260e5414c821b0d8a36b4328877b18de19dc12d81f302da4724956820d1ace0dc46c88d431dea448a136c29904361dcc13684dd1b56343460e86c50cf264bc6fe8657264a366a26ec26d0532086c26e8d111372181c52743118ca21b14339887d288a23444678891110a0c4226ec26d0532086c2978d831b4a)))) (q (q (ReplayFast.packedGroup 6 0x1da35ac5a50849189e35a854c8bbb49ac0e1457582a63f4a295d26b075d137638a8be88087011c0218f84895b27dc7e5448b85723e120f3d5f903cd0dc6245892a83870e641b840b588ee469cb5f91c9038602d2240c6070c1a31c2235d8932f2910d6adf85110a99109622587a0881f169484743f7870e345a1c8c2f7193d087eb2e9231094102d65298784814301dcb6383db028e5f8405a80a1301502d60a386f500f215342568725249102860a38119095a59c4392873280ef01dc83580a100ee02d41c0979d1d060dc20f3c2630cd6048c6e6864a816b027c0508077043e02d49c291a71e7e35b417b8179017e00342bf8ca2816b087c0f3874f00ee1de408c9671016a06d42b941e780ee027c050839107ee0e4403b821f0ef2027c050967103ce0f6cb63976305ee53f47374391aaea087a05ac3db0169087e03b821f2f3a0eba10fc07726c24e1404f80a100ee087c1c883f7ad8e13fc17b908e87231bacbe981b903ce6164a7e81b72cde63bc17b812322a6443c7cd8e13057230c210fc0770142027c9c286eb239213fc17b8ebf211e410410f8fe5030e060c8b08f41012215e21bdd5b51f190bde705942285bb335c28541998332410a050d3850141087e0b0969a8333351c7f340a180ee103c050417981c2177405f40e189c618143a790950b4a424205fd0b50e9e423a050c09f073201dc050979d075e03cc05f858101c102fe05f8d071b26204463140f3a9fe0de43c240bf89fe02fc8b1858d01e633fa05fc0bf12ee03ce6b9881118b5038603b979d075e028404f84ff0732503446788c911a647643ca80e11306459c84785b10f0a154c1bc94fd1d7e1bac99c86d506f20f6cc8a830d101e39bc90a8f3330b23b6cb9087230a4a5a5c5fe40e1910a13fc8e080e1184a1e148b340e18d9a1cd4bce84ff0dd60de40bc8a5101e659b42c680e1147105e675f8ebd0b624ce4183916302eb14ac45840f394a259b46258c5881435b1c03bd38501e6027c03b80a119ce0e846608ca902f203cc04f80770142339c1d085811952512446491d9033232641d789ab08ee47240b681752f0630d42ff821f25166314212837a833303cc04f80770142330467383a12a86339c654817b239205e665a858d01c1028603b80a1141e28a4079809f00ee02846cb8581281a23248ec8399075e3424b368c65270a0e446af93851a7613943c084ff22cd028693580f3013e05e42c682dd0b02503446987dd073201dc1d782f7270a47240b6819901420e443c0885f213253f40db8edb024610ac8f295ba87235e1c67d845306f71e048c7909885ef0e649c287811aea13fc21a916682f303cca2f80f302f10b7603b80f3013e0b742c68d7900ee03cc1cc95611a4e0bdc64488111ba10bde1eb956101e61e0417b42dd80ee03cc04f93851aa215fc0bc95611af213942d6887b10424adc9288c2682f30e644aa407780ee027c1bd817b239205e42c9858f195505e6079809f270a0dec0bd91c900ee05e465f8c9d19560e84070417982f6472416e83a10b02276c0bc42dd994e0b74659437ba70a01dc079809f06e20dec2c9858f195632fc64e82f5191a11dc8e4865d077605b416d8e5b072230b465c8d6917c50dee079807706e24e1404f837b197e327464680e13086609c655437b86e20dec2c089db1926160437383bb0e824a7431388db0f1e55321bdcca70afe235c66f4371870e0e8464b407781e60dc41d992a700ed0dc6928807685eb160448c42dd8afe25e203bc0f3075e0e640cd878121320b749c291c902ea06e4c2c81b71db656c48ab8f431f3e407403b8fe685bb03cc1d78399013e1e049c284ff22ce260c2c7916c81e703cc04f426d80ce38ea0f0c355148503ce26e80f282f3264c65740f381e64e140bc8cc11b2a342469d83991022319413684772f0e33ecc408453075a54740f08c0684db33046ca881118ca34ec278857f141e13fc6af8615180e097c2c390b50ae21904c4689bf03723ccc8eb4179a70a03cc0bc8cbb191a32743398387077615fc240865309e251e424b8be30b2630b433595f904be5de46554179a70a03cc1cc81791a0a33ac2bf865309e20b7461d826d19ee164cb2f861510ee2fac8dd83f719b909b623b9881075a09b216ec3bf092d09b623b8ceb2f0e33ecc4084532a3a2fac0f0d18f235d05e69c280f3077605e40f08f3f130635642c9867f28f107861dd867310220784a3c8593234e3cfc2c38d6d18aa0f5c8b841e794264cb20f0c4e3130613c4bc38c4c82f30c241cc938501e615ec2bf89cb1a6a3cfc0bc86731a521e0c2c9861702da15dc32d837081e703cc2c3817989061d5a079c0f30e2e1e0c0f08c99070e05e416e8ca882f357e42c489ab0da205e20f0c66b24ea078479f958109fe264c1c081e71c1632ba0f0c58f0dce1b440cd857b0afe1d6c651898f1316322c79f83810ce64fc4c6c83bb1936382c61588df11c63e5c41a85530aaa15641f682f305e20dec3c68ca1261611aa0bcd2ad02f205d40f040f3a70a03ca0f0c6f128e209b41868e271c6e078216ec57f05b903ce07983990e2e1e0c17a82dd8f063cfc27f848b03cf161c79f95f90da225ec4c390b50e1a562ca7c8e2726c615c499c8e1105ba019c23d81e7134d0bd62bd857f13ba57e417a40f38e2e1e0c2c780f30aea3cfc2c384ff14a2) (q (ReplayFast.packedGroup 6 0xd36002834c8c97001499c4647800a48aa322c005243518fe002864a8c7b001436046398ca262aa2f9c0052b09172e13a83748b8f0e849db84848b830e84a2c84850a1516fe3b092c30dce2bea2dec6510cba2b7a2ddc7610d4261d22bac3390a2f203cb5f846a8a0300146e344f3835a400a277c4ef14d663ec57344ef8b3a214c53444ab87425cea206c8eb0a5a10320abc6c530ea233c44288d1112a1944475895b1b825cf4bc98047045a13cc0ab44a78dc2181c2f9993688e70cb440744258ce651ac3eb440d8dc20f1a0abc1570849038eadf80e31bbd0ff6002933a87ef00140b1939687a348d41ba43c78ce261820d3d08f034e38b21a2ca63073629da1a0c0050ee9069e34985f8833f069c0cf433f8dbe649218ac689181107160e2828787762992137c0050681099e002947484330014ac84201800a50820e6c6b90e09063e04b8ac482ef1a040e6408f8912023a03ac3d700e905ae1c49842827f0e0c1e8412187ee250a008c677002104060ab857481b31b545ec409787120482047c0f110c101d612f8074807f11046284013846a19f2008c3b7248500261e38286800b5754002800900ce4bf49824005801200144aa8051009e013435d85bd175a2a2471a9485140900262c38009012e0016008826d0009004600280098d6e0d140ec4005800a56fc00880130b8d001600283fb0022004ca5080091c3604fc01f8721011e16ec9a88ab6807f004495e8013827e1c947324011827e399439291bf00130024008813f08be472c28b4011801200141fd84a7027e158c04780131cbe004423995f90f02003456f40118022002400283fb1c91004600480108027004c00486bb0d6e1cac0089215257d002609f851100261aec35b80090e561d3caf583150d761adc004801323da1caa009c13f0e423992004c13f011e1aec2dd85bd0b7e1adc392816b0e4e040401f80d908be004c2b18e7b192209bc00493030e4e040439286470c720a9400283fb0b7625da06cc03f027e1c9c0808725011e00141fd86450b7618e42de85c10b7e158c0c78c9101b22c445898e8d04325c848ff98eb29c212ac6958ef681b300149948e7c807f04fc39385bd0b7e03642b18c9104de117c080816b002639ec392808f0d7616ec35b8177001300fc026890b120e00249c9820109de38920bbc13f0e4e03640bb8101000a0fec32385bb0c720cfa0c7c72702021c94047818e82ef1adcb1540d98b7a16fc09f856319221c9c3928101011e00141fd85bb02ee220c06c8e8d26be2c420c7c00507f616ec9af8b0482ef04fc3938725011e00141fd85bb04324d44589413f881a57ac4cb898f10b504a658b83891595040600283fb0d7616ec35b824904cd036635d804f23fe0cc44c6408f80ee076409f80d90b9605dc06c813f0a2236bc7df890301b205dc09f808f0a2236bc08094bb08fe3b540048fbf009e00142de85bf192239943928721123204a40c74177827e03640bb85ca867f0a945d942338f361fbc3414177827e036404785630b7a16fc6488005020205dc7df8ed5242a63aca5d9209009e002448c847f0466063e4a48e5682ef03641fe813e81b3023c06c818f067e261a06cc01101b21d3c31c924c81b304fc2b1808f0c8a1adc06c83450096019c0bb85850a01036631e8e61269e16f42df813f0ac6324431f8645062a1afc06c43158d760c5235fca1909c2012c4c583ae8c7b04fc047845f0fcd0ff628892be811f04fc04785cb07fa023e03b813f0ac604fc35d863f0c7a023c0c78ecd269e398450c80d9270e1ddc3a78974811f04fc31e899d0e4a57ac76a899f01b2023c03c82cc811f1afc35d85bd0b82023a4cfca191cc1267609f863f270e036431e8a191e09172e28895cc87fb04fc32296131b6d04fe09f81f980ee076209fc40d0b7616f4af581f9132e216c09f93850b9504fe35d9627027e0ff42a480bd2dfa38d46a98d571bfd265e20692152bd5263e7dc9206846708cc4c749938b1e164c4f0498f9c323a3a4c5c6450b8216fc0bf8996930f394471f81851c2d08ce119822d1ccd25ee03680670a1125e608b89d692ef4d7c66a895092ab01b403592b2923339340a78e2886f72ec41dd8b6c807700ec1bd48b1a8d2395242fce711a891c7636f909c8e2f5c94837420382460a846e6821d040517768178f6d033a40020c7cddd1ca2063c70b452b8a5615fc2c08b848a572dfc2c18bae88eb114c23a40e5a13222c47ed40e381ca638c0714475893e57021bdc47517550286013800c80ef01dc40580a0856b06d42a64195856a0dea050c1952ce202849ec89188867597421984a0832b02849ec819483331bbc3689364832b066448c958b0e2d064e38e85dd032a064c78a418d8a56217c0c681931f8917767a181911fcd14ae8218fe7030e45aa0ccc52b0bba24640509147223206640dc83e522ad06660508ecb00ee051c37e854d29f205a448f8198923314ac48c492ba60621da48cc5dd01424262458c185207521de84c8f2b031e3f6a42fcff5209606148b547bba26e44bc7c9912d0f7640fa0c5c54f0316147a403c6270a4512b6adf8a52891712b483d42b5856a122a399d0f722120adc7cc440fa122103c84a40a180ee1ccc2b8847d0c8a5bd405087810f06240c36889c48e6701dc39985630e2d1d5e1cc98208e6702846f54717a3fa) (ReplayFast.packedGroup 6 0xfcc0418df50b8e43c416b82bf12e125a629f9017033625a208cc11920f1106e2888fe0830f40fc7f08187016e1f9c89e43f39fc210ec22f845908a644ec896912f02aa0fcc261852d083621144c1c7bf00ee049229fc8f11f26056c0ec81df2b7e3f840da903f2282066c07380fd020a3cec05b9137097a14fcb5a9493227a44b43da850d0f8244ec0aa94bc91e3056c478497f8542048c6e6897e825b04440ad812c819b3884066497d88c22c6a244c47f091225f2437c7ab10de156a155c19129860aaa4bed8591e7521b62e78fe0900f0434436407f80fe1f9c89e83ff02b6047c2bd90170aa645042d08531100e027c5cc494b84a225f2455c8ab1ec124d612a82e71bb122c61ce83970e2a2afa409c3290a991f6e1de979e8bb722c445945c7809a4dba2d5c3412b7e10ca2c4d5470da6176cae28bf92f5d13863bc9803065e066226bc4e1182e135a1c6c3b7071a02622b3c4c910ba648227ac6ef0c790c863388298827f04fc2a983090706603c40986c906aa0c82212c6c50dbe605a17ac25901c352acbb3401581c234ec00a97631899038656c807715b234c45be83c101c22fd41ce8d35036728948de976681c3159c69b81d905ea15ec5be83c11a622b6469a8a2511b61e3c2428d39036633aca2680e107323272070c57b1a622df42cb83c1144a23843ca85ab0aa6038418d41b387822894471883511c21f8446d87db23ce0c6c27584f50b2e0e1c0b7895d129626dc1f581b3032e0bc40a9831c85eb2df41e08ad91a620bd43688d35144a236c47191e7106a10945fa87df193a0eac50e8cea884b0e74bb342f596fa0f04698859715b234e417a83a1084a34d22b3cd3115b2159c69d858916fa165c1e0880111c620d4a3b8c9c8acf24d42b38ad91a620bd42e386d907020e743ef8bf4926b260c2b3c58916fa24d437f8785002a1d3c62683d90acd260e69891cb130613fc85a858903b1171e6988ad90af60bd48e586d91a5234d44c184ff001a19d428f83fb09b634cc9d9858903b205e216dcf312145005600a85c705b634e200ac9cd002a16245be83cf0acd00564e68d371a6a19dc1748d310702005469c87850d8a375ca208982802b327456c81f90029273669a8ceb05d216245be955715b1005669a85c71a6e5f646758d3505d20ab41e797eb05fa162400a8b7c8b8f1de449a42db9a6a0ab439d82db1a625e745be8ad90e760bd42e342db99d634e416d8d33189a195c1db96c919390b6e69c8c4d19d60b6c69b89cd252232724e6c9cd18990b6e62682db139b0ba469a42db939a0e2416d83512ce632724e6c3890c0234d487f88a31397479c3c789e901310b6e36993d3139634ec16d86511a69272e0068d34926b34c41468d348b1301dc56c45678336162464e85671a6a24d44e58ceb139a1a2c3468d29189a03246dc920d1f312736c778566939732742b389351a6a1624bc68bf505da5cac8844935872e0e6c1c18bf51a7233ac48ac7792899159e2c4819b193a2b641cc8567211516261dc83bd19d6478c62645679a6e32741aa97532285105e377864a871f2a5caa4838f15520e2420b88c910fa2a9220bca97071e2aa41c481cf15560eec54f91bb23b249142fd8aa30b1e164c54e89bd15350e3e54a8a9707060c240e78aab153e23b436c8587071e2a7437e85e9239618f454d830f0b2619fc51e816d0c2d0e3e54b83830612073c55583bb153e23b4373858f2afe1d9445b88db2382479c5539455110605b4187830d14790dd637785631d1624520e7ca97039e2aa41c486f7153e55249c28a99152a19749bf830911a221741ba816d277a0ed41dc880f2cde60bc5308aa3153624d445d8a9c86eb4e1454c8375039e2aa454f9549322a472453098c315350dd654f8553071e2a742ab8aa7039e0dd437b83af15522a943288a970712192c18386d5139a552447693851cee38e40b69163277a633427f438f839e47f45548a97152a0e3c1848a61153e0dd4aa483af03b20ee42b390950af616549dd98271535073e0e78a9d0b12105cadf858724d1162655280271d05073e0e78d6d234d073e4e689cb154a14a40068a9f0ef22a9c2ab919509d638e454d8589039e1a2cb6386932b75273654f858d0b225fa24e5caa5051a2a7a4e2cde50a4526de1f6882f105a479c8dd9496936b56ac2b94481873e4f54176926e84cb0994a088c790c1a31ea132cc75090231ca130c26504c126c67eb8f59034a3f0a4d7c079275926ae5a982e91791269eb56915c8487090cb8c46e98dd2381a4cfc38905b509ce1398634933b18045c68b9b0b89265e97b89a2931f3c7cb96906e925724ac07246e9a75a014a0f9c6e903e52636bad984893171d9c4d18a750b3e2bc24c3c467104255924bbcdfb00a5256eadf92e489e7296c27985d8923f49ac5624005800a247a3f1c0050fc51f6600287d892ab00145e246f9800a1be24a4c00530090a3e002828e928700147004291800a0a42048c005012124ee0029344923300149f34907800a531a475c0051275033e00280ce91070014a384861800a271242dc00532911f5e00292388eeb0014946472b800a484a393c00530011c1600295268d830014bbc46a9800a1aa228ec0050a391afe002969a8d770014b4246b9800a5372197c005065d1ade00291de8d270014a944683800a4e7a33ec0052a61))) (q (ReplayFast.packedGroup 6 0x23240fe8ce30b0e138455e807724d907a655e807716c60dac0f488c903fa338c2c381871e7e07645b88cb083d32af41b5807703d2086c469938503fa338c2c38f3f03b20bdc27f90b486d7086c2bf9385194907a68ec8abd04364e14652807716c61f743ca81e9188232c479f847723921a2c671816d0c7e0e848d6825317ce5fbc3228c9482df2af4270816e83fb2af41b593e119a61b6c39d81e9134a086c9c28ca50cba5124aa683810752325452489ad04c605fc0be9731130a00bc0fe821d081617841fc85eb08ae199a1b5c581043505be03b8b63237647642638c9502de0daa270cabd00ee4962263cb63286e4b0c619827519b112962a58627312a147a248d1e701711226537883714c50c6e278831a88d729d41aa8a62887f0254ba443f385fa000a1bdc6d109c10b2e16593d886db0d44b5e42cb9d060b2c3a4874f013e241451043118dfa18f2165c74f030e1de45848749161e03641e082cb0622646c46f885d112a2bdc8d38b090c8211dc2388ae915b62954329977b0552332430084132f622c1a188c673120a13d432d8307070215dcaf4816d0c2e2b22165c59f23962ba2148c56b052109ce25c95bf136108569eb931d08d5061e06c86d90b0e09cc94298e703b20e044cd82cb270a15c42b9821508ee11f44e08553003a1ae4188818730663662188c6dd04360c441aa8707110a208c4188a1d07d60f046894311999a32b426388610df6167c8578cb708323312165c0d904e6161cc7386d904362ad456483b905962c3c36f813e859709cc2c398e7250a2c24050821484e7161c2b88e830c820b2c1398b09014232f410a427385962a1c06c938515b619842c3857108ee2ba4741838108ca60e42b9821b161e1cdc2cf89bb0cfe237c46d88e323ce20d455a985715920dbc1e083551da20fa41398f4685973a0c1d682cb1d06161c2b884770ae61b6410083110dfa3752188c0d90b0e15cc741836f059607649c298391e4e42841e084a4859703642c385710c824e14c1c8cbd030f07642c3857108ee15cc36c8215306659f416f89b526ea36f209dc5630019038696d873e81b3061c5c580d90616038459a8bab14da220c9c2821b16fe00ec1658baf02761b144e98dc107e62d1a165c3ab1d05061e06c973717620b2c5cc86e717560c2c536847711064e148d3821b0a562ebc1d08a4f06221c743008186859703644de85f310b646441b6821a81b32eac1658bb10ce60dec5368b6d070e24b406c8baf02761944212874104361a8435686dd0daa4ef40b68e7681b30b2c0708b350cd6106c10d924d0b0e4e144c6988d042a27043868e6901b1106e37f846885972eac5b682cb001a5d8c5a38a6d042a2ebc09d809685975d8c5a382cb04361b544f3841714a612b42ba42cb88362eaa10ac6d90b0e2714c4640e1842a2db45d580e12ec60b2c5a3821b08375f645ae40e1842a2db412c8a6d073a2eac5d8837b0ce60382165c21514da0e745d582ed04e20764bb182fd05960ec483742cb8ef24e1c1d686371a9108565d582ed04e2085416582fd00061e0c4aa878085970b2c1f9c27517510b2e10a82711ee22ec4165895504350b2e3728bab0ce61954176860705950856bf983cf175609c415682fd0cee08545d7865505da203c5d480030ef2086c30386e105972eac5ae8625092108565d582ed04e21cec1358b4705fa000c3c286eb17561cec536839d0caa04ec24288d10ffe225413c90ff310e07b45bf8215174e180c5d48685101e0ed449a426b8d1a4a8c1e998ef0f09061e5a394e9175105c6185864a82774e142954119877645e205bc6fd25b208940ed86892ac609ac21689b313520514a2540ad813e29b203fc06700da14240ee4003a0f2076400190788063066c165400380064502007c077071d000e29f90170232066c018913b02d201fc81f810f00063e4c02580f71392001c0419137225e116c29b912d0ba221343e9813c800701fc81f8031227605a429f90170232000c2948537225e014422a80072a3e039c082809f226e168c2c6913d02e2144405b4003818601fc018913b0336000c22f845b08aa1eea001c53f202e01fc81f8031227605a408c819b0006020ca8f91e501ce3cec89b84bd2926003c3da913d0f9a22cc20d400380fe14fc80b903f021e066c0288067225e130c00187cf12d24bf488340038f6e211cb58800302863cec89b95d7225901fe018913b02d214fc80b8119036e3e4c03f9137097a02b47f08511227a145424485a3225a027c22285290ac2023cb3a8f3b225e0144b3c40ad836e3e4c03f9137097a378c018913b0a7e405c08c819b029a042c21f912f00a21154a8f8f3b291e5ac203fc1b9224a06dc7c98031227605a429f90170232041422f80071bea020c89790f105ae14dc15f924712e100c629f9017033614c40c3903f036e3e4c09d81611fc222cc01887cb0f9e44dc3d487b7015a01fc79d40ad8336021c07496b1096652cc23f8077015904eea81826d030e40fc29f90170a620544022811907e604ec0ef9679041e039c79d913700661ad20c3c53f202e14c40cd85c7226e14fc80b810f00de1f2c3df816d2a06083c0c3886c8b8f14c42d28bee8277018c29f90170a6205440cd83f302761f4c439820f29e2156a1f9c1b9224a06dc7c9853f202e14c42a981191fc2042c0189137020a) (q (ReplayFast.packedGroup 6 0x4a0c8ec804bb04e5e0a010c077003e5cdc37b966f002e0ed4bb1865100422cfc3c280d92a9a234446a8895106a0fac1a8804a809b11dc1c6825326960d9a025c0d92ec61b5409d93d30c0228449c28b4080435cdc37b966f076a1a2c17480990a562db200fd76300ee2e545a1867700422e3c00f8b9301b21604242809707420ba446a8b6b014e20d49d786010c060fc40508b8d06a21b4c9e94021aec62d0c37b880f0d0a0f3c3058b6a803f19dc1d0835a803b195449a401b8096014405884d900fe04740df8d1f00fe047405e801b1a3e00742c681df001a013200ecd1f00fe047403b8928803701fc68f801b0096014405884d9141e0f5468f804b00a202c426c89e104da220200dc04b00a202c426c806713f601fc025805101621364010801f00360074591806b1a3e0f540278d1f0096014405884d902d5013e68f804b00a202c426c8069009e01b42b687210e1a17f41368bbd13d501ae0d1804b00a202c426c8d1f00fe047405e83d5233a4c5c4e34067838e012c02880b109b2347c03f811d00d2019c035806d126e250411f885311c202f40ee8795009a15ec2a998888347347c03f811d034602f20dfc0771249068e0e381a282d709b41ed404d81620144025804d09d605ac45541a3837e012c02880b109b201fc0d18924837f077c68f807f023a01a4033806b00da01dc48e8929127a250436681bf0f71077e08e807f00ee24da0e3c077023906fe03f811d0b0606fa05dc92b1ab901fe03f81c701634e144bd407f80a2013403f854b033601a4033801d0036012c0eb84b9030202c4033806d0a0e01a40cd81d700a2013403f854b07b502c60ef80b080ff4e1403f40b183360f7203fc07f00d2019c2a3407f809602c4034806700a201b4284856d09b233f403f40b1816225ec0e340b18336013402588a90972240c00e801b030201fc63f813b03de28fc5048981016227ca03fc06d00ce140c026804b0972006c05d819b00fe14446ed834907a628521eec23f13f6166c50743db80a20134857900d217e220498943d5823a264c05e43d38b2e167c4f24349823a007400d819b0302012c02685d906de569a182c5570b1a42fa05ec0bd01b10c0e3398e0c85f746d43b0413f8db204fa0f7c3d303dd0b96303955481630324028804b0161077e37b83cf03bd07be0f78a3b0ee9077e185930c83a31d8c45084a2834731fc02881a3126633f4494858d0832462c27281bfa70a24820d1c595121905ae38d918a823b01a403381df0346047448b83cf03a1047608e81bf05ca15ec48781a3120a05ac47b831b11ce0f341eb88f5071e1384479416b82d6244c2c582e582d6244c48786d100ce006c010806b00da1d6c7ae87df0cd223a48ee830511ee104428487d4837f068c0df88f5079e0f34473804b009a1e0c02941bf837e0e0c47941d18346007400d804b009a0f6c31841bf86c224440d1801d0036074448b83db11ce06040df41d192220d8408e81a302d6244c00e801b03a223b41eb81811b0d074636f811d02d6244c1a4816d1b0d04760d18381023a074447a83db07ae245c1c782e512221b7c3d388f285cb1bc4487811d03a223d40d183d7071e096c1ed89170d020e041da8051009e013417494ab07d20d441a58307294a1b9c92a88fe83a30f340d1411d8346007400d920311ce05ac489804b009a04740e8891105ca0eb4181816b122619ac0d1805107be097c0ed890b0d8223f420c890311fd0b960d1816b12260eac1e588e900ce012c026806b071e0bec172861e86071de46ef41d191ce06fe37f806900ce012c026806b00da23bc1af83550bb9068e034806703be06fc00e801b00960134b8881a311cd06fe034806703be06fc473817b30dd06fe487816b12265fac033819b00d20754025804d00d60c0a0b5c1d1122e243c0b588e7037e0f04c8d88db0f1e53ac479430391d20c141768550837f05ac47381d1122e165c482416b860605b40b5817b11e905ae487865103a2245c034806700d601b44cf816b037e23b2181c1d1122e243c339865100d2019c027804b009a01ac036830311ea0e241dd899f11da0f5c20381bf05ae0d4431043038e765f0208ec0510096013408e41d1921e1944034806703be0f741c782e903a223d41db96c911e50746033806b00d2077c1ee8303009601340e883d50d3d0746034806703be012c026855103a2239a1eec04f00961a346fc801d0036012c02683dd0c63060425c88e687bb012c02683dc8c4f256c70342a99cba1f1415445aba70a158c36a85ab14a5189633a98ae8bd704ec2f0c6eb0ef250ba2e8c6ef2a8d171e08d8d55030115d617e8bdf0005159e1728a8c8a7f22f463044d785d20e3a232c13309ad02661748098871b11b429f40998712194439c867704b60edc2b3873f0d461a9c1c680990186209444a86352fae1194404456784b619dc39c88d1119248ec44a91d921a25f5c31880c309c65d8229fc66d0c7d14ae2c083a124de1212270c65309e21c7cb3644c78ca63464abd977a87f3157c1fc440ba05214cc8c643f98752070c56943a983860e6c1c48aac86d719d423384e709910bde2cf867f0192159a15ec65d0cfe1cd42be859326fe234446488d3104221748dd879523664dac93c93ef0ec2074c15e86ab113107f62cb90ca83d3165c938416f957a0dac0f48ce502de) (ReplayFast.packedGroup 6 0xa6e0a3978485330e241db82e926860a5e1c489ca850f1a2c443426d87364ea48e0417780fe0e3a09fc60129d20e3a04dc1ef14f2026c53b8325119246ec539813f071e05dc53a83bf134505de531809b14ee07bc53c8a73027e0e3c0bb8a5f18062994185828714e21bec1d2826c827f0a5c300813e852f07bc53c809b14ee0c94468889514e605dc2518a5e816f07bc53c8a730ce6026c53b817714be0c944688895016e1804abc40b7816e0a1c538809b14ee07bc53c8a7302ee297c09f838f14c61b341d28a6f03f60d441df956e827f0a1c09f40b7813629dc0f78a7914e60c9446491bb14ea617c14b81ef14f229cc04d8a77064a23248dd8a7513460ed4c2f828714e219cc0bb8a5f0cbe234444a8299016e0e3a14cc28714e2026c53b81ef14f229cc0bb8a5f064a234444a89df0c0250f41ad428783de29e404d8a77064a23248dd924502ee0efc1438f71071d0a5e53582938b1e03620bbca7305260e3c04d8a77064a23248dd88d1112a07bc53c86510ce605dc92285e714e21b9c0ed94e914d610bc3008a690d2a139cc548a6682ef07bc53c8177050d0a4e0bb8a65013629dc19288c923b207bc53c881514c505de539830b0526026c53b8325119246ec0f78a7902ee12c41c783bf303e1514373833682ef0a4c0bb8263013629dc19288c92376233c44288d111224c7c0f78a7914e20ac4922981f076a0e3c53186cd052e29bc14c8a7508d65e4a14cc30b2a790a5e3018fa32df208240f682d905490a4e04d8a77064a23248dd88d1112a07bc53c82e3052e29c433c9245076a5b941a2829314e6194434b82990c02180c53a8a0114dd0a5e2e5809b14ee0c9446491bb03de29e41df981f0a8a1b9c185833682ef098c0bb809b14ee0c9446491bb03de29e416b838f303e0ac4185834905360a5c14a837d2e6241741adca690b2603621a4c2d7071e07bc04d8a7305d21e0400142d78d2605dc04d8a77064a23248dd88d1112a22440f78a79061609d41e591e314e20ac414b8a7305ae6264328820914d213bc42a8fa30dfa29d4136d54714dd05de04d8a77064a23248ec91bb03de29e40bb8a65114e17ea0bbc09b14ee07bc53c8325119246ec0bb9433071d05de04d8a7703de29e419288c923764b0c1a4409b83de026c53c8a6301b20e3c1368a690b2605dc532835b14be0efc93c88df112a0f4a1adc1ef14f203641368a690b26026c1c78a6302ee299446683d484db026c1c78a6303de29e4136835b14ca05de184838302ed0d6e1ad83d592aa29d21e9c0d903de29e404d838f0d020eacaba8a7314ce0ba4c56435b83de29e404d838f0d0209b406c83bf0ece23744428a630dbe34648e0860114d650f41ad426d81b207bc53c858f14d626f48e48a7102da09b41adc1ef14f229c4372809b071e298c1df924511ba221437e8955303229d42578d1884db07bc53c86e501360e3c5318a652caa096c3249380813703640f78a790136164c79f8a68827f53a4538409b8136297c1368a6514c607bc53c83bb29ca4b44471991b14e5026e335825f027e026c539413f81b207bc53c859307a5026e04d857b027e1b441368a6503de29e4531867307060c2430b816d0de215ec31e830f061a068a09fc66b03de29d43c1813f0eb1026e06c81ef14f219cc136828706b629a4382809b28f10d6e33984eb28f109b61368a5f0756478a136c26d04e209d42448a7284db1b5c1368a6306b629ca1e9c6c114d10d6e1aa81ef14f21b7c36486730caa0bb4abe8607069309d4538413f83de29e436f8a6307562994143813e866f29d420b8a6a864b29cca758a6284db086453a409dadea15cc2b8863d013a006a0bfd2ad02fe481400d41ef84da07bc1fe8a7483df1bfc0f7426d84da08febb1838e83df07bc3c2823e84db299453983b703de29dc32896c914c509861fb82fe847f29cc14680d883df29cc06c81ef14ea08fc2ab8a6b0dea154c36c854d2b7e09bc28b423f84c21bcc11f8a7084c31b6431e823f14e2203c1308601066e5daa130c23f14e2203c1da81ef14ea298c2358709117e22e444a91e7270a026c533869d0ca60ba434a838f0c5e509451b8a64847f03640f78a750c0e1b8411f88bf112a28449c28a66847f1c1c53141ef8da21de4375863d060e07bc31b868d0eaa0e3c1c080a105d21784001835105fa274448a8a6483df1bac368863d0ef217ac19287708037006c2e340b7803602da0efc01b04c1077600d8e76838f006c3a241bf803615a20d1c01b1479031600d80c482d7006ca8f411d80362512058c01b10c1029e00d89c28107006c4df407f803625ba036c01b135901ae00d89a880d3006c4d04067803659e2028c01b1329013e00d8990809b006c957404b803611e2017c01b005d008600d8082803f01dc37b9763003e1a2cb9b966f076a005c010804b16a22cfc39a86510f0a03644de85810a5655340068b45092a380c46788c911a623548ec8795106a0fac1a8804d03f62d045a484f10d964bb42d88175060e192a025c02100ee007cb9b86f72cde0ed40258b7705d214ac06c404bae6e1bdcb378017076a1a2c0278051104a012a028c2e904b648ec6ec80110c9e08245dc97270f09013e37b868b0c15008600f97370d165d8c03b802116962f0404c89b8804301dcbb1801f2e6e1bdcb378017076a00845a882e916ee))))) (q (q (q (ReplayFast.packedGroup 6 0x26e221cc85306d50b0e162865505da170c45091bb114a49740e884bf0782026c19f843905862b1221cc3c101360ed433985ff0b7e1d7cace89b9115e10e42f244bf858a195417685c3114246ec451878f03a22f54c8d86a10dce4f5416b836d8b2e072404d833f80fe247a16bc2cb16190b1632a82ed0b8622b441a838f0f46195417685c305ae22848dd838f077e607c3c88209100619cc12a82c528661cdc35586af09820e5c175924115610bae9228ab885af22848dd838f058f607c37381c915ed0a0e1d2833f24822bc2098c13103a20db2098c6ff04e2180416b828307020bac6c6813106810a0e37f82710eba0a0c3c183408507180437f813105ae181c30086df0caa0bb433982c703da12fc1f985e711be1ffc44a828304b21cb225fc6010c0e0bb413494e915720d544cb83c12f6e026a175c6ff31050b5e16b82710eba1bfc3be83410c0e180417583f3084a129ea748b1e87e753a41ed42d784e20fcc45882d687e709c43ae86ff0efa0f2c1a042d784e21d7437f877d0682181c30094e9163e0b5c212436d8caa0bb42e186df114a221468c8aad0caa0bb436f8bd5076a0b5e1e0959d013507be0c885ce82671afc17f4097833616440ec9094803b2bf400e8133012e129c57f4097803a04cc5638097071e0a64580409796022c0c04b8a8505ae0de40f740978d1a1cac04b401d82662c0c00e8aff0ef22bf490e838f05d20db41f9401d82662c0c5638afd0dfe00745429763097d04ce1b58afc80eb04cc03a436d855a0db425f44c78d161f5a1b6c36d156512fe57f838f15661d7425397d92fce2b1a1b6c00d122a17841b68ac6812f2c0425f8097047d12fe00a8b010afa2bda253cb03097e2b1c25386ff143e2c0a25fcb01098e233c44286c50dfe0f3c55983552f262bec3c292de803b5d8c00e44a7871e5f64559401d8dee0e3c12d83b70e7209c41c282fd0682129c25f8afb003a31aa25fc3850caa0ba4bee973c894f195417486770d161a143b68ae715f63a548908607094e12fc357436b95ee074e0e488db0f1e237c0e9838f0266131c58041d38392237c44a867305d262b40e941c986d6646c2c98ae703923cfc58041c9894249ac56381c909df0a641c7436b83920efc1c741c983920dac25041c98942646c922859315f617fc57340758942237c0e4838f00ea2bec922836ba4d60eec56341c991be50cc2c98f3f15cd01d603a85ff29d22a14573860110ca2bfc4aa901515662b1c0e48af8826704cc0e9d385002904ce44a84a10ce6194c278981d150a097cbdf8a850cd62254ab5860109e2194c42e8821055a12840cd867315f6646457c86d72b8a04cc67d8ae70b26119c1b581d31c9512863ae84ef0a0e237c44a9385002a194c27897d7071e145c25044ef9602026c2cb83c1323613bc46d44a1960619cc04d85970b7e238c41a88df112a2bec2508a850cd6097c9c280150d8213c4acc44a1b03a48f4ac184f109d62b1c57c801515ce198c250451796061a2428388df112a19cca7481db0c02115cab5801524421a0cabc8a848a0f026c282c5970782646a281c57d09e24b1225ccafd09d612e404d85952b2d12e657e865309d612e437597d3039e0a34beb877911462c04277c78f098f53ac55944b9b2222bf457f8afb0dc2181c2638ab289630e843cc44af88265ec2189c3130c79128ea288340894311b448c449589d61b942c99902892347248e587470e962522242c6d9090911e63bc818686bb139445d85050b51047e27f87852339003e1ae8c3b023e30f437184791892163c61491c1116e46ec3b2800f019511e60078c3d167e0d7461d8591023e155c0ec90bf06ba0034621435d88f201dc1ae446b8b0e020a1aec35d188e11ac62484898db21bd4242c587013911e623581cf189111ae2358c43023e1d741ae8c47187a219446f88952ee230fc2c3835d188e047c37f891a88d730e41ae8f3f188d10be4de89b886bb0d749c28c3686bb30f408f86ff18861ceca02857d09e223246e091bb137226f461c8865327e312208fc00f023d0d0617683f2823f311459f811f1892032c1a08c390b3e49e44708795189230f42cf8c4309d616b41c793850afe30da1a0c3411876047c6248c3d18864e1461b88d70afe0e3a1a0c11f1892032c36a85630942294c4de84130682308c4dc419788225afa08fc1971876047c621842f06ba311cb638c390ca216342759385186e0e3c2be83a1146910be0cb809f023f2cfc0cb8c3b023e1bac621842f2cde30e461e859b09d645cc97590a0885f10bc0cb8c43001a2cfc61d86eb0daa192c9c28339187a30e46218c3709ce166c1ae84e909fe311c813853305520cbc44d442f98862cfc0cb8c3b023e63cc61e8c470b221b541c781d9065e14ac1d78cee832f1bac0cb8c392cde104636a826f14a50d763bc828c832f12cc2d5411f8dd60ed4621966f187230f4275880f0eee0d743208c470ca215e42b8838f02da15ec1d08485146a234c2c687dd1876065c08f821e880f2af44fa8ad087bb0f041dd8b74830b061484a43db877626e21eac36102565f321e9c3df0256428a1d2c9a3248a2c72065c12b01950d6e035863c8693333c0b7426585d209921a2d4e90e4631da19bc25100310c960ad930e85b301dc93842d7877248f4240882f0d4e1242152c77912ce42ea0e8c67303a1) (q (ReplayFast.packedGroup 6 0x26c9358aac80d708941c780d507820eec04d926b00fe01aa06ac225071e05dc25998fb0136051c06a83d729d231dc6c491fc82ef4914112838f02ee2bcc93d8b1e82ef268c9228529044a27e437e81db23ce1b44133817703ba2b14bd28ab0844b076c8f382c704ae0a04b368ab103b60a0414b822528650a0614082c704ae0efc14f8ac485030b1c12b83bf03b61e3c339926b0136262cc7d8955156253ac5794257b03e1a841df924503b61e3c0bb89bd2396099c1d2857b0da261d458f41db850249ac0ed84b305020a14185825711462014339809b078216744d192450bce1b74148838f05d25f5c34e862d0c9e180416082092d2a0a0c57d85d116210a4604d859d09660ab41b585f313f1076e1408257114619cc0ed97d7027e0e3c1e5959d01360f04c7d924515d90a1618586732866646c3b0838f076a0f04158826904ea567ca2841db8ca6076cc7d926b01350a06339888d038a0a1403583bb0ece095c45180d5027e194c32881db044b164c16b41dba70a2b5a09fc6952fae04fa06ad2450ce61d9c5768593160d01ae08c8a7f158a63ec04d829f076a0efc1c7825f00d60a44140406b8d1208940ed829b05c210b406a806a853f19cc3b382918b262b22142c88d038a05de0bb9245085e19cc2f386ad0d4249144de8284838b0464339875d003a1b9c42985e7303e0ed41dd81c5071e29fc56285ff04be11dc6c083da84af2014339875d09c606cc12b801d0dce214c2f3981f07760714161838e84af095c0bb89bd052105de3ae83bf02ee0712148c2570ce649142f389b90d421ab4142d1cb239215ec0b693bb1e7e2c7a12bc257050a491457684eb160d0a161dd8ac509d62b22140d91b25860f6a12bc75d04ae617ca19991b071e0ed41dd81c515a2051c20291fc84af046412b84eb09ce12f45648adb150e19bcc54838e84af04645418ac51562295cc5481d190220e3a0d9c67324d6026c1e098fb144a40f41b58ae901360f049228a25137a2c1a08cc11911b6074208cc291053e026c0d981190589074614f829103660b1404d411982321e3c9ea86a5073e1fec4ec935b29d60744148829f0dce026c0d9860102621954176867311be23744718891112a219c41a981d07da0efc1c7828504ae0fc429d858f013d095e12b823d07e1095e22683f106b2206440d881d0fca4aac2f1992b0502095c0fb4285b21e53a4484411983660a4404d809f0366074c0d98291015a636446f923b0ffe195417686e70b1e0c0c27584e305d6026c142838f02325e1c0bd8a57239e2bca08cc29101365e1c08c8ac4850b06cc14880ad09e213ac04d865505da09c4339875d055a0efc12a8427068252dc08c87830f020a1436883812c764a9c56142eb8522026c0d9882d23760a7c162d8d9013d0b0ebc38ac4853f06cc1b5429187820a44416836d2376289416b429183660dac1e08673207a0a441e082ed073e0fb2148c8df24761ffc16283c1033606cc0e8860102620bb41388b2902321254569829f05224f4c36983b3157e22c458b91e305850a4613882912cfa128a14fc30b0de20d2c14f82090796222c1c742c58e760f04176867305ae2894bb388df07020e5c44a98ad2aea2aba161c6c7071d06ce0e8860102620bb43ae82eb01360f040d985df0c064914471883502320b1416182f5086e2b4436b826685eb1d74176813103a21804175809b078206cc301924511c620d416282c30dde1b441f783510ac61cba161cb29162e1b4c161835107dd0b16175809b078206cc92288e3106a236c3c781d1058a1804098865505da1d7439d839f26ae225c1f486c30af60d4416191cb15e106ce175809b058a074430082f5287a0cfc25f839f03662c1a1b6c673105e20b43c791bb0ff24f520d9c3c103650cfe0e8860105ea50f4175809b07820bb433982cb144a237c4718895106a62b4bb398f515b90bd617a82c5067e2b1217ac2eb01360f04339838505e90cfe09881d10c020b142f98af1287a2c72175c2eb11c620d40988119101649ac56842eb858a0bac1c7836d07760cfa1b6c6730ece0bac1c782c50a520bb41f9836d04b20e143398b8087e701fc57442eb858a07443008131077e50cc1f982eb0eba09c415683410f020b2c1df8655092e168c2d284c085d7074430082c5077e0e5c1c282eb287a247a260c75d04e20ab41a0878105fa0bb42b19110897f2bcca1e8b1e87e72bc4a1e83a4858b0b141c783f304e20d043ae82cb0f010fce32a82ed0b2618943c99432858b0744300865505da19cca7484bf013649ac16282cb0b2613ac312830311421b943b189b8858b09c425f809b24d60f5c162814702420744300865505da1d7426082c306a2145c1f4850707e6164c27586e50605145e339882f105a1e3c3b18ad323e22ab2283d26b07d20eec56444c184e204841768673018e23641dd82592956125225fc2c503a21804a74865505da1d741e098fb11be236c47188950f1e20d431282cb092a0b0c36186d327aa2c5c3018b1e892b09c41a888b107d10b160e8860129d204c43398437058a2ca4438919115a10b160e8860129d204c458e86e5086e12cc32a82ed0e6248c4923809b0b3e0c0c27582ca85871bbc6b141d18caa0bb42e188a3114246ec16282c331f6026c3c788a510820744098926b15a22ab4a75943915a62b2c80a82cb092a) (ReplayFast.packedGroup 6 0x1bac36a872f025211cc52941318ca601fc300977b009e047c03a818f08fe04c425684328263229492e86011602231c58f81298d0a2c0423f84ff05ae16349699596809f047c09d86d50dd601fc0c7865308fe13fc0ed8129009e1804bbd88a310a2251c1fd85252b7e04c425c84e90b1a0aa4299902682632bdc056809f0b36565a094c57b0afa027c04e404f823e1bac09d86d50e5e076c0c7807f08fe13fc09880750c9604a404d87d903b207cc135804f273214046f441f3803a166c85b41298dd6027cbce857d097204a42c6927683b716ac08f41298ca621443c7894727c21d0c1fd8589025104c636a86eb10761ca49eb919d0c0204c41fb82148263119c098858d097104c657b80ad160e166c0f9411f80ea64fc08f847f09fe01d403f818f0262086c0e7c785051904c6294813105ae240458381570af61e14c1f41318dea194c09885530ac2073c30386e12ef6229444286430e061b2455f41cf8cea194c58f86c50afa5014c6188d10136208444a97d3091a258434d838f07f62c4417386db0cce2a2a098c6f508ce19d432997950a9a104c0e78b1f280a234442e84c50dea165404d97d302620e3a0e7c6e1039d04c658f94052f3a04c446489b91cb2619a08fc47f09fe01d403f8467031e003408f993f03b612e457b41db83b616342cd80ac83b70e2c8ca8557160d047e23f807500fe063c57f821b0b1a047a0e7c6530c0e0f1c424977a838b5f840e740759d061b642c38074815701ac2c9831b03b6237a03ac07500fe19d40c7847f09fe088405580a10e760b5c291860531ca6232055c1c50f061d4c9d9866b16322a4c26d82ed07f602aa0e2c75d023201ac3c188df23365bcc0e2422180ea0884595878302321d4c3358a8e844311fc27f807500fe063c05082210e760b5c23f84ff00ea05bc27081cf0d1a4b4c0ec86048443028439d82d70702119c33a8ad10c7605bc54782ed1a06228c45087fb10ae08849b88b1527665e7404d81d90a461654adf894312461322110ca8f15a20954b8f81ce838b1d4c9d9866b12a1036ec4b851e81070884c83407580fe161c36880db0ea61de423f84ff0e760b5c0e28675031e020c08c806b11be217444a958d159a55ac209838f0c020dd403a86e719921d34545863b157226e427689f48443241c2a7408380fe161c36880db0ea61de423f84ff0e760b5c0e2818f2b2e1cec2c382d708fe13fc04182210ac61812110c07f0b0e1b4406d87530ef211fc27f873b05ae071433a818f0ca62c0c110885d112a563445d8acd0d2a104c5908773071d088604180db0da2161c3a98779031e01fc39d82d708fe13fc12b852f05fe4efc1108eeb1dda089212bc87b00fe11fc27f81c5031e493a112cb030da214bc17f93bf0442461c20c8b210dda56fc325864720460c1c29c85350d662b049ce86cf03f62c62110cb03215614ccadf900883b7119c33a86531042217444a863509264dac15986248107036c2c3950300fe1b443a9877908fe13fc39d82d7038a076c04141a38de208840d1830f0c950886186864a81072c0c03f8467031e194c77796f5010610c42b9918b02f6106456a8b210b921bb4110838e83b71bbc2b98563056907162c685930b2a2c0c04d80830dde15ccc1b85630c0a54442a641779f760e3a06dc18f08fe036c27f82a481b760b43a8874b0cc619ac31b873b00fe119c33a818f0ca611fc27f82d71df23bd48b380db05da340c00188a32e5a471c13b8f5281b72a4c2c98675152601ac46f885d112a1314c5584130c025ec42eb40ab88fe307cb96913680ff01fc578817715e602ac57a89670ef2063c23f8d1a8157063c329867300d6237c44a80ab027e2bb2055c18f0ca619cc0bb8af300fe2bc403588df112a1a54300869b05c65f5c1c7882102322a0c33586d132322bac2ea83fb01b60eac56283bb02ee2bcc03f8af102322a0c0c7806b11be208432988952fae0e3c339869b05c61a5430086d10cd6646457585d507f6036c1d58ac507022ac430482f305e2238c41a88db23ce23ec47c8a370c66097472580ab0f561e7c1a983ea81b719ac3ad942b0af6123a03fc18f0ca6071457a807f158a036c1c783c51346237c44a97d681b7071457a818f0ca6076c06d98aa80ff071457a807f038a05dc57983ab0cd61bfc49341c5844a5e740bb8af3031e071411283cf2fd62a0c25b88a524ba026c140838f077a095a140c34f04ea0824bcb8aec84af0bb40c7847f05fa13fc88f4225958a5d8c1c797d9156107163398677047e2bd20bbc1c515ea05dc33b823e82ef08940c7817715e21b148858a830ca6071457a869511461e3c8e1838107125e345624225831e05dc57886530c0e2bb455894eb11a2225409f41db8c02181ca748aec82ef05dc57a81c581aa2ac206dc0db114106ce0bd804e82ef16ac573818f08fe13fc574857d036616440bb809a8367565c0bbc3792f3a05da0c7c47f14ad05de0c7838e826306d40de84cc81b746ec03540d5a9d612d4035407f82622a0a035c1190ce608941c7806b00fe0ed41e083bb0136035406d81b314fe071412f989924ba0b8c45286c12f0e193492940d580d601fc1e0809b08720eec1da959d158901fe33985e70dce0daa035c225071e076c3c7867300d653ac03f85e70d4221f41c0838923c62ab203fc1db0f1e01aca7583c10776))) (q (ReplayFast.packedGroup 6 0x3b040aa81511c3a56fc718400580ae015402f85b90b6e16d40118e31029a387400380051d02084c3f898e51c82043c3c4808b011238143498de6800b008c718814f1d52053470e814b0009001e0118e31029e3aa40a68e1d0296001c740800586660012003c19b029e3aa402b805500be052c2dc85b70b6a16cc10987f10fe61fd43f287b50fa2016470280f7036e3b14720810f0f1204f404280890a6e379c75d96cb000e09c41248e531cd901660a68e1d00b2022c030d8e51c8101660cd805900ae01542dc85b72d221e24759810f03723902011c05900be16e42da8023033606d40de81bb1c823acc702808b00c23a0410980d32d2101860a5833106863aa40a980051c39008e02b805500be16e42db85b5004638140308109022e04447208e1d0116054c3c48ea90fe20cc4056c2131d010186030805f029616e42db85b524fa548c91485291d76107c42587f5042602e2011c06100be052c2db85b501ee008c93e9523245214a475d841f10961fd405680b99d020cc419d8ea9019e054c70e402380c2017c0a585b90b6e16d40158023028a037408880df055a387425981531d520cc419a8e8104221fdc426841d1d7611544a582d2815b16e42da8212808702ac021931d0172036a021c6f5015602e40708435043601fc0c380ad055a036429481d9305e03bc07f804127320f3c2b297491cd60cb4137833d0916143c28c906300860404848908d045e1c042238e2d0f42039c45a8de081ff02ac05c81870dea2394c1740ef815602e40c380ef075e02ac05c81870dea64ea077c0ab0172061c37a982f079e02ac05c82cd01fe4e14b5581870dea60bc0ec80ad01b21594ba48979067a40c47b781a51c11038605580b9307e036e0c387848173065c2d540adaec631a405580ad0172036c636837b030d036e05586f52706509423c8d1081735d8c03f80ab01b202b40ec80b901b61bd40078c2f095a099c1e783012e6e0c2c3698719068e4e64917895681b76214c019389283a003a05cc73b04361e149c2931d307e4e0c9eb8c4f14b215ec10240ad815601fc1b081d9015a1cec1ca80b90f0a1a3a05cc07f015a0e5439d80ab03b20d8406c83b9075e104484540ad815a5d8c1bd8c6c815b02ac0c3976318d902ae03b807f80fe2b24055838f156a0c2416b86cd059615945848651076e0382055c0ab150e01fc1658565156a2b2458482d7017202b470788c923b20ee4a2a816d0e4e2b6c8e4804e81730b5c55a8b0901aa2c3a056c0d92fc202b2055c07f15922ad418482d70156026c8f888c923b202e2055c0db161e02ac2bd8b092d8e013c94a8ada81b701fc56482d713122c22055c07f1592096455a82d70d9a2c24328896312be23248ec80ab13122c3a055c07f156a2b241dc966d01b20714056407f859602ac587807f04d60e3a03fc2d7161202ac5878ab529d6234444a830b079e1bdc16590ff00fe1e14aa3880f1d5501fe16b8b0901562c3c55a94eb11a2225487f8601079e50fc96f868b2b96013c03f40ab96120b5c06a8ab481070eeca3c407f8e222b6a027c075009e012403f8675031e194c0418b2d165201ac46f88950d2a2b341c786010c0e129a041c083009202ac06a816e8157020c03a807f01b603bc60780aa81df164c2be87e881b701fc04186c504e20af455a80d5010502ae0418075009e012403f8675031e194c23f84250f5e0ed42cf85990136567400e91fd09fe1dec0139166810701240278b2b0d8a01d403f8675031e442c54982a30d8a19d4329987511a2208444a848d12c21a541fd80ef16310126027807500fe119c33a818f015601242a985630106036c57b80ad0b32214c66482f711be2c1c195838e81b7164c2be82fb0d424c1a041c73508ce19d43298b0f05462c0c2c6835d01b64c1c2d484991642104c351887b0c021bb49e2863510ba22540bb404981561b54027807500fe063c0248b0f01061634581811514a5020e1518b0f0daa036c209808316061bbc2a781158546194c56095bf0d6214944c388d081b7119c33a8653098a0aa442c88570c0221443c788a1128e124c1c987430d360fec58c827d1ae22a4a041c2a308322c8404188d10d622b02041c6ed0daa19d432988950d2a18045054049815601fc2338675031e020c294859910a6332446f885d112a131431c84130c0201240568b0705ee1bb49e2838e8093194c2cc86e70606214c46f88950c7208ec233867510ba132407584c5082a012441089cf11b61e3c2be82fb0726251c2ac8232810702ac03f808315ee164c0e491bb0a05020e05586d500fe119c0c7847f01b615ec041859f14a6051c04d40838cea020c46888df0b75020e377867510ba225426286390826180404140ab823e063c03f8075009e11fc27f80ab05fe21e408a80db16024efcadf87810815036e20b86ef05fe1b5406d4115831e01fc03a804f08fe13fc08f8b2d05ae164c8ca40dbab7e062c06d811503f5047e0c7807f00ea013c23f84ff01562cb416b85930ac62c04c6c8cc911be2c7c376984f055d02ae59687810af60b5c39b8ef50155013e027811f02761bac03a807f0cea063c32981310252216442b885111421a5425b8a9103b62c5c301813f163d076e36a872f1ae20fec246857b04c104a6027811f02620b5c09d807500fe063c0948b1f11762c04256821e8253) (q (ReplayFast.packedGroup 6 0x16e40038e31005a38740858023008a1e243df80131d6e001422c89391bce07bc0438ec31c0a126ca5f40218042011c70280131d6e001422c83c2804300140238e0501f600e475d80331bce001c718802d1c3a042c01180131d6e116402285b90b6e16d42598ec50a6e108c422884b109a1e243fa87d3011222cc720819b035a393c6fd8eb302d20ab416a8021319e3a02023c5b70b72001c718802d1c3a042c01180450066379c04387890f96591c002819b2aa2393a01cc0331bce001476280371be2393a01bc0071c6200b470e810b0046001402284b309a638140748087035600e2019c0131d6e575c002402d80263adc28a8ec11c9e00b46f38061009a008c0038e31008a16e42db810f01121e243e5806f03423b12016c0131d6e008c0028459000e38c402285b90b6e16cc24e8d2d1c82043c727816117ca019c2f8946d1cda08a404282713135008e00280131d6e00d401b80331c3a39b46f38be51c9d001672780131d6e008c760845b1d7a001c7188045000a16e42db816900a2390408780551bce00cc04487870f7a011c70280f7004200b4a5e8e1c808f001c718810f033a011a016c5b70b72001c71880511c82043c02a8de70066011404487890fe23af407880131d6e008c760845b000a01e4114879b005a11347634055804653e4760405180463b0402894f91bcd01460118ec100263adc2868ec3000e38c428a8e1d021605a422d8ebd008a00142dc85b501e2064415581251c0a1ef407b878b0f4a008415682290422590c740844d1c863b1a011ce4f07fe3af40098eb70046387428d8e4f1d7a008c70e80071c620144087806080a33af476185a70896001c71895fb009b001c71885311d89011e07680131d6e001c7188045000a16e42db878900721f2c25984bb026e3aec29493be8047008c76240398b7216dc2144023800e38c4085844b0a621694afd40138b6e16cc0098023141a3b02011c0130b6e16cc20080471d7a117c7278169020a008411480391c3a112421e80231d8e3aec3f881c714361f9475480571cd9011e00985b70b66308201cc0130b6e16cc01c8ec70892100201cc0130b6e16cc200846302ca16e42d98063088a10f475e8ebb00a23a447278023020a1fc40108a1b0fca39b40fa827104f601f46f340138026393a016c5b90b6a059458d80ac802720fc3fa8013004716d42238445089210f47608ebd1d8e3aec0b4810512fa286c740822b1cd9004e41587c70fde218c41c88430072001c71880450b7216dc2da80131c3a042c2e78787010a01dc0118e41005a379c04380a50146381479980f70966107475d853d1d8a3af427c85a52fca3b02016c01310561f1c0038e311c3a173c2db8039107201142dc810b0f0e395403b80231c82001449d883d1c0a48040b38ea9063239b414a8e91047203ac03240239c3a001c0b681830116379c0468e04802720e43e48039000e38c402280050b7216dcad8810902261e1c720808b011238146f38693033604d2003c0131d02008c0ae802d1d6e001c1148231045a3b1c748804d0206393a003c0551c3a00d40168eb7004605740098e81008e001c76080050b7216dc2da82130fee1e943fa884d00b2092402f8e9101723af422595150f3a379c07380ed08a2393c7028ebb037652b4259841c81731164083801880bf008c02c82490b7216d40098e8104261e9402a8e1d006a00b475b8047000e3b0400296091d7a11644cc8e4e80b316e42da80131d02084c3f887e5005a3adc011815d000e3b042d98e6d1ca609c402c844b089e3af4763805104a23a4426f827b1bcd01662dc85b500263a0410987f10fca16cc7368e53004601543fb88750fea387401a802d1d6e057402380050f3a039c0628ec70c22183c37f82ef256a3a4202ac02d1d6e008c19a83290a3900b6011832d1d6605740098e81000e3b042dc85b70b6a16cc2238055046208b47638e91080220fc41c87f51086085c15f8e05049e115c75d841f0a5a3b12011c0131d02001c76085b90b6a3aa411782130fe21fbc01680231d6d00b675480131d0208bc2dc85b504261fc40038ec10fee21d40168ec72b7e38743f280571cda174c12594d51106533202bc5b90b660c640fb40558b7216d40098e8104261fc43f780071d82008e2db85b31419004eadf833d1d660cc475483430676001c76080231126004c75b802d1d8e091422e83e51d22393c0ad8103004100b62da85b30e0208f422786108027001c198833b068638747548ec10b6e16cc2238401107e20ac3f587c70025008e70e8ea90b661efc3f28013802639b491786db0c79001e727802d1d8e047474880231056001c75b8513120e09bc75483e51d65008e0168ec72b7e38742d987c70fda016472080551d6e144c01189071cda004c7544055822e06d4a918ebb1db614a42db85b5000e10f469f402d80aa56fc70e80571d6e001c41c882b0f8e01644218e41005a3b6a02cc005021a52f40928de700ee13f202bc5b90b6a144c4838ea9047a084c740833b068618f202ad5bf1c3a00142d987f10fee1efc3f287ef109a001c75b85130a1a3b0c4838ea9002639b40118ec7005a3b6c720810d29b100b62db85b50a52150c75d8443083d008e22d811d2982081c125802d03ca05ac1539692800f16dc2d984010806308421d847f231e3af2002ce4f000a) (ReplayFast.packedGroup 6 0xa49c28012805300fc023816f0ef22afc03f86d50dd600a455996c708ee59bc04d81d90af21be42808591005a4252023cabb00fe00a437f803f1566155c3c2804d008e00a400681d9217d011eb63804f008d01360148ab30b1a3cfc558403f8eba2aeca65804f155e0134028803f155a4c5c24180558abe001a028cabb29960134375906b0052003403f81d90e1637b4099404d9576532c0278585155d00a603f8029051a2aea014c04d005216ac3c2404d805249d4024caaf009e2aea014c029008f4e145574029b246011c98e868b0dea00a42484047b2462ab423f86f5239610d42bd91c902da11dcb5f83b5157e012446491d9113e011c53e838f1ad2297455040498cba00b43a14047955a096c0168366808b11c40df856b272900fe560816f0dee50fcb7383cf243a0f443428381157200dc17492cb06422afa01ccae3009e2c9201bc2fd000600d61c784d70acd00ce17c853e80631d74065402d8e760ea2015c271116100a605a931c80470704685402182f213ea00ac1631cc5004e0248aae80171d3c9344007a132001c0058f9f01d644640748f4301da459c02e802122d2004c80e80151fce042c0a6916d08565fd403787d310e6008c8b582cf052a3ba49aa85da804716842ad400b800e017401091690026407400a8fe70216002c49d86932d56410c0cd916d085601bc3e587bf29be45ac24f91670b4a02ca005c0210026407400a8fe7085607640cd81b72086351c6b54007804245a401480070046459a003c02b1f3e00a401091690026407400a8fe702160534003800b22ba45b421597f50b4201bc84c916b0f961f3c3e9810508ea1efc4398d6b0bb63d0c016855d02b20d5c03b91db228d002e0158f9f004245a4009901d002a3f9c220861322d9001e0158013004245a480e803122ba14cc2598f9f002a3f9c00397f5001500c6259802b1f3e00a401091690026407400a8fe70216114c8b6842b2fea1684037916b0f9e1edcb5887e71e85001e0158029004245a400a8fe7002640742aa80072fea35aa015c029004245a48b685a522ce00ac21d844100660f0a015c02122d200a48b685a522ce00c426785a122d64264009842b006e12cc26984d522ba152c01584210286177c8ac849b08c900ae0108013085645a480e80151fce042c0a68035008a2114421884d0f7e21ac3e981270aba01bc015914706ae1e3201bc0151fce004c80e8f33295a410c6a381a11ad500c60109169002610ac80e80151fce042c0a6819b00de260c3e5402d8026407400a8fe702160534003812480530084009842b005100ae0cd9327213100a60148007004245a4009901d002a3f9c0a6855b0a4e21aa003c02122d2004c80e80151fce042c0a6844b088e113c003916722b245bc05d81c702721f2c3df802b26aa3952015d6931b62126c0c940298052004c80e80151b163f9a014c021002610aa010c02100ee00547f38013203a00c4010d0992d7245b4010916700263e7cbfa80ed097a03642d1909922d605a490097e51e864b2408180872d621ecc28687a922b202bc22284872a16207a010d1e52131005684c8029002a45ac84c802102c2004c8b685a3005600b42158b9903ae03dcbfa402da13200ac0168f4322da00548b58013203a14548ac8445011e5ae47cf402d81fa0b32015c01522d645b42d18021013d0056010851122d2005404f80238b4a45b200ac511002610ac84c851b22b213dc7a184870042161400a4021a13263940119159004245a42238013203a410c8b680d7004245a48b6802b213100860168021208500b6288956c8047145428d801323961292010d8e52131004e84c812d004201dc01b916722da008c7cf84bd0025008e0108fe70d7600e46a390428027008c8b48fe702aa00dc8b3844b02b6075495280f701fa000c7cf8f43005a455c15c831d047208b40099146805b000c196833d21f6217c15b831c8043008c016852922d200dc8b3844b22da16947f38021100e410a010c023006e45a47f3815522ce112c8b685a5005a14a40ad81b5016e48047a1803910de008201cc1b50f16478c6854021806e459c078802322d2055401a844b22da169401685290bee3e7c04381af2d82455c8ac832d00421e8201bc325028e00b2019c4d322b900b60168edb2086008c8b4916d0066459c2d280d9034a23c47cf4033864a00b676d9043004645a40cd81bb1f3e022c0168fe7006600dc6a380910af100de7f3810d22d20554045819b0bde0492019d0431fce04348b5818d0bde537a016d16d004645a404f802b8b4a00a610791668047072c0ad8edb004605240dd802904fe3f9a014d4f9208604347cf808b24ce066c8b68f431a8e00ca011cedb208645b40888fe7005a00dcb5c8f4300563e7c0d280232d6212cc26189a680473d0c7cf80e91a8e00a43da87b300461ea48a3963d293609c40ff881e806f3b6c821802d1e8602240888fe71a8e04248b6819b037606f40b98f9f006703a403f801d0b1a0332016c14109f9008e3e0810902a60492010d147046a43748a3822f047a43ec0f1916e80270cc487d40078882111c8ae83f522b1001672781d9033616dc2dc80071c6200b470e810b004601140108ec1009a01bc3e5878900263adc00285b5006612cc01f8ebb07ea134c7628e05006e022c6f38e41093a4c0c29040338b6e)))) (q (q (ReplayFast.packedGroup 6 0x1a404fc00300ee01d679f807515ad01a6956816d00cf002c33986e700063cfc03b89f5008d0196005875d08d101362bf965e803702ac001400b8042002c00d938515c9006e010800b1e7e013c593400b80063cfc9c293d90ef2006c005804c804301dc001401b814a142a001c0030b0e5bd42b9857108fa006c36c83108007019c0018f3f00d200842c885951956002c6ad402180d207640108f3f21420194009800b15e21b642c3809d1d064f64c4686dd0ed605b41b78b2b0cfe101a032c0691d060b643a780650f0501a6378848480cf62340348f3f0042000c93a809f00ce11e49ec406782da13fc03f81d900ce00c41c88371214261c41b7975b07be2944b7080ad00121c4a04fc0691e7e49d427f807f03b2000c04f806700620e441cc9094813f11e4c4f40699e7e49d403f81d9004201a404f988d030e1bbc36884f500fe0764001833906e623ac3ab843e813f13fc845909b07320e42034c1870dde1b4427a856300d21d3c409819880d3061c36880690aee11f423d80b080d31b4427a86ef023608044e04067806242da030c595095100c65188dd480070184001876f1e7e00c2001c1d90006018406c8f3f16b205bc5b0848916b6003418240038016000a030ce8324ea0364030809b00ce15fc5ab800b0db208645c14067870207640108a4105b501861c080d900423cfc034806116c22e445e483090cfe164c276861680c33cfc01080690136076406c8067270a13fc01d806116f5019e04d81d91e7e019c06c84eb0cea00842c994790ece236c8f3938501b2026c2bf802116ae0c2405a4069813603645bc8b6b16e619fc2c984eb28f215fc9c28b6880cf03645e48b9709d64e1427f8b8700c342ec2bf80be806313fc01d82a48007000c28540219d0601841da8f3f013e028401880a703b24e6403380210ae21d3c49f4021813e0ed4050803100c2061c0338f3f014e4e640ec817d0042099c3a4893e80430e0479f8a310db215bc2388f3f1ef206a48068069029252cc01040679e7e029c9cc81d901420e0406c809b00ce469c238856f10b61b6435b86fb235625b42bf8b5700162e0a050d1a92a1219047b1409faec6027c2c380a2813f0184050809e80c31b4437891a708fa11ec1ad40318062018204fc09f16ce0ee464c40a180160f740508bcc81672f346208d7681430f041dc8d24808b1614022400b816e106cbce80c5016e01dc05c8acf001600748e0855711821e540508ac509d616342d7400b818a02dc03b8acf0836002cb638ac480175f8400780770dfe12cc00580b2818b02dc03b80c500fd028620d96c7016d002e37a93172aea02842a695bf0015031620d80b700ee03148e088b923ce59b411f40c586c202dc03b801d01771b642f4846a817302ac05b406980d25c5a05bc41b0dee1212032c6d900c902d62c3988d01266342059c0a5009e38aa057c3ad0242001a054c04f015102b61dd882928a902a65728119150101a60348310814b013c570409f8776027a051c8690ae1027e1e08b5481270e04942812081071ae42bc406f80062f2c10d878501062f34037809b03b20e842e0941f13b623445d088952196009c58584fb137a11dc27186fd0a9200a41d9863909a208742e240838436073c001c09301062ce4176821b24ea2e0c27887830006187496792a52175024e04d808316720bb410d9275170613c41ce857f0152076430c8615131e2d3c5c980a10d1a024c01092cf1e35020e0b7809f16ea49d45c1821b013615fc33584f109c22d3c12f80a3179a19cc04186c11615028e04f8b75043649d45c184e12ec62d3a04fc1d90136086c93a8b8309e20eac0b78399000e423c04f8783020e363c94394ec813f0764003906f0f060ba49438b4e8123432c0d69010811f5d8c007408d832a1cca045c657162502261a68d2c80eb01d4577402fb09215e423e802e810f16049e888cb109d01561d78054810b0e641d08cca80fb12ac04d406982360c34034406f8b02026a033cb43172e2d640f08b9280cb1bdc04e406389ba00540e1406182560f545bc405fab66080a02bc0790485005602f8015254e01b402b815f277205c202bc05f254e01b40ec81e704c60a9cbc680150f020d84030809b0006014c02b83730cfa01642a0920e80c3017c953806103b214440f3978d0f0221da030cdcd0ae1017e02f801500c60184bc681e70f023062031c2a12b664f94101824b2f5d018600a978d04c6079c3c081cd05120df202fd58f054200549d58882802b0a84ac7922f00c2048c031801504965334c89831f0b990056bc681e70efa000c0038061002a563c1b0805f07ce453c8f186fb04ca0aea031d78d04c6079c3be801500c21af41be98e51831018600a978d03ce048cac782a1245e650c30d877d00ca1a64031806080cb017c00340638736012200ac92f002a059c1af4015ab1e098cbc682a127560ddc19681e7002a17d48f1877d10ee026cb1086e880c30d2416e405f80060f9c8a8405da0720614139405983b20aec8654057ab6625fc4d7820280a303e48f193ac809b01dc00940498ef6001a009c0132396011a009c587157615ec03f8585155e004c024809a8027004c55f80472ac200a2024c01306362b02023d385009100feaa1817f0c9500b62c292ad272a56ac71940298e761e041d7802d000d004e023816f1576) (q (ReplayFast.packedGroup 6 0x27c33280990ffe01d44ef860129e607b403e827880235d8c081805b112a48ec3ff80bd01e219dc034864f129e1a5c34d80cd0c025dac1048011019e0364c5684eb013e007426380752dda028a04cd7630206016c44a80bd01e219dc07680992aee01a204cd76301fa016c91d80bd01e2026430080c12ed61a141048011287e033a04cd76300b6225407880bd2fc6194c016809e80b70364412805b019e5d8c078966d0145016e37b80bd051a05c407e403f803a0364275805b174a286401f405b803a0364275858d007f4e1427f806b2339007600e86d50432026200ec0af1722039c04c80d901e600749c2971f16f600ec5a1857d12c90076079809917222e5c339801d1726464402d8b8c803b03cc5c8865101ce026406c86ef0daa158c01f8125003a2dea057cb9301e6020c5c480af01b1039e07986cd16b102be5ac91c104da22e45c6878f264a470c5bd409996d603cc04c8b4305322e4204cc0992ec62e5a04cc13501e5024604890a28087019402440338066020c035808a8067010c0ec809901f602bc04190952ec6039c2c8810500ba0bf41f0906f082200ca082d7630dee003c2c08105076a04245f88bdb048205ba084c00f0b02213c46488d523b220d4a3b8be112ba2f42073d76300860264007858116662cbc1db894d1661026603293ae8087039c37b804306160f3cb378bd701b207645fd811f28c1010e04180e701f6010c5eb80d903b22fb460090950b362fec34580991815039e06c81d907b204745f680fb0211031e03b800e81170194003408387360e8400940558cae0ba4b6b86291371013e3258104803b1804098400f803a01ac01a80dd001e5d8c0e88012808b1944045403580fe00d400784ef2ec600a201ac119006a026c007801300520de49c2838f0b7a20ca01ac119008a003c01a802907120ee437587270c9616f456f83070afa373c46488d323b21e541b28c4102da47245774045801e0e240cd81d907720e3c027811904b61bac325830706c64b4446a935b162601142de8bff15bd013e03583d2806b015402780fb001e0e24bb1838f006a0bf4bb7405580d602ba027c0af00d60ed400783d907120e3c01a8a33286a004a00ec055001f01fc567813715aa013c0078083024e0072041c13715aa013c0078ad12d8e026c29485570b22003407e91a0801f04dc56a86eb009e5b1c09c80c701ce11dcb378083131a0ed42408a7f03be002c00784f10afa2594047413981ce1b34556404fa70a2b0c0278ace826f039c09ac75d005104c643f937e8233004c07e80670232001a065c2e900ee04c407e80cb02de205c46491bb026a321c282821a826b0a3410d4133818a160c9c28d4e826301bc285405f925e017a096c9771c0d047e08f939906fd04ae069839b002504a63018a110f2e0e4a049ccf1158601dc5b48ac3012633b464583a7001e33d42cb809319161b341e0896a824f03f498e400f99e2024c3288c8b29d6234444a812716d25d8cb63800f14a25f5a093c093191653ac46a8835022e1f6c04741258e5e0174394411f84d24f7a030c06100fd046608c839b01cd000e001846e8093000c024407d800601f2031c00300c501560018054823b000c7b84039800600e2042c0030109046e0018286803f000c00f41198006157a08bc00307f100ae001802a822b000c258411180061372087c0030385043600188a68183000c06040178006005a085c00312e9042600185ec820f000cc644105800660ba081c0032e8904060018bdc81ff000c3bf40fd80061e1207dc003076103de0018ba281e7000c5ca40f180062d42077c003165103b60018bca81d7000c6d540e980062a42073c00315a503860018b1e81bf000c57940dd80062c9206dc00319bd035e0018bce81a7000c59640cf80062dda066c0031781032e0018c84818b000c6e940bf800631b205ec003178d02ee0018c888173000c6e540b78006364a05ac0031ae502c60018c80815b000c6e840ab80063482054c0031b85029e0018ce68147000c5b240a18006352a04fc0031709024e0018cf280eb000c59d406980062ee202ec7190432000c1d7805c80cf000c1d7405d80ce000c035806907f21c64392816702c6148c2c2809300b9019e001870f0c9601ac03483f90e321c9403a85230b0a024c02e81f925fa0764916832f064e03dc079806680bb1c94207805c81271c3c38c84ff065e59ba02ec70f0e32010c03f80ab0fb202f404680411ce61a4c02e408d8d7210fc0c040758e1e1c641fb406b80061e02034c7190431019e046838e80c3066c030406580060eca023c4d90a86014a010cc0d1a5d006e0ec893e80171a2c1c64003800601dc03280210036002c0e9801b001601943ae80031e7e49d427f8a5700ea013c035859311b646748f387830da213d40d98ac30776011c1c1939b30c6458a032c00300ee008400180bb15f90086001807700422aec0058067004201a4567867f00ca1b9c4fa816d0b0e068a034c95500c9019e79f8021000601dc5774021a70a027c033800b0036163c373889d11c21e543ae80031e7e01a401080a92e5e2b0a034c04d009d019e79f8021009e002c034801b014213ac1dd83610b1e1b9c44e88db23ce237c44a885d0ce601942c3804700ce024c1848a3702da58c431985770c4a63041b484c50c8218042578adc8143) (ReplayFast.packedGroup 6 0x25400683bb004e0edc002976316790036006875d00d5003604d800d003e0022013c00516cd007e00f806a801b00340ec800501360d84008808300ce2d9c5ab908b0cba1eb41ec88c906462cf2006c011000a020c006935b005a2d7a006c0110106235441a83eb06a20fb4171809b01b216040ec836100ce161411b400586c2004401497630022020c1b08067000a0c24366809b0e6a009c06c81d90b0203d446288cf11924764b368b4511122d4c004800d0b0a19448488b4102ea13c451a40278dfa0044041836100ce001c02280288023017c03e80ed0dbe027402d85e700220eec0674011812e017c04e807d01da1b7c02d80d910ca00744de80a30bce0ed437e801100121e0c060804300ea5b940ec802706aa433427d854d211211841e48336808701f4008809b014609c41d1804280b7002402d80cf00d209d404c406980be03c41df80f111c620d403e80ed05d2028c39e809a80b7237c04e807d01da017c39b80a10c02016c054801d00121834060806929d24db4078809f04b624c2054c07d0142180404b943d0181016e051805f014218042da80cd29d203c403e80ed0dbe016a050c8dd110a01f4076805f148e028a04ec09700be1a0433f867901e2007493d80cc81332374442805f00fa03b436f80c11a32028a04bc09711ba221407b807d01da028c8e080d8812f017c03e80ed0dbe025c067809925861d84066868104ea03c204bc09900be01f407686df012d026607b829300bd025e1dd876480fb004403e8361021a0236033808780d6001a03ec3fd019d018e033807c80bb1b1402e403b88ee35a401d405d8d9a05ba02cc00900ba016403180f10b2e02fa031d5a3239615ec1c79385137a14a40318973189e319c0ab83fd0435018eaac88d1112a4e14339859716962d040948a11315a2d24300860701961b6c37785630249016602e804d00122d4c0318c6f0b2a31744de938500b1018e2f9805d809a01745a98c650b2231ba02ec0d705262d1202cc0bb190e31bc63e8c530ca21b1433886070261015e1fe80fc8067002408082ed0065013e2758595099100ee38a808a806b093402b40038222000a015c19b0dd10026015803500760022022c0fd00c659bc2d54009808a00a400440458be603f41b08058805700ac6bf8035173e00ec0ec8d9500d607f2015c02b006b49ac063402b80760114004802b1792348c1dc800f006a36ec0168d4d0f5a23248ec8a1d19c100d600486570d9661fc1848ce08057002401a80090106013c2ce970911b61e3c9ad87ad005600b46d48cf0809f00245b9888916c10116004836106160aec441850b008a026c04380d8808b0c2c44180090106142c1b082bb009e200446d878f2cd6470c9ad805d18262b7c016804480bb328c0168cd0809f0c2c441850b00122c9c0438dac807707640048083009a019c00786f7000e03f402e86d500760ed41ec826f013a077484a857b011a0aec5a6894d16c100ee00480832cde422c1f087e3048e025c1dc80d9009e00ea04bc0091a1a2944027c5851189013637b830b079e013a015c0091a2a36a45da4009812e02b401582bb009a02f400480db2ec602c407587b10b2a142c0cb80b4812f00ac0268a4c805700ac056804d017a01ac0f480ea805703ac004802b016a5afc98e8063882203f2015c04d096600ac05092ad03b25d8c9cc8106805712cc026847f0415002603180ab001202dc06e8387005602b4b6380bd01d6019c04b402b81ba01dc03180ab07761d7406e8387005601ac9e7810b000d0256033800680c700ac1b0817b0576037405e8063079e02b41fe850b1826036a031c02b02f602f403180b1077a0c2c441806d81fa4f3a031c02b02f602f400483cb07fa03f408d80ad07824f3a004c009061602d405b80eb0b1a037444180fd05b10026004804d80ee0372004c0ab016a00ac05b80bd0b360374bad804d01625b8403180a9015a19ec00480da80c70ee405b859b005605b490e83d901fa017406d9455104a209c44887e1036204bc1a287c3041a02a2015c02b01d501361c397fa805700ac05680b7009a02a406d91c9016a4ab4c8a80a1017a22ec18088590156479c1dc93f301b9013601580ad0d0a4b4c18092ad2392045c05084ff03b2019c05a84e5211d00ae8e480b50cfe02dc2cc86e700561da4470879501d60374026806280571d741dd802a80c74ab40504051a1163dbc0d79094805702bca2880aa802f56fc349838127ba0144031802b033e0e0407c8d0f002d018e028806301f20b4497c40638d260e04028806d013101461c0869300c60254089838100a2060200ac0d10029039e36687af288a1b9413a8b1c81af165cc234031806228b2057c0ad077e02c204cc1211b9a15e202fc01101ad00ae1f080af01060264015805e818700cc03a4099813202be1f0800700ba03f204cc09907c20f8c38b92150bf1026684590711e4209f404c808307c2017e074805f001d026679083e114b6062490a903280fb020c003405b948a026a008c0112ec6040c02d8895017a03c433b80d9315a027c03e801d09d6557c34e407d80fa5d8c081805b112a02f40788677315a027c008809924761a2c23684c70016033c33780c300021804404869c8003199436994f30baa0a2c147810d081200040ef407d80225d8c081805b112a02f40788677315a))) (q (ReplayFast.packedGroup 5 0x461b786930029001602692510616098c1bf8005055a076407f8011275a519cb108072802300040ec8018800b49440008005078201b2002d251000a004200cc0ff127d004602c80fd24e1001613191ef07020c2c1bf804d24a209d4004886901fa001405380b9018a0d5430386c92f264e844618209106a0fc4171971900f658840089150800b4944434800904ea0134131801b23de0e0402e86510e7e234c3ca80051b9204cc9c2821b1a9e04a40598d691b7d00161319251009a01748f783810012194439f88d1112203f4434827506160dfc2b8857b000a0c84bcb8607003a0b8c10491a307925c62002c00119b60d540ec800501225884b0f803500310076467888511a2224433886072eda1034bc9826706aa330200dc26323de0e04185837f009a49440008013003600741c7827510d2007c2b8857b00462cac0698b2123a61b241aa802128b1008e2cb807e803b0ab49d694670f16588407e80728037494400e801a803f004c13a8009003e2cac0698b2123a61b241aa8e0f00431b8484f401f803e03bc07086c906aa0b9200fc6730ca2039a00dc01b0001007602680fe802301e4311831519d1002e06381d9018e003c00580670022043c00080513212008c349811309e5004600580c7001e043c033801112f2000434997488023019c00780c7003a004400f82fd006617e200fc067001e043cbb180868023007400f8021002203f2010c06710ee003a00fc00900ce002c007810f018e0074000974901a20a8409199091c5e15bc012801f00420f7c6fd86f7034e533c35c401f810201e4125938d275a089c3828508803b031c00581133212003c08795bf00ce5d24000400d81124c0cc27400b80ce002c08b800d0016045c84a40118672220a006c00f018e00047398b372b7e1a4c020400b818e0762001c0030115001607f81d9211100060048001000a17cc006400580220004026800516ce53ac46788850d9a2e9401f800b179a03f4b8a86e32f2634645e186010c1a1bec13a868729b62eec2ba821d04461b6c189804a801b00440418001009a00145b394eb11aa20d446788850d9a2f34b8a9793178609d44d583f0800b0014005c3fd0001001600880830ca219cc03787af000210941df8059149e183436f805d01fa036444787fd003a00ec4ce40018022020c0468005011e003407e80d9002200145aa94eb11a222543ff8651010600f433b82e90c0262b40498001018620340f881ed2f5a2dba000c00500222d54a7588d1112a19dc06c82e9315a024c3288625003a11b4345803d0c02003407e86eb0016094c0008b6f319a0152006c063002100161b080110106) (q (ReplayFast.packedGroup 4 0x403b81d9000a21dc6ae85852e090026002806480030014032800701fa0004b73800a8003001c07e80772b7e07640008049002e014a002c007000a002a003c3fd0015000e004800f00060f340068003001e001c0089707006d0046007800d04c648fc001400d8616003a001c003001e013403f800d09422c0a006c07f000216440ec80072195000e003800f0be6000a003c0570015000e0058003000b00240269251000203f40ec800d000a012400c81fd02290016006925103b203f4003800507960134000810b01c6189c70390cb053a0cf401881eb12a600ba006c04d000e00141e58959076a49440008013071e01fc030800d002a1aa4512869111be48ec42e80110192013c27586330c56132c164865908260824300977c8023035406f400d80260e3c01c968f0149001e008800d009a03fc92881d9000a0f2c1da800108ee002400d800709f60b7c038802b1906391c2bc4007810a001c0858578803703fc009838f00fe07f400acb2b2d1e034a008c4770ae2494400081d9009a03fc00283cb025a003423b85850af2284ca23400da392013407f925103b20014000826306de01240088053003256fc00a800d008e13ea00cc08500fd0056002804d01fe49440ec80010022014c196836f009221dc0959089002601fc18b85971fed) (ReplayFast.packedGroup 0 0xc0038009000201dc0ec800501fa0392002c0fd0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39184 : (runProg 6 (evenMask 217) (s39184,get4 s39184 0) p39184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4225 := (m.poolC true [22, 47] [1] 0 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4539 := (m.poolC true [38, 55] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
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
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6487 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6655 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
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
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h64 h78 h90 h91 h96 h106 h109 h111 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s39184 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3534,(R Z7191 u16 16),(R u1 Z4 1)⟩,⟨Z913,Z4598,Z913,Z913⟩,⟨(R Z1736 u42 42),(R Z5158 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2666,Z6050,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z173 68),Z3775,(R Z7438 u16 16),(R u68 Z173 68)⟩,⟨Z1097,(R Z4756 u78 78),Z1097,Z1097⟩,⟨Z1928,(R Z5308 u120 120),Z1928,Z1928⟩,⟨(R u53 Z2821 53),Z6409,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4021 u78 78) u112 112),Z7633,(R u68 Z373 68)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4874 u78 78),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2078 u112 112),(R Z5552 u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3072,(R Z6698 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R Z646 u78 78),(R Z4240 u120 120),(R Z7807 u64 64),(R Z646 u78 78)⟩,⟨Z1500,(R Z4998 u120 120),Z1500,Z1500⟩,⟨Z2364,(R Z5799 u112 112),Z2364,Z2364⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z6953,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,(R Z7275 u111 111),(R u65 Z27 65)⟩,⟨Z956,(R Z4666 u112 112),Z956,Z956⟩,⟨Z1790,(R Z5187 u120 120),Z1790,Z1790⟩,⟨Z2716,Z6138,Z2716,Z2716⟩⟩,⟨⟨Z228,Z3826,(R (R Z7458 u16 16) u111 111),Z228⟩,⟨Z1123,(R Z4778 u78 78),Z1123,Z1123⟩,⟨Z1966,(R Z5358 u90 90),Z1966,Z1966⟩,⟨(R u57 Z2914 57),Z6486,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z452,Z4076,(R Z7657 u111 111),Z452⟩,⟨Z1311,(R Z4897 u78 78),Z1311,Z1311⟩,⟨(R u106 (R Z2184 u105 105) 106),(R Z5582 u120 120),(R u106 (R Z2184 u105 105) 106),(R u106 (R Z2184 u105 105) 106)⟩,⟨Z3095,(R Z6784 u16 16),Z3095,Z3095⟩⟩,⟨⟨Z718,(R Z4302 u90 90),(R (R Z7847 u64 64) u111 111),Z718⟩,⟨(R u32 Z1516 32),Z5026,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2455,(R (R Z5843 u112 112) u120 120),Z2455,Z2455⟩,⟨Z3355,Z7003,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3641,Z7356,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),Z4702,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1827 4),Z5230,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2744 117),Z6253,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3863,(R (R Z7482 u16 16) u64 64),(R Z280 u78 78)⟩,⟨Z1151,(R (R Z4798 u78 78) u90 90),Z1151,Z1151⟩,⟨Z1992,(R Z5389 u90 90),Z1992,Z1992⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z6549,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨(R u91 Z531 91),Z4120,(R (R Z7686 u64 64) u111 111),(R u91 Z531 91)⟩,⟨(R u91 Z1386 91),Z4925,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2223,(R Z5691 u112 112),Z2223,Z2223⟩,⟨(R Z3181 u64 64),Z6842,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z742,Z4410,Z742,Z742⟩,⟨(R u32 Z1563 32),Z5049,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5863 u120 120),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,(R Z7038 u16 16),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3689,(R Z7412 u16 16),(R u4 Z156 4)⟩,⟨(R u117 Z1056 117),(R Z4734 u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1863 68),(R Z5281 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2763 53),(R (R Z6338 u16 16) u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z330,Z3885,Z7540,Z330⟩,⟨Z1181,(R Z4846 u78 78),Z1181,Z1181⟩,⟨(R Z2029 u111 111),(R (R Z5414 u90 90) u120 120),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z3001 57),Z6630,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4190 u90 90),Z7755,(R u68 Z583 68)⟩,⟨Z1447,(R (R Z4948 u90 90) u120 120),Z1447,Z1447⟩,⟨(R u106 Z2270 106),(R (R Z5734 u112 112) u120 120),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3232 u64 64),(R Z6914 u111 111),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4520,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1607 32),(R Z5074 u90 90),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2623,Z5978,Z2623,Z2623⟩,⟨Z3465,(R Z7117 u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3540,(R Z7196 u16 16),(R u1 Z13 1)⟩,⟨Z917,(R Z4608 u120 120),Z917,Z917⟩,⟨Z1744,(R Z5172 u112 112),Z1744,Z1744⟩,⟨Z2672,Z6074,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z180 1),Z3783,(R (R Z7443 u16 16) u64 64),(R u1 Z180 1)⟩,⟨Z1102,(R Z4762 u78 78),Z1102,Z1102⟩,⟨Z1939,Z5312,Z1939,Z1939⟩,⟨(R u117 Z2845 117),Z6426,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z387,(R Z4031 u78 78),Z7643,Z387⟩,⟨(R u57 Z1242 57),(R (R (R Z4885 u78 78) u112 112) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2082 u112 112) u120 120),Z5558,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R Z3077 u64 64),(R Z6716 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z660,(R Z4258 u90 90),Z7819,Z660⟩,⟨(R u32 Z1504 32),Z5003,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u109 Z2382 109),Z5805,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3319,Z6965,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3596,(R Z7282 u64 64),(R u65 Z31 65)⟩,⟨Z970,Z4674,Z970,Z970⟩,⟨Z1802,(R Z5194 u90 90),Z1802,Z1802⟩,⟨(R u53 Z2722 53),(R Z6174 u16 16),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z248,Z3830,(R Z7466 u16 16),Z248⟩,⟨Z1127,(R Z4782 u78 78),Z1127,Z1127⟩,⟨Z1972,(R Z5362 u90 90),Z1972,Z1972⟩,⟨(R u57 Z2919 57),Z6493,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R Z466 u42 42),Z4088,Z7662,(R Z466 u42 42)⟩,⟨(R u91 Z1370 91),(R Z4901 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2189,Z5654,Z2189,Z2189⟩,⟨Z3099,(R Z6791 u16 16),Z3099,Z3099⟩⟩,⟨⟨Z722,(R Z4310 u90 90),Z722,Z722⟩,⟨Z1520,(R Z5037 u112 112),Z1520,Z1520⟩,⟨(R Z2475 u64 64),(R (R Z5847 u112 112) u120 120),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3373,(R Z7013 u111 111),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3647,(R Z7387 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R Z4709 u120 120),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1834 4),Z5234,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2751 117),(R Z6298 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z301,Z3873,(R (R Z7486 u16 16) u111 111),Z301⟩,⟨Z1155,(R (R Z4819 u78 78) u112 112),Z1155,Z1155⟩,⟨Z2001,(R (R Z5400 u90 90) u112 112),Z2001,Z2001⟩,⟨(R u57 Z2950 57),(R Z6565 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z541,Z4146,Z7706,Z541⟩,⟨(R u91 Z1390 91),Z4931,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R Z2236 u105 105) u111 111),(R Z5702 u120 120),(R (R Z2236 u105 105) u111 111),(R (R Z2236 u105 105) u111 111)⟩,⟨Z3197,(R Z6855 u64 64),Z3197,Z3197⟩⟩,⟨⟨Z752,Z4478,Z752,Z752⟩,⟨Z1573,(R Z5053 u120 120),Z1573,Z1573⟩,⟨Z2582,Z5867,Z2582,Z2582⟩,⟨Z3422,(R Z7070 u16 16),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3721,(R Z7421 u16 16),(R u68 Z161 68)⟩,⟨(R u117 Z1064 117),(R Z4740 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1883 53),(R (R Z5294 u112 112) u120 120),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2787 117),Z6354,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3980 u78 78),(R Z7566 u64 64),(R u4 Z335 4)⟩,⟨(R u32 Z1191 32),(R (R Z4852 u78 78) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2035,Z5521,Z2035,Z2035⟩,⟨(R u57 Z3013 57),(R Z6650 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4210,(R Z7762 u64 64),(R u68 Z590 68)⟩,⟨Z1472,Z4967,Z1472,Z1472⟩,⟨(R u106 Z2282 106),(R Z5739 u120 120),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3237,(R Z6933 u16 16),Z3237,Z3237⟩⟩,⟨⟨(R u65 Z851 65),Z4532,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5086 u90 90),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2639,Z5994,Z2639,Z2639⟩,⟨Z3493,(R Z7144 u64 64),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R (R Z7201 u16 16) u64 64),(R u1 Z18 1)⟩,⟨Z940,(R Z4650 u112 112),Z940,Z940⟩,⟨Z1761,(R Z5177 u112 112),Z1761,Z1761⟩,⟨Z2690,(R Z6090 u111 111),Z2690,Z2690⟩⟩,⟨⟨(R u65 Z207 65),Z3789,(R Z7448 u16 16),(R u65 Z207 65)⟩,⟨Z1108,(R Z4766 u78 78),Z1108,Z1108⟩,⟨Z1947,(R Z5335 u90 90),Z1947,Z1947⟩,⟨(R Z2857 u120 120),Z6453,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4040 u78 78),Z7647,(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z4889 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2175 106),(R Z5570 u112 112),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3086,Z6740,Z3086,Z3086⟩⟩,⟨⟨Z670,(R Z4270 u90 90),(R (R Z7831 u64 64) u111 111),Z670⟩,⟨Z1508,(R Z5008 u120 120),Z1508,Z1508⟩,⟨Z2408,(R Z5811 u120 120),Z2408,Z2408⟩,⟨Z3333,Z6980,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z35,Z3616,(R Z7297 u16 16),Z35⟩,⟨(R u4 Z980 4),Z4682,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1813,(R (R Z5204 u90 90) u120 120),Z1813,Z1813⟩,⟨(R u53 Z2732 53),Z6193,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z253,Z3837,(R (R Z7473 u16 16) u64 64),Z253⟩,⟨Z1131,(R (R Z4788 u78 78) u90 90),Z1131,Z1131⟩,⟨Z1976,(R Z5370 u90 90),Z1976,Z1976⟩,⟨(R u57 Z2927 57),(R Z6530 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z500,Z4102,Z7674,Z500⟩,⟨(R u91 Z1375 91),(R Z4905 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2196,(R Z5673 u112 112),Z2196,Z2196⟩,⟨Z3103,Z6812,Z3103,Z3103⟩⟩,⟨⟨(R Z728 u16 16),Z4380,(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5041 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z5851 u112 112),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3382,Z7023,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3672,(R Z7399 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),(R Z4714 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1848 68),(R Z5254 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2755 53),(R Z6310 u16 16),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z306,Z3877,Z7502,Z306⟩,⟨Z1163,(R Z4823 u78 78),Z1163,Z1163⟩,⟨Z2009,(R (R Z5404 u90 90) u120 120),Z2009,Z2009⟩,⟨(R u121 Z2973 121),(R Z6589 u111 111),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4165,(R Z7732 u64 64),(R u4 Z555 4)⟩,⟨Z1394,Z4935,Z1394,Z1394⟩,⟨(R (R Z2241 u105 105) u111 111),Z5707,(R (R Z2241 u105 105) u111 111),(R (R Z2241 u105 105) u111 111)⟩,⟨Z3204,(R Z6871 u111 111),Z3204,Z3204⟩⟩,⟨⟨(R Z756 u111 111),Z4494,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1593,(R Z5057 u90 90),Z1593,Z1593⟩,⟨Z2601,(R Z5871 u120 120),Z2601,Z2601⟩,⟨Z3428,(R Z7076 u16 16),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3729,(R Z7425 u16 16),(R u68 Z165 68)⟩,⟨Z1076,(R Z4746 u78 78),Z1076,Z1076⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5298,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2807 53),Z6370,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3987 u78 78) u90 90),(R Z7577 u64 64),(R u4 Z347 4)⟩,⟨(R u32 Z1200 32),(R Z4856 u78 78),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2044,(R Z5528 u120 120),Z2044,Z2044⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6662 u111 111),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z621 u45 45),Z4220,Z7783,(R Z621 u45 45)⟩,⟨Z1479,Z4974,Z1479,Z1479⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R Z5747 u120 120),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u111 111) u125 125)⟩,⟨(R Z3259 u125 125),(R Z6937 u16 16),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z882,(R Z4539 u120 120),Z882,Z882⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),Z5112,(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2648,Z6010,Z2648,Z2648⟩,⟨Z3500,(R Z7160 u111 111),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3582,Z7242,(R u65 Z23 65)⟩,⟨(R u91 Z948 91),(R (R Z4658 u112 112) u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1782,Z5181,Z1782,Z1782⟩,⟨Z2707,Z6114,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z214 65),Z3801,(R (R Z7452 u16 16) u64 64),(R u65 Z214 65)⟩,⟨Z1117,(R Z4772 u78 78),Z1117,Z1117⟩,⟨Z1959,(R Z5339 u90 90),Z1959,Z1959⟩,⟨Z2882,Z6466,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z427 65),Z4054,(R Z7651 u64 64),(R u65 Z427 65)⟩,⟨Z1302,(R Z4893 u78 78),Z1302,Z1302⟩,⟨(R u106 Z2179 106),Z5578,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3091,(R Z6764 u16 16),Z3091,Z3091⟩⟩,⟨⟨(R Z676 u16 16),(R Z4290 u90 90),(R Z7837 u111 111),(R Z676 u16 16)⟩,⟨(R u32 Z1512 32),(R Z5022 u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2418,(R Z5838 u112 112),Z2418,Z2418⟩,⟨Z3341,Z6992,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3632,(R (R Z7304 u16 16) u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),Z4692,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1817,Z5224,Z1817,Z1817⟩,⟨(R u117 Z2738 117),Z6214,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z275 u78 78),Z3859,(R Z7477 u16 16),(R Z275 u78 78)⟩,⟨Z1137,(R (R Z4794 u78 78) u90 90),Z1137,Z1137⟩,⟨Z1982,(R Z5384 u90 90),Z1982,Z1982⟩,⟨(R u121 Z2934 121),Z6538,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z517 u27 27),Z4110,Z7678,(R Z517 u27 27)⟩,⟨(R u91 Z1379 91),Z4918,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2209,Z5678,Z2209,Z2209⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6825,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z734,Z4402,Z734,Z734⟩,⟨(R u32 Z1556 32),Z5045,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5858 u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3388,(R Z7030 u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3682,(R Z7405 u16 16),(R u4 Z152 4)⟩,⟨(R u53 Z1032 53),Z4726,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),(R Z5264 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2759 53),(R Z6325 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z323,Z3881,(R Z7511 u64 64),Z323⟩,⟨Z1177,(R Z4840 u78 78),Z1177,Z1177⟩,⟨(R Z2025 u111 111),(R Z5409 u90 90),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6610,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4174 u120 120),(R Z7747 u64 64),(R u68 Z574 68)⟩,⟨(R Z1418 u27 27),(R Z4941 u90 90),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2249,(R Z5721 u120 120),Z2249,Z2249⟩,⟨(R Z3208 u125 125),(R Z6886 u16 16),(R Z3208 u125 125),(R Z3208 u125 125)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4506,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u91 Z1597 91),Z5067,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2609,Z5962,Z2609,Z2609⟩,⟨Z3446,(R Z7080 u16 16),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3759,(R (R Z7433 u16 16) u64 64),(R u68 Z169 68)⟩,⟨Z1087,(R Z4750 u78 78),Z1087,Z1087⟩,⟨(R u117 Z1913 117),(R Z5303 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2817 53),Z6386,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4005 u78 78),(R Z7594 u111 111),(R u68 Z366 68)⟩,⟨Z1211,(R Z4870 u78 78),Z1211,Z1211⟩,⟨Z2052,(R Z5535 u112 112),Z2052,Z2052⟩,⟨(R u121 Z3039 121),(R Z6671 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u109 Z640 109),(R Z4228 u112 112),(R (R Z7795 u64 64) u111 111),(R u109 Z640 109)⟩,⟨(R Z1496 u125 125),Z4978,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),Z5752,(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u105 105) 109) u111 111) u125 125)⟩,⟨Z3291,(R (R Z6943 u16 16) u111 111),Z3291,Z3291⟩⟩,⟨⟨Z890,Z4550,Z890,Z890⟩,⟨(R Z1706 u105 105),Z5132,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2660,Z6030,Z2660,Z2660⟩,⟨Z3527,(R Z7172 u64 64),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,(R Z7192 u16 16),(R u1 Z8 1)⟩,⟨(R Z914 u90 90),Z4602,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z1737 u42 42),Z5159,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2667,Z6054,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z174 68),Z3776,(R Z7440 u16 16),(R u68 Z174 68)⟩,⟨Z1098,(R Z4757 u78 78),Z1098,Z1098⟩,⟨Z1931,(R Z5309 u120 120),Z1931,Z1931⟩,⟨(R u53 Z2822 53),Z6418,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4022 u78 78) u112 112),Z7637,(R u68 Z377 68)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4875 u78 78),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2079 u120 120),Z5554,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3073 u64 64),(R Z6702 u111 111),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z657,Z4242,(R Z7814 u64 64),Z657⟩,⟨(R u32 Z1501 32),Z4999,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2368,(R Z5800 u112 112),Z2368,Z2368⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R Z6958 u64 64),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,Z7278,(R u65 Z28 65)⟩,⟨(R u91 Z958 91),(R Z4668 u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1791,(R Z5188 u120 120),Z1791,Z1791⟩,⟨(R Z2717 u120 120),Z6145,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨Z230,Z3827,(R (R Z7460 u16 16) u64 64),Z230⟩,⟨Z1124,(R Z4779 u78 78),Z1124,Z1124⟩,⟨Z1968,(R (R Z5359 u90 90) u120 120),Z1968,Z1968⟩,⟨(R u57 Z2916 57),Z6487,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z461,Z4078,Z7658,Z461⟩,⟨Z1313,(R (R Z4898 u78 78) u120 120),Z1313,Z1313⟩,⟨(R u106 (R Z2185 u105 105) 106),(R Z5583 u120 120),(R u106 (R Z2185 u105 105) 106),(R u106 (R Z2185 u105 105) 106)⟩,⟨Z3096,(R Z6787 u16 16),Z3096,Z3096⟩⟩,⟨⟨Z719,(R Z4303 u90 90),(R (R Z7852 u64 64) u111 111),Z719⟩,⟨Z1517,Z5027,Z1517,Z1517⟩,⟨Z2456,(R Z5844 u112 112),Z2456,Z2456⟩,⟨Z3357,(R Z7006 u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3642,(R Z7361 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),Z4704,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1828 4),(R Z5231 u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2745 117),Z6262,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z281,Z3864,(R (R Z7483 u16 16) u111 111),Z281⟩,⟨Z1152,(R Z4814 u78 78),Z1152,Z1152⟩,⟨Z1995,(R (R Z5397 u90 90) u112 112),Z1995,Z1995⟩,⟨Z2946,Z6553,Z2946,Z2946⟩⟩,⟨⟨Z532,Z4122,Z7688,Z532⟩,⟨(R u91 Z1387 91),Z4926,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2224,(R Z5692 u112 112),Z2224,Z2224⟩,⟨(R Z3182 u64 64),(R Z6847 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z743,Z4414,Z743,Z743⟩,⟨Z1567,Z5050,Z1567,Z1567⟩,⟨Z2560,(R Z5864 u120 120),Z2560,Z2560⟩,⟨Z3417,(R Z7053 u16 16),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3690,(R Z7413 u16 16),(R u4 Z157 4)⟩,⟨(R u117 Z1058 117),(R (R Z4735 u78 78) u90 90),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1864 68),Z5283,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2784 117),(R Z6342 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z332,Z3886,Z7546,Z332⟩,⟨Z1182,(R Z4847 u78 78),Z1182,Z1182⟩,⟨Z2030,(R Z5415 u90 90),Z2030,Z2030⟩,⟨(R u57 Z3002 57),Z6634,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4198,(R Z7756 u111 111),(R u68 Z586 68)⟩,⟨Z1469,(R Z4949 u90 90),Z1469,Z1469⟩,⟨(R u106 Z2271 106),(R Z5735 u112 112),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3233 u64 64),(R Z6916 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4526 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1608 32),(R Z5079 u90 90),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2634,Z5982,Z2634,Z2634⟩,⟨Z3488,Z7122,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3542,(R Z7198 u16 16),(R u1 Z14 1)⟩,⟨Z924,Z4614,Z924,Z924⟩,⟨(R u106 Z1746 106),(R (R Z5174 u112 112) u120 120),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2673,Z6077,Z2673,Z2673⟩⟩,⟨⟨(R u1 Z186 1),Z3784,(R Z7444 u16 16),(R u1 Z186 1)⟩,⟨Z1103,(R Z4763 u78 78),Z1103,Z1103⟩,⟨Z1942,(R Z5328 u90 90),Z1942,Z1942⟩,⟨(R u117 Z2846 117),Z6442,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4032 u78 78),Z7644,(R u1 Z389 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4886 u78 78) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2099 57),(R Z5567 u112 112),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3078 u64 64),Z6725,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z661,(R Z4265 u90 90),(R Z7820 u111 111),Z661⟩,⟨Z1505,(R Z5005 u112 112),Z1505,Z1505⟩,⟨(R u106 Z2391 106),Z5806,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3325,(R Z6970 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R Z7292 u64 64),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),Z4676,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1803,(R Z5196 u90 90),Z1803,Z1803⟩,⟨(R u53 Z2724 53),Z6178,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z249,Z3831,(R Z7468 u16 16),Z249⟩,⟨Z1128,(R Z4783 u78 78),Z1128,Z1128⟩,⟨Z1973,(R Z5364 u90 90),Z1973,Z1973⟩,⟨(R u57 Z2920 57),Z6494,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4094 u112 112),Z7663,(R u106 Z470 106)⟩,⟨(R u91 Z1372 91),(R Z4902 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2190,Z5657,Z2190,Z2190⟩,⟨Z3100,(R (R Z6792 u16 16) u64 64),Z3100,Z3100⟩⟩,⟨⟨Z723,(R Z4312 u90 90),Z723,Z723⟩,⟨Z1535,(R (R Z5038 u112 112) u120 120),Z1535,Z1535⟩,⟨(R (R Z2477 u16 16) u64 64),(R (R Z5848 u112 112) u120 120),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3375,(R Z7015 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3649,(R Z7394 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4710 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1836 4),Z5247,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6302 u16 16),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z302,Z3874,(R (R (R Z7487 u16 16) u64 64) u111 111),Z302⟩,⟨Z1158,(R Z4820 u78 78),Z1158,Z1158⟩,⟨Z2002,(R (R Z5401 u90 90) u112 112),Z2002,Z2002⟩,⟨(R u57 Z2951 57),(R Z6566 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z546,Z4148,(R Z7720 u111 111),Z546⟩,⟨(R u91 Z1391 91),Z4932,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2237 u105 105) u111 111),(R Z5703 u120 120),(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨Z3198,(R Z6862 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R Z753 u111 111),Z4480,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u91 Z1590 91),Z5054,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2585,Z5868,Z2585,Z2585⟩,⟨Z3424,(R Z7071 u16 16),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3725,(R (R Z7422 u16 16) u64 64),(R u68 Z162 68)⟩,⟨(R u117 Z1065 117),(R Z4742 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1887 53),(R Z5295 u112 112),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2788 117),Z6358,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3982 u78 78),Z7567,(R u4 Z340 4)⟩,⟨Z1195,(R Z4853 u78 78),Z1195,Z1195⟩,⟨Z2038,Z5523,Z2038,Z2038⟩,⟨(R u121 Z3026 121),Z6653,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4211,(R Z7765 u64 64),(R u68 Z592 68)⟩,⟨Z1473,Z4968,Z1473,Z1473⟩,⟨(R u106 Z2284 106),Z5742,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3244,(R Z6934 u16 16),Z3244,Z3244⟩⟩,⟨⟨Z859,Z4536,Z859,Z859⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5106,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2645,Z5998,Z2645,Z2645⟩,⟨Z3495,Z7146,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,Z7209,(R u65 Z20 65)⟩,⟨(R Z941 u27 27),(R Z4652 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1765,Z5178,Z1765,Z1765⟩,⟨Z2691,Z6094,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z208 65),Z3794,(R Z7449 u16 16),(R u65 Z208 65)⟩,⟨Z1113,(R Z4767 u78 78),Z1113,Z1113⟩,⟨Z1948,(R (R Z5336 u90 90) u120 120),Z1948,Z1948⟩,⟨Z2878,Z6454,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),(R Z4044 u78 78),Z7648,(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R (R Z4890 u78 78) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2176 106),(R Z5571 u112 112),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3088,Z6742,Z3088,Z3088⟩⟩,⟨⟨Z671,(R Z4272 u90 90),Z7833,Z671⟩,⟨Z1509,Z5009,Z1509,Z1509⟩,⟨Z2409,(R Z5812 u120 120),Z2409,Z2409⟩,⟨Z3335,(R Z6981 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3617,(R Z7298 u16 16),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),Z4683,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1814,(R Z5205 u90 90),Z1814,Z1814⟩,⟨(R u53 Z2735 53),Z6202,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z254,Z3839,(R Z7474 u16 16),Z254⟩,⟨Z1132,(R (R Z4790 u78 78) u90 90),Z1132,Z1132⟩,⟨Z1977,(R Z5371 u90 90),Z1977,Z1977⟩,⟨(R u57 Z2929 57),Z6533,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z506,Z4104,(R Z7675 u111 111),Z506⟩,⟨(R u91 Z1376 91),Z4907,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2198,Z5674,Z2198,Z2198⟩,⟨Z3104,Z6819,Z3104,Z3104⟩⟩,⟨⟨(R Z729 u16 16),Z4388,(R Z729 u16 16),(R Z729 u16 16)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z5042,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5852 u112 112),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3384,(R Z7024 u111 111),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3675,(R Z7400 u16 16),(R u4 Z144 4)⟩,⟨Z1023,(R Z4718 u120 120),Z1023,Z1023⟩,⟨(R u68 Z1851 68),Z5257,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2756 53),(R Z6314 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z307,Z3878,Z7503,Z307⟩,⟨Z1167,(R Z4824 u78 78),Z1167,Z1167⟩,⟨Z2010,(R Z5405 u90 90),Z2010,Z2010⟩,⟨(R u121 Z2974 121),(R Z6598 u64 64),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4166,Z7735,(R u4 Z560 4)⟩,⟨(R u32 Z1406 32),Z4936,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2242,(R Z5718 u112 112),Z2242,Z2242⟩,⟨(R Z3205 u125 125),(R Z6873 u64 64),(R Z3205 u125 125),(R Z3205 u125 125)⟩⟩,⟨⟨(R Z757 u111 111),(R Z4498 u120 120),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1594,Z5062,Z1594,Z1594⟩,⟨Z2602,Z5872,Z2602,Z2602⟩,⟨Z3430,(R Z7077 u16 16),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3732,(R Z7428 u16 16),(R u68 Z166 68)⟩,⟨Z1079,(R (R Z4747 u78 78) u120 120),Z1079,Z1079⟩,⟨(R u117 Z1907 117),(R Z5299 u120 120),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2808 53),Z6374,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z3988 u78 78) u90 90),Z7586,(R u4 Z353 4)⟩,⟨(R u32 Z1202 32),(R Z4857 u78 78),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2046,Z5530,Z2046,Z2046⟩,⟨(R u121 Z3036 121),Z6666,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z637,(R Z4225 u112 112),(R Z7784 u111 111),Z637⟩,⟨Z1485,(R Z4975 u120 120),Z1485,Z1485⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R Z5748 u120 120),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u111 111) u125 125)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z6939 u16 16),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z885,(R Z4540 u120 120),Z885,Z885⟩,⟨(R u1 Z1663 1),Z5113,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,(R Z6018 u111 111),Z2649,Z2649⟩,⟨Z3501,(R Z7162 u64 64),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,Z7251,(R u65 Z24 65)⟩,⟨Z950,(R (R Z4660 u112 112) u120 120),Z950,Z950⟩,⟨Z1787,Z5182,Z1787,Z1787⟩,⟨(R Z2713 u120 120),Z6126,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3803,(R Z7455 u16 16),(R u65 Z218 65)⟩,⟨Z1118,(R Z4773 u78 78),Z1118,Z1118⟩,⟨Z1961,(R Z5352 u90 90),Z1961,Z1961⟩,⟨(R Z2883 u64 64),Z6469,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4058 u90 90),Z7652,(R u65 Z430 65)⟩,⟨Z1305,(R (R Z4894 u78 78) u120 120),Z1305,Z1305⟩,⟨(R u106 Z2180 106),Z5579,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3092,(R Z6781 u16 16),Z3092,Z3092⟩⟩,⟨⟨Z705,(R Z4291 u90 90),(R Z7839 u64 64),Z705⟩,⟨(R u32 Z1513 32),Z5023,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2419,(R (R Z5839 u112 112) u120 120),Z2419,Z2419⟩,⟨Z3351,Z6995,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3633,(R (R Z7306 u16 16) u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R Z4694 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1818,Z5226,Z1818,Z1818⟩,⟨(R u117 Z2740 117),(R Z6222 u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z276 u78 78),Z3860,(R (R Z7478 u16 16) u64 64),(R Z276 u78 78)⟩,⟨Z1141,(R (R (R Z4795 u78 78) u90 90) u120 120),Z1141,Z1141⟩,⟨Z1984,(R (R Z5386 u90 90) u120 120),Z1984,Z1984⟩,⟨(R u121 Z2936 121),Z6541,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z518 u27 27),Z4114,(R Z7681 u64 64),(R Z518 u27 27)⟩,⟨(R u91 Z1381 91),Z4919,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2212,Z5679,Z2212,Z2212⟩,⟨Z3158,(R Z6828 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z736,Z4404,Z736,Z736⟩,⟨(R u32 Z1557 32),Z5046,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5859 u120 120),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3390,(R Z7034 u111 111),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3683,(R (R Z7408 u16 16) u111 111),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),Z4730,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1859 68),Z5266,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2760 53),(R Z6326 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z327,Z3882,Z7520,Z327⟩,⟨Z1178,(R (R Z4842 u78 78) u112 112),Z1178,Z1178⟩,⟨Z2026,(R Z5411 u90 90),Z2026,Z2026⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6618 u111 111),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4175 u120 120),Z7748,(R u68 Z577 68)⟩,⟨(R u91 Z1429 91),(R Z4943 u90 90),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2264 u42 42),Z5722,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3209 u125 125),Z6895,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4510,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u91 Z1598 91),Z5070,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2610,Z5966,Z2610,Z2610⟩,⟨Z3452,(R (R Z7081 u16 16) u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3761,(R Z7434 u16 16),(R u68 Z170 68)⟩,⟨Z1088,(R Z4751 u78 78),Z1088,Z1088⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5304,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2818 53),Z6394,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4007 u78 78),(R Z7596 u64 64),(R u68 Z367 68)⟩,⟨(R Z1229 u96 96),(R Z4871 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2056,Z5537,Z2056,Z2056⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6678 u111 111),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u109 Z641 109),Z4230,Z7797,(R u109 Z641 109)⟩,⟨(R Z1497 u125 125),Z4991,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2348,(R Z5796 u112 112),Z2348,Z2348⟩,⟨(R (R Z3311 u112 112) u120 120),(R Z6944 u16 16),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z897,Z4552,Z897,Z897⟩,⟨Z1712,(R Z5141 u112 112),Z1712,Z1712⟩,⟨Z2661,Z6034,Z2661,Z2661⟩,⟨Z3528,(R Z7173 u16 16),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3538,(R Z7193 u16 16),(R u1 Z9 1)⟩,⟨(R Z915 u90 90),Z4604,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1738 u42 42),(R Z5161 u120 120),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2668,Z6061,Z2668,Z2668⟩⟩,⟨⟨Z175,Z3778,(R (R Z7441 u16 16) u111 111),Z175⟩,⟨Z1100,(R Z4759 u78 78),Z1100,Z1100⟩,⟨Z1935,Z5310,Z1935,Z1935⟩,⟨(R u117 Z2843 117),Z6422,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4024 u78 78) u112 112),Z7641,(R u68 Z378 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4883 u78 78) u112 112),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5555 u120 120),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R Z3074 u64 64),(R (R Z6706 u64 64) u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z658,Z4246,(R Z7817 u64 64),Z658⟩,⟨(R u32 Z1502 32),Z5000,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u109 (R u106 Z2379 106) 109),(R Z5801 u112 112),(R u109 (R u106 Z2379 106) 109),(R u109 (R u106 Z2379 106) 109)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),Z6961,(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,Z7279,(R u65 Z29 65)⟩,⟨(R u91 Z961 91),(R Z4670 u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1792,(R Z5189 u120 120),Z1792,Z1792⟩,⟨(R Z2718 u120 120),Z6162,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨Z237,Z3828,(R Z7462 u16 16),Z237⟩,⟨Z1125,(R (R Z4780 u78 78) u120 120),Z1125,Z1125⟩,⟨Z1970,(R Z5360 u90 90),Z1970,Z1970⟩,⟨(R u57 Z2917 57),(R Z6489 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z462 u42 42),Z4080,(R Z7659 u64 64),(R Z462 u42 42)⟩,⟨(R u91 Z1368 91),(R (R Z4899 u78 78) u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 (R Z2186 u105 105) 106),Z5585,(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨Z3097,(R Z6789 u16 16),Z3097,Z3097⟩⟩,⟨⟨Z720,(R Z4304 u90 90),Z720,Z720⟩,⟨Z1518,Z5028,Z1518,Z1518⟩,⟨Z2459,(R Z5845 u112 112),Z2459,Z2459⟩,⟨Z3359,Z7009,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3644,(R Z7369 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),Z4706,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),Z5232,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2747 117),(R Z6290 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z290,Z3866,(R Z7484 u16 16),Z290⟩,⟨Z1153,(R Z4815 u78 78),Z1153,Z1153⟩,⟨Z1998,(R (R Z5398 u90 90) u112 112),Z1998,Z1998⟩,⟨(R u57 Z2947 57),(R Z6557 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4126 u90 90),Z7691,(R u91 Z535 91)⟩,⟨(R u91 Z1388 91),Z4928,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2225,Z5697,Z2225,Z2225⟩,⟨Z3183,Z6850,Z3183,Z3183⟩⟩,⟨⟨Z745,Z4470,Z745,Z745⟩,⟨Z1568,(R Z5051 u120 120),Z1568,Z1568⟩,⟨Z2576,(R Z5865 u120 120),Z2576,Z2576⟩,⟨Z3418,(R Z7067 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3691,(R Z7417 u16 16),(R u4 Z158 4)⟩,⟨(R u117 Z1059 117),(R Z4737 u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1871,Z5284,Z1871,Z1871⟩,⟨(R u117 Z2785 117),(R (R Z6346 u16 16) u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z333,(R Z3947 u112 112),(R Z7554 u111 111),Z333⟩,⟨(R u32 Z1184 32),(R Z4848 u78 78),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2032,(R Z5416 u90 90),Z2032,Z2032⟩,⟨(R u57 Z3010 57),(R Z6642 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4206,Z7757,(R u68 Z587 68)⟩,⟨Z1470,(R Z4950 u90 90),Z1470,Z1470⟩,⟨(R u106 Z2272 106),(R Z5736 u112 112),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3234 u64 64),(R Z6917 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4528 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1611 32),(R Z5082 u90 90),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2635,Z5986,Z2635,Z2635⟩,⟨Z3489,Z7131,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3543,(R (R Z7199 u16 16) u111 111),(R u1 Z15 1)⟩,⟨Z930,Z4618,Z930,Z930⟩,⟨(R u106 Z1749 106),(R Z5175 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2677,Z6078,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z202 65),Z3786,(R Z7445 u16 16),(R u65 Z202 65)⟩,⟨Z1105,(R (R Z4764 u78 78) u120 120),Z1105,Z1105⟩,⟨Z1945,(R Z5331 u90 90),Z1945,Z1945⟩,⟨(R u117 Z2847 117),(R Z6446 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4034 u78 78) u120 120),Z7645,(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4887 u78 78) u112 112),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2173 106),(R (R Z5568 u112 112) u120 120),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3084,(R Z6733 u16 16),Z3084,Z3084⟩⟩,⟨⟨Z662,(R Z4266 u90 90),(R Z7822 u64 64),Z662⟩,⟨Z1506,Z5006,Z1506,Z1506⟩,⟨Z2406,(R Z5807 u120 120),Z2406,Z2406⟩,⟨Z3327,Z6972,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3614,(R Z7295 u16 16),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z4678 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1805,(R Z5199 u90 90),Z1805,Z1805⟩,⟨(R u53 Z2725 53),Z6182,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z250,Z3832,(R Z7470 u16 16),Z250⟩,⟨Z1129,(R (R Z4785 u78 78) u90 90),Z1129,Z1129⟩,⟨Z1974,(R (R Z5366 u90 90) u112 112),Z1974,Z1974⟩,⟨(R u57 Z2922 57),Z6502,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4096 u112 112),(R Z7666 u64 64),(R (R Z487 u78 78) u90 90)⟩,⟨(R u91 Z1373 91),(R Z4903 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2194,Z5660,Z2194,Z2194⟩,⟨Z3101,Z6800,Z3101,Z3101⟩⟩,⟨⟨Z724,Z4374,Z724,Z724⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z5039 u112 112),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z5849 u112 112) u120 120),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3376,(R Z7019 u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3651,(R Z7397 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4711 u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1837 4),Z5249,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2753,(R Z6306 u16 16),Z2753,Z2753⟩⟩,⟨⟨Z303,Z3875,(R (R Z7488 u16 16) u64 64),Z303⟩,⟨Z1160,(R Z4821 u78 78),Z1160,Z1160⟩,⟨Z2003,(R (R Z5402 u90 90) u112 112),Z2003,Z2003⟩,⟨(R u57 Z2953 57),Z6570,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4154,(R Z7722 u64 64),(R u4 Z548 4)⟩,⟨(R u91 Z1392 91),(R Z4933 u120 120),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2238 u105 105) u111 111),(R Z5704 u120 120),(R (R Z2238 u105 105) u111 111),(R (R Z2238 u105 105) u111 111)⟩,⟨Z3199,Z6863,Z3199,Z3199⟩⟩,⟨⟨(R Z754 u111 111),(R Z4486 u112 112),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u91 Z1591 91),Z5055,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2599,(R Z5869 u120 120),Z2599,Z2599⟩,⟨Z3425,(R Z7072 u16 16),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3726,(R Z7423 u16 16),(R u68 Z163 68)⟩,⟨(R u117 Z1067 117),(R (R Z4744 u78 78) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1900 117),(R Z5296 u112 112),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2789 117),Z6361,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z3984 u78 78),Z7568,(R u4 Z341 4)⟩,⟨(R u32 Z1197 32),(R Z4854 u78 78),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2039,(R Z5525 u112 112),Z2039,Z2039⟩,⟨(R u121 Z3027 121),Z6655,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z599,Z4212,(R (R Z7767 u64 64) u111 111),Z599⟩,⟨Z1474,(R Z4972 u112 112),Z1474,Z1474⟩,⟨(R Z2293 u112 112),(R Z5743 u120 120),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3246,(R Z6935 u16 16),Z3246,Z3246⟩⟩,⟨⟨Z864,(R Z4537 u120 120),Z864,Z864⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z5108 u112 112),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2646,Z6002,Z2646,Z2646⟩,⟨Z3496,Z7152,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,Z7228,(R u65 Z21 65)⟩,⟨(R Z942 u27 27),(R Z4654 u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1770,(R Z5179 u120 120),Z1770,Z1770⟩,⟨Z2694,(R Z6098 u64 64),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z212 65),Z3799,(R (R Z7450 u16 16) u111 111),(R u65 Z212 65)⟩,⟨Z1114,(R (R Z4768 u78 78) u90 90),Z1114,Z1114⟩,⟨Z1950,(R Z5337 u90 90),Z1950,Z1950⟩,⟨(R Z2880 u64 64),Z6457,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4046 u78 78),(R Z7649 u111 111),(R u65 Z421 65)⟩,⟨Z1299,(R Z4891 u78 78),Z1299,Z1299⟩,⟨(R u106 Z2177 106),(R Z5573 u120 120),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3089,(R Z6747 u64 64),Z3089,Z3089⟩⟩,⟨⟨Z672,(R Z4278 u90 90),(R Z7834 u111 111),Z672⟩,⟨Z1510,Z5010,Z1510,Z1510⟩,⟨Z2410,(R Z5813 u120 120),Z2410,Z2410⟩,⟨Z3337,Z6986,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3619,(R Z7300 u16 16),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),Z4686,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,(R Z5207 u90 90),Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z6206,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z257,Z3854,(R Z7475 u16 16),Z257⟩,⟨Z1134,(R (R (R Z4792 u78 78) u90 90) u112 112),Z1134,Z1134⟩,⟨Z1978,(R Z5372 u90 90),Z1978,Z1978⟩,⟨(R u121 Z2930 121),Z6534,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4106 u120 120),Z7676,(R Z514 u27 27)⟩,⟨(R u91 Z1377 91),(R Z4914 u112 112),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2204,(R Z5676 u120 120),Z2204,Z2204⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6821,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z732,(R Z4394 u112 112),Z732,Z732⟩,⟨Z1553,(R Z5043 u120 120),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5855,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3385,(R Z7026 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3677,(R Z7401 u16 16),(R u4 Z145 4)⟩,⟨(R u53 Z1027 53),(R Z4720 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1853 68),Z5259,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2757 53),(R Z6318 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z321,Z3879,Z7506,Z321⟩,⟨Z1172,(R Z4825 u78 78),Z1172,Z1172⟩,⟨Z2013,(R Z5407 u90 90),Z2013,Z2013⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6602,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4167,(R Z7738 u111 111),(R u4 Z561 4)⟩,⟨(R u32 Z1407 32),(R Z4938 u90 90),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2247,Z5719,Z2247,Z2247⟩,⟨(R Z3206 u125 125),(R Z6880 u64 64),(R Z3206 u125 125),(R Z3206 u125 125)⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4500 u120 120),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1595,Z5064,Z1595,Z1595⟩,⟨Z2607,Z5954,Z2607,Z2607⟩,⟨Z3441,(R Z7078 u16 16),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3756,(R Z7430 u16 16),(R u68 Z167 68)⟩,⟨Z1082,(R Z4748 u78 78),Z1082,Z1082⟩,⟨(R u117 Z1909 117),Z5300,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2809 53),Z6377,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3996 u78 78),(R Z7587 u64 64),(R u68 Z361 68)⟩,⟨Z1205,(R Z4858 u78 78),Z1205,Z1205⟩,⟨Z2047,Z5531,Z2047,Z2047⟩,⟨(R u121 Z3037 121),(R Z6669 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u109 Z638 109),(R Z4226 u112 112),(R Z7786 u64 64),(R u109 Z638 109)⟩,⟨Z1487,Z4976,Z1487,Z1487⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),(R Z5749 u120 120),(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R (R Z3261 u111 111) u125 125),(R Z6940 u16 16),(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z887,Z4546,Z887,Z887⟩,⟨(R u65 Z1689 65),Z5129,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,Z6022,Z2658,Z2658⟩,⟨Z3505,(R Z7169 u64 64),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3586,(R Z7256 u64 64),(R u65 Z25 65)⟩,⟨(R u91 Z952 91),(R Z4662 u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1788,(R Z5183 u120 120),Z1788,Z1788⟩,⟨(R Z2714 u120 120),Z6129,(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3806,(R Z7456 u16 16),(R u65 Z219 65)⟩,⟨Z1119,(R Z4775 u78 78),Z1119,Z1119⟩,⟨Z1963,(R Z5354 u90 90),Z1963,Z1963⟩,⟨(R Z2884 u64 64),Z6470,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4060 u90 90),Z7653,(R Z436 u105 105)⟩,⟨Z1308,(R Z4895 u78 78),Z1308,Z1308⟩,⟨(R u106 Z2182 106),Z5580,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3093,(R Z6782 u16 16),Z3093,Z3093⟩⟩,⟨⟨Z716,(R Z4294 u90 90),(R (R Z7841 u64 64) u111 111),Z716⟩,⟨(R u32 Z1514 32),Z5024,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2420,(R Z5840 u112 112),Z2420,Z2420⟩,⟨Z3352,(R Z6998 u111 111),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3637,Z7333,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R Z4695 u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1822 4),(R Z5228 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2741 117),Z6226,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z277,Z3861,(R Z7479 u16 16),Z277⟩,⟨Z1143,(R (R Z4796 u78 78) u90 90),Z1143,Z1143⟩,⟨Z1986,(R Z5387 u90 90),Z1986,Z1986⟩,⟨(R u121 Z2938 121),Z6545,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z519 u27 27),Z4116,(R Z7684 u64 64),(R Z519 u27 27)⟩,⟨(R u91 Z1384 91),(R Z4921 u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2214,(R (R Z5689 u112 112) u120 120),Z2214,Z2214⟩,⟨(R Z3179 u64 64),Z6833,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z737,(R Z4406 u120 120),Z737,Z737⟩,⟨(R u32 Z1561 32),(R Z5047 u120 120),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5860,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,(R (R Z7035 u64 64) u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3684,(R Z7409 u16 16),(R u4 Z154 4)⟩,⟨(R u53 Z1043 53),Z4732,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),Z5267,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2761 53),(R Z6330 u16 16),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z328,Z3883,(R Z7530 u64 64),Z328⟩,⟨Z1179,(R Z4844 u78 78),Z1179,Z1179⟩,⟨(R Z2027 u111 111),(R (R Z5412 u90 90) u120 120),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z2999,Z6622,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z580 68),Z4178,(R Z7753 u64 64),(R u68 Z580 68)⟩,⟨(R u91 Z1430 91),(R (R Z4945 u90 90) u112 112),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2266 u42 42),Z5723,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3211,(R Z6900 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),Z4512,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1599,Z5071,Z1599,Z1599⟩,⟨Z2611,(R Z5970 u16 16),Z2611,Z2611⟩,⟨Z3456,Z7108,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3762,(R Z7435 u16 16),(R u68 Z171 68)⟩,⟨Z1090,(R (R Z4752 u78 78) u90 90),Z1090,Z1090⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5306,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u53 Z2819 53),(R Z6398 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4008 u78 78),(R Z7620 u111 111),(R u68 Z371 68)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z4872 u78 78) u120 120),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2060,(R Z5538 u120 120),Z2060,Z2060⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6682,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u109 Z644 109),Z4234,(R Z7800 u111 111),(R u109 Z644 109)⟩,⟨(R Z1498 u125 125),Z4993,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2362,(R Z5797 u112 112),Z2362,Z2362⟩,⟨(R (R Z3312 u96 96) u120 120),(R (R Z6945 u16 16) u64 64),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z903,(R Z4594 u112 112),Z903,Z903⟩,⟨(R Z1734 u42 42),Z5142,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2663,Z6038,Z2663,Z2663⟩,⟨Z3530,(R Z7188 u16 16),Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3539,(R Z7195 u16 16),(R u1 Z11 1)⟩,⟨(R Z916 u90 90),(R Z4606 u120 120),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨(R u106 Z1743 106),Z5164,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2671,Z6070,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z176 1),Z3780,(R Z7442 u16 16),(R u1 Z176 1)⟩,⟨Z1101,(R (R Z4761 u78 78) u112 112),Z1101,Z1101⟩,⟨Z1937,Z5311,Z1937,Z1937⟩,⟨(R u117 Z2844 117),Z6425,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4028 u78 78),(R Z7642 u64 64),(R u68 Z379 68)⟩,⟨Z1235,(R (R Z4884 u78 78) u112 112),Z1235,Z1235⟩,⟨(R (R Z2081 u112 112) u120 120),Z5557,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R Z3075 u64 64),(R Z6710 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z659,Z4250,Z7818,Z659⟩,⟨(R u32 Z1503 32),Z5001,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u109 (R u106 Z2380 106) 109),Z5802,(R u109 (R u106 Z2380 106) 109),(R u109 (R u106 Z2380 106) 109)⟩,⟨Z3317,Z6964,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3595,(R Z7280 u111 111),(R u65 Z30 65)⟩,⟨Z966,(R Z4672 u112 112),Z966,Z966⟩,⟨Z1796,Z5192,Z1796,Z1796⟩,⟨(R u53 Z2721 53),(R Z6166 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z242,Z3829,(R Z7464 u16 16),Z242⟩,⟨Z1126,(R Z4781 u78 78),Z1126,Z1126⟩,⟨Z1971,(R Z5361 u90 90),Z1971,Z1971⟩,⟨(R u57 Z2918 57),(R Z6490 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z464 u42 42),Z4086,Z7661,(R Z464 u42 42)⟩,⟨(R u91 Z1369 91),(R (R Z4900 u78 78) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 (R Z2187 u105 105) 106),Z5586,(R u106 (R Z2187 u105 105) 106),(R u106 (R Z2187 u105 105) 106)⟩,⟨Z3098,(R (R Z6790 u16 16) u111 111),Z3098,Z3098⟩⟩,⟨⟨Z721,(R Z4306 u90 90),Z721,Z721⟩,⟨Z1519,(R Z5036 u112 112),Z1519,Z1519⟩,⟨Z2465,(R Z5846 u112 112),Z2465,Z2465⟩,⟨Z3372,Z7010,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3645,Z7384,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),Z4708,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),Z5233,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2748 117),(R Z6294 u16 16),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z291,Z3868,(R (R Z7485 u16 16) u64 64),Z291⟩,⟨Z1154,(R Z4817 u78 78),Z1154,Z1154⟩,⟨Z2000,(R (R (R Z5399 u90 90) u112 112) u120 120),Z2000,Z2000⟩,⟨(R u57 Z2948 57),Z6561,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z538 91),Z4142,(R Z7696 u64 64),(R u91 Z538 91)⟩,⟨(R u91 Z1389 91),(R Z4930 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2235,(R Z5698 u120 120),Z2235,Z2235⟩,⟨Z3196,(R Z6853 u111 111),Z3196,Z3196⟩⟩,⟨⟨Z748,Z4472,Z748,Z748⟩,⟨Z1569,(R Z5052 u120 120),Z1569,Z1569⟩,⟨Z2581,Z5866,Z2581,Z2581⟩,⟨Z3420,(R Z7068 u16 16),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3719,(R (R Z7420 u16 16) u111 111),(R u68 Z160 68)⟩,⟨(R u117 Z1062 117),(R Z4739 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1874 53),(R Z5293 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2786 117),Z6350,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z334,(R Z3976 u78 78),(R Z7556 u64 64),Z334⟩,⟨Z1186,(R Z4850 u78 78),Z1186,Z1186⟩,⟨Z2033,(R Z5417 u90 90),Z2033,Z2033⟩,⟨(R u57 Z3011 57),Z6646,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4209,(R Z7758 u64 64),(R u68 Z589 68)⟩,⟨Z1471,(R Z4951 u90 90),Z1471,Z1471⟩,⟨Z2278,(R Z5737 u112 112),Z2278,Z2278⟩,⟨(R Z3235 u64 64),(R Z6932 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z845 65),Z4530,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1617 32),(R Z5085 u90 90),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2636,Z5989,Z2636,Z2636⟩,⟨Z3491,(R Z7136 u64 64),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R Z7200 u16 16),(R u1 Z17 1)⟩,⟨(R Z938 u27 27),Z4620,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 Z1755 106),(R Z5176 u112 112),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2689,Z6086,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z206 65),Z3787,(R Z7447 u16 16),(R u65 Z206 65)⟩,⟨Z1107,(R Z4765 u78 78),Z1107,Z1107⟩,⟨Z1946,(R (R Z5333 u90 90) u112 112),Z1946,Z1946⟩,⟨(R u117 Z2848 117),Z6450,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4036 u78 78) u120 120),Z7646,(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4888 u78 78) u112 112),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2174 106),(R Z5569 u112 112),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3085,Z6738,Z3085,Z3085⟩⟩,⟨⟨Z669,(R Z4267 u90 90),(R Z7824 u111 111),Z669⟩,⟨Z1507,Z5007,Z1507,Z1507⟩,⟨Z2407,Z5808,Z2407,Z2407⟩,⟨Z3331,Z6976,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3615,(R Z7296 u16 16),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R Z4679 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1808,(R (R Z5201 u90 90) u112 112),Z1808,Z1808⟩,⟨(R u53 Z2729 53),Z6186,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z251,Z3833,(R (R Z7471 u16 16) u111 111),Z251⟩,⟨Z1130,(R (R Z4787 u78 78) u90 90),Z1130,Z1130⟩,⟨Z1975,(R (R Z5369 u90 90) u120 120),Z1975,Z1975⟩,⟨(R u57 Z2926 57),Z6509,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z493,Z4098,(R Z7672 u64 64),Z493⟩,⟨(R u91 Z1374 91),Z4904,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2195,Z5662,Z2195,Z2195⟩,⟨Z3102,(R Z6805 u64 64),Z3102,Z3102⟩⟩,⟨⟨Z725,Z4376,Z725,Z725⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R Z5040 u112 112),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R (R Z2479 u16 16) u64 64),(R Z5850 u112 112),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3380,(R Z7021 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3671,(R Z7398 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),(R Z4712 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),(R Z5251 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2754 53),(R Z6309 u16 16),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z304,Z3876,Z7501,Z304⟩,⟨Z1161,(R (R Z4822 u78 78) u120 120),Z1161,Z1161⟩,⟨Z2007,(R Z5403 u90 90),Z2007,Z2007⟩,⟨(R u57 Z2955 57),Z6577,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4162 u112 112),(R (R Z7731 u64 64) u111 111),(R u4 Z554 4)⟩,⟨(R u91 Z1393 91),Z4934,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2239 u105 105),Z5706,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3200,Z6870,Z3200,Z3200⟩⟩,⟨⟨(R Z755 u111 111),Z4490,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u91 Z1592 91),Z5056,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2600,(R Z5870 u120 120),Z2600,Z2600⟩,⟨Z3427,(R Z7073 u16 16),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3727,(R Z7424 u16 16),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R Z4745 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1903 117),(R Z5297 u112 112),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,Z6362,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3986 u78 78) u90 90),Z7576,(R u4 Z346 4)⟩,⟨Z1198,(R (R Z4855 u78 78) u120 120),Z1198,Z1198⟩,⟨Z2042,Z5527,Z2042,Z2042⟩,⟨(R u121 Z3028 121),(R Z6661 u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z602,Z4218,(R Z7768 u64 64),Z602⟩,⟨Z1476,Z4973,Z1476,Z1476⟩,⟨(R u109 Z2330 109),Z5746,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R (R Z3258 u111 111) u125 125),(R Z6936 u16 16),(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z879,(R Z4538 u120 120),Z879,Z879⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5109,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2647,Z6006,Z2647,Z2647⟩,⟨Z3498,Z7159,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R Z7237 u64 64),(R u65 Z22 65)⟩,⟨(R Z943 u27 27),(R Z4656 u112 112),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1773,Z5180,Z1773,Z1773⟩,⟨Z2706,(R Z6110 u16 16),Z2706,Z2706⟩⟩,⟨⟨(R u65 Z213 65),Z3800,(R Z7451 u16 16),(R u65 Z213 65)⟩,⟨Z1116,(R Z4770 u78 78),Z1116,Z1116⟩,⟨Z1954,(R Z5338 u90 90),Z1954,Z1954⟩,⟨(R Z2881 u64 64),Z6462,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4048 u78 78),Z7650,(R u65 Z424 65)⟩,⟨Z1300,(R Z4892 u78 78),Z1300,Z1300⟩,⟨(R u106 Z2178 106),(R Z5577 u120 120),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3090,(R Z6749 u16 16),Z3090,Z3090⟩⟩,⟨⟨(R Z675 u16 16),(R (R Z4286 u90 90) u112 112),(R Z7836 u64 64),(R Z675 u16 16)⟩,⟨(R u32 Z1511 32),Z5011,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2411,Z5816,Z2411,Z2411⟩,⟨Z3339,(R Z6991 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3620,(R Z7301 u16 16),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),Z4690,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1816,Z5223,Z1816,Z1816⟩,⟨(R u117 Z2737 117),Z6210,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z270,Z3858,(R (R Z7476 u16 16) u111 111),Z270⟩,⟨Z1135,(R (R Z4793 u78 78) u90 90),Z1135,Z1135⟩,⟨Z1981,(R (R Z5383 u90 90) u112 112),Z1981,Z1981⟩,⟨(R u121 Z2932 121),Z6537,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z515,(R Z4108 u120 120),(R Z7677 u64 64),Z515⟩,⟨(R u91 Z1378 91),Z4915,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2207,Z5677,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6823,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z733,(R Z4396 u112 112),Z733,Z733⟩,⟨(R u32 Z1555 32),Z5044,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5856,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3386,(R Z7028 u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3680,(R Z7402 u16 16),(R u4 Z149 4)⟩,⟨(R u53 Z1030 53),Z4722,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1854 68),(R Z5261 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2758 53),(R Z6322 u16 16),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z322,Z3880,Z7510,Z322⟩,⟨Z1176,(R Z4838 u78 78),Z1176,Z1176⟩,⟨(R Z2024 u111 111),(R (R Z5408 u90 90) u120 120),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u121 Z2977 121),Z6606,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4168,(R Z7740 u64 64),(R u4 Z566 4)⟩,⟨Z1409,(R Z4940 u90 90),Z1409,Z1409⟩,⟨Z2248,Z5720,Z2248,Z2248⟩,⟨(R Z3207 u125 125),(R Z6883 u64 64),(R Z3207 u125 125),(R Z3207 u125 125)⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z4502,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u91 Z1596 91),(R Z5066 u112 112),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2608,Z5958,Z2608,Z2608⟩,⟨Z3445,(R (R Z7079 u16 16) u111 111),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3758,(R (R Z7431 u16 16) u111 111),(R u68 Z168 68)⟩,⟨Z1084,(R Z4749 u78 78),Z1084,Z1084⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5302,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u53 Z2810 53),Z6379,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4004 u78 78),Z7588,(R u68 Z365 68)⟩,⟨Z1209,(R (R Z4869 u78 78) u112 112),Z1209,Z1209⟩,⟨Z2050,Z5533,Z2050,Z2050⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6670 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z639,(R Z4227 u112 112),(R Z7791 u111 111),Z639⟩,⟨(R Z1495 u125 125),Z4977,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),Z5751,(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z6942 u16 16),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z888,Z4548,Z888,Z888⟩,⟨(R u65 Z1698 65),(R Z5131 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R Z6026 u64 64),Z2659,Z2659⟩,⟨Z3506,(R (R Z7171 u64 64) u111 111),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3589,Z7272,(R u65 Z26 65)⟩,⟨(R u91 Z954 91),(R Z4664 u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1789,Z5186,Z1789,Z1789⟩,⟨(R Z2715 u120 120),Z6130,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨Z225,Z3823,(R Z7457 u16 16),Z225⟩,⟨Z1120,(R (R Z4777 u78 78) u112 112),Z1120,Z1120⟩,⟨Z1965,(R (R Z5356 u90 90) u112 112),Z1965,Z1965⟩,⟨(R Z2885 u64 64),Z6471,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z440,Z4074,Z7654,Z440⟩,⟨Z1310,(R Z4896 u78 78),Z1310,Z1310⟩,⟨(R u106 (R Z2183 u105 105) 106),(R Z5581 u120 120),(R u106 (R Z2183 u105 105) 106),(R u106 (R Z2183 u105 105) 106)⟩,⟨Z3094,(R Z6783 u16 16),Z3094,Z3094⟩⟩,⟨⟨Z717,(R (R Z4298 u90 90) u120 120),(R Z7842 u64 64),Z717⟩,⟨(R u32 Z1515 32),(R Z5025 u120 120),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2421,(R Z5842 u112 112),Z2421,Z2421⟩,⟨Z3353,(R Z7000 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3639,(R Z7342 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R Z4696 u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1825 4),Z5229,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2742 117),(R Z6234 u16 16),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3862,(R (R Z7480 u16 16) u111 111),(R Z279 u78 78)⟩,⟨Z1146,(R (R Z4797 u78 78) u90 90),Z1146,Z1146⟩,⟨Z1988,(R Z5388 u90 90),Z1988,Z1988⟩,⟨(R u121 Z2943 121),Z6546,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z523,Z4118,(R Z7685 u111 111),Z523⟩,⟨(R u91 Z1385 91),Z4923,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2215,(R Z5690 u112 112),Z2215,Z2215⟩,⟨(R Z3180 u64 64),Z6839,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z739,(R Z4408 u120 120),Z739,Z739⟩,⟨(R u32 Z1562 32),Z5048,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5861,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,(R Z7036 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3686,(R (R Z7410 u16 16) u64 64),(R u4 Z155 4)⟩,⟨(R u117 Z1053 117),(R Z4733 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1862 68),(R Z5278 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2762 53),(R Z6334 u16 16),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z329,Z3884,Z7533,Z329⟩,⟨Z1180,(R (R Z4845 u78 78) u120 120),Z1180,Z1180⟩,⟨(R Z2028 u111 111),(R (R Z5413 u90 90) u120 120),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z3000 57),(R Z6626 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4182,Z7754,(R u68 Z581 68)⟩,⟨(R (R Z1446 u90 90) u96 96),(R Z4946 u90 90),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2268 u42 42),Z5724,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3230,(R Z6902 u16 16),Z3230,Z3230⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4518,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R Z1603 u96 96),Z5072,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2613,Z5974,Z2613,Z2613⟩,⟨Z3462,Z7112,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3763,(R Z7436 u16 16),(R u68 Z172 68)⟩,⟨Z1093,(R Z4754 u78 78),Z1093,Z1093⟩,⟨Z1924,(R Z5307 u120 120),Z1924,Z1924⟩,⟨(R u53 Z2820 53),Z6402,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4016 u78 78),(R Z7622 u64 64),(R u68 Z372 68)⟩,⟨(R Z1231 u120 120),(R Z4873 u78 78),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2077 u112 112) u120 120),Z5540,(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨Z3052,(R Z6686 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u109 Z645 109),(R Z4238 u120 120),(R Z7805 u111 111),(R u109 Z645 109)⟩,⟨(R Z1499 u125 125),(R Z4995 u112 112),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2363,(R (R Z5798 u112 112) u120 120),Z2363,Z2363⟩,⟨(R (R Z3313 u96 96) u112 112),Z6947,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R Z911 u90 90),(R Z4596 u112 112),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨Z1735,Z5147,Z1735,Z1735⟩,⟨Z2665,(R Z6042 u16 16),Z2665,Z2665⟩,⟨Z3531,(R Z7190 u16 16),Z3531,Z3531⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39184 ok39184)
