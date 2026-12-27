import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s39255 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3326211) (lf 103364830920736) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1035926879268028468) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685090977) (lf 8855274919476792344620) (lf 12685090977) (lf 12685090977)) (node (lf 107598678058756990325784612) (lf 1022413883442593828) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1646737) (lf 3227961) (lf 972891874627551294) (lf 1646737)) (node (lf 1417261) (lf 1144039658738401380) (lf 1417261) (lf 1417261)) (node (lf 15638143177) (lf 9298276004821570879540) (lf 15638143177) (lf 15638143177)) (node (lf 1007725) (lf 16846028880) (lf 1007725) (lf 1007725))) (node (node (lf 14027071633) (lf 3359083) (lf 14027071633) (lf 14027071633)) (node (lf 11879686313) (lf 1026919677798285340) (lf 11879686313) (lf 11879686313)) (node (lf 132505178595473) (lf 1144052852273938522) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129454063665) (lf 82472901722126) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 85232590831888008332066826) (lf 126452763508764) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524279119913) (lf 94564040146974) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426882073) (lf 1022407285298987028) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147479) (lf 999902481301864468) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1204359) (lf 3211535) (lf 96768029491236) (lf 1204359)) (node (lf 10847144904496058220550) (lf 1008919575154917454) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8338874188302428700867) (lf 9298239971626505338924) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 1022435873809694758) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11476787339) (lf 3227973) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577765) (lf 1135043454465704056) (lf 130304007577765) (lf 130304007577765)) (node (lf 15906414733) (lf 8855464078357723643962) (lf 15906414733) (lf 15906414733)) (node (lf 1958091) (lf 78074720927756) (lf 1958091) (lf 1958091))) (node (node (lf 14161240211) (lf 3424633) (lf 14161240211) (lf 14161240211)) (node (lf 12148170899) (lf 963883575726948380) (lf 12148170899) (lf 12148170899)) (node (lf 1728659) (lf 9372026979807314968678) (lf 1728659) (lf 1728659)) (node (lf 1085497268139327664) (lf 8560081961807954444302) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 4093878299) (lf 95660598870021) (lf 4093878299) (lf 4093878299)) (node (lf 16711622837) (lf 963872580610506782) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930377) (lf 1022407285433204758) (lf 136904298930377) (lf 136904298930377)) (node (lf 13872496543863466164312) (lf 8559982887014198624278) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1613957) (lf 3326231) (lf 11140579366) (lf 1613957)) (node (lf 7046766629) (lf 1117010364392734806) (lf 7046766629) (lf 7046766629)) (node (lf 98531217785703672605851654) (lf 8486511175887282241582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 1022435875017654328) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 25840603750411) (lf 3260753) (lf 25840603750411) (lf 25840603750411)) (node (lf 34637770711055) (lf 138546786844700) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912858267791) (lf 1135020364117262414) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980517101) (lf 6936696424625011425292) (lf 16980517101) (lf 16980517101))) (node (node (lf 118207768879251) (lf 3441023) (lf 118207768879251) (lf 118207768879251)) (node (lf 93091568025196665124454420) (lf 1144031961552699420) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 1022420478901846028) (lf 1761367) (lf 1761367)) (node (lf 2007219) (lf 999917874062229518) (lf 2007219) (lf 2007219))) (node (node (lf 34636831121423) (lf 963864887183458348) (lf 34636831121423) (lf 34636831121423)) (node (lf 1126003273486385306) (lf 123151745499166) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1144037465621446862) (lf 1022408385213284378) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1121530463204868280) (lf 118757322850326) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 598033) (lf 3227943) (lf 122058139222072) (lf 598033)) (node (lf 3959791659) (lf 1035951068523839584) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 9298086853637220974644) (lf 7047028807) (lf 7047028807)) (node (lf 132506789404841) (lf 127558583386174) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473615) (lf 3539291) (lf 3288473615) (lf 3288473615)) (node (lf 1450033) (lf 837765192095219740) (lf 1450033) (lf 1450033)) (node (lf 62127843434569) (lf 9372026971011221946454) (lf 62127843434569) (lf 62127843434569)) (node (lf 7449927727) (lf 8560181039900245147660) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805780631) (lf 98964972404764) (lf 10805780631) (lf 10805780631)) (node (lf 9002857884217955877012) (lf 1117018059967332380) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976631447) (lf 1022407284896333838) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566565) (lf 999887088138846228) (lf 8389566565) (lf 8389566565))) (node (node (lf 10625756950164750401552) (lf 1080959575597105157) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 12685107373) (lf 1135033558256893982) (lf 12685107373) (lf 12685107373)) (node (lf 1013431976446263456) (lf 1022408385615937568) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2089087) (lf 103364428267546) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 548871) (lf 3178761) (lf 10737926176) (lf 548871)) (node (lf 99517413531813) (lf 1116991671687872519) (lf 99517413531813) (lf 99517413531813)) (node (lf 12617973936) (lf 927836087278747692) (lf 12617973936) (lf 12617973936)) (node (lf 128108474179749) (lf 1022424878559035428) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 7379454317793767374980) (lf 3359035) (lf 15570108478) (lf 7379454317793767374980)) (node (lf 59926672416781) (lf 1135033558256893957) (lf 59926672416781) (lf 59926672416781)) (node (lf 6107521035) (lf 8855364999165921312826) (lf 6107521035) (lf 6107521035)) (node (lf 909355) (lf 16846094424) (lf 909355) (lf 909355))) (node (node (lf 1543675923) (lf 3375473) (lf 1543675923) (lf 1543675923)) (node (lf 16174686377) (lf 1135006070465789980) (lf 16174686377) (lf 16174686377)) (node (lf 15101206673) (lf 8855473106447699329120) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488242360368) (lf 84671925010446) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12483518602) (lf 131948911755271) (lf 12483518602) (lf 12483518602)) (node (lf 11511308765289616048152) (lf 95663551791134) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15101272279) (lf 1022420479438716948) (lf 15101272279) (lf 15101272279)) (node (lf 17114800375) (lf 9932619796) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1335443) (lf 3326223) (lf 103365099356196) (lf 1335443)) (node (lf 11745419427) (lf 1080977169327194190) (lf 11745419427) (lf 11745419427)) (node (lf 1459221259681832964) (lf 9372080991117006307372) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 128108608413863) (lf 124806381420592) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 7453250302387237781643) (lf 3211591) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884133) (lf 94560953024540) (lf 130304812884133) (lf 130304812884133)) (node (lf 129756332376204) (lf 9372026955618059157562) (lf 129756332376204) (lf 129756332376204)) (node (lf 2056395) (lf 6493920523659648335884) (lf 2056395) (lf 2056395))) (node (node (lf 10182728842672787832836) (lf 3187075) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12550824099) (lf 1035941170838618140) (lf 12550824099) (lf 12550824099)) (node (lf 14564352149) (lf 9298276037806919712880) (lf 14564352149) (lf 14564352149)) (node (lf 958515) (lf 101164599672846) (lf 958515) (lf 958515))) (node (node (lf 33537319477261) (lf 6040043525) (lf 33537319477261) (lf 33537319477261)) (node (lf 34638710399003) (lf 1080966172666970142) (lf 34638710399003) (lf 34638710399003)) (node (lf 6107521051) (lf 1022420479572934678) (lf 6107521051) (lf 6107521051)) (node (lf 13872496542763149099064) (lf 999887088273063958) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 319495) (lf 3178785) (lf 101166881374256) (lf 319495)) (node (lf 11342766245) (lf 125353386082394) (lf 11342766245) (lf 11342766245)) (node (lf 118211393151171) (lf 9298239972726016966702) (lf 118211393151171) (lf 118211393151171)) (node (lf 62129454227529) (lf 16845832248) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81605370651179753903570950) (lf 3473751) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 97318524510375) (lf 837764092583575580) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439695047) (lf 8855473096552094679118) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941733) (lf 87970325725196) (lf 1941733) (lf 1941733))) (node (node (lf 1253401) (lf 113258757996549) (lf 1253401) (lf 1253401)) (node (lf 103915996995733) (lf 131948912263196) (lf 103915996995733) (lf 103915996995733)) (node (lf 12618104419557713788998) (lf 1022435872064864268) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023603) (lf 5903633724897170210836) (lf 2023603) (lf 2023603))) (node (node (lf 34636696838159) (lf 1035922481221517356) (lf 34636696838159) (lf 34636696838159)) (node (lf 33539064504365) (lf 136347495645214) (lf 33539064504365) (lf 33539064504365)) (node (lf 1144037465621446862) (lf 1130506870898262042) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 1007675) (lf 720660606935629850) (lf 1007675) (lf 1007675)))) (node (node (node (lf 79791760605869320014184452) (lf 3440941) (lf 118759604551736) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 1135030260326170720) (lf 3959775267) (lf 3959775267)) (node (lf 5973352521) (lf 1135006070466101300) (lf 5973352521) (lf 5973352521)) (node (lf 132506789388457) (lf 15235317828) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5435957261) (lf 3514795) (lf 5435957261) (lf 5435957261)) (node (lf 62125695688721) (lf 1008901980485435420) (lf 62125695688721) (lf 62125695688721)) (node (lf 12396644407632502259728) (lf 1117015860944044122) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16175194343) (lf 14899314700) (lf 16175194343) (lf 16175194343))) (node (node (lf 12416393365) (lf 102263507337244) (lf 12416393365) (lf 12416393365)) (node (lf 12416508055) (lf 1117019159478976540) (lf 12416508055) (lf 12416508055)) (node (lf 135804653068439) (lf 1022420479036063758) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712114405) (lf 738671706910261268) (lf 16712114405) (lf 16712114405))) (node (node (lf 2617548835) (lf 1135002772535476270) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021037) (lf 1144052852273938462) (lf 139100906021037) (lf 139100906021037)) (node (lf 827491) (lf 1130506871300915232) (lf 827491) (lf 827491)) (node (lf 1720444884832075838) (lf 10335272986) (lf 1720444884832075838) (lf 1720444884832075838))))) (node (node (node (node (lf 286739) (lf 3293449) (lf 114359947362336) (lf 286739)) (node (lf 8412490009117514285188) (lf 1008908580038639674) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 103366442483872) (lf 1026915279752085548) (lf 103366442483872) (lf 103366442483872)) (node (lf 9003056068993060733092) (lf 124809469263908) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 2885787659) (lf 3506491) (lf 14899789894) (lf 2885787659)) (node (lf 90673421238057828838834188) (lf 1135039055815114757) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198019) (lf 1035930175722438714) (lf 13893198019) (lf 13893198019)) (node (lf 109412288176133264657432618) (lf 2056414) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10134659219) (lf 3482023) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 102260621656092) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906933904) (lf 9298194966416557129828) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507057856689) (lf 999887087736193038) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 18143888236557) (lf 138546786828293) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416622745) (lf 837768490630152222) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509769) (lf 1022435872601735188) (lf 123709622509769) (lf 123709622509769)) (node (lf 17114783975) (lf 118757188632596) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1089541) (lf 3277077) (lf 11006361636) (lf 1089541)) (node (lf 8486285992611741450374) (lf 1008923973201428566) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369576645) (lf 837765194242801710) (lf 15369576645) (lf 15369576645)) (node (lf 9076870068535266394278) (lf 124809469362224) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9887652990688889487364) (lf 3359055) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707655931444491223180) (lf 113254932398108) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523139655) (lf 8412679181188222074958) (lf 44535523139655) (lf 44535523139655)) (node (lf 1941613) (lf 81373255860236) (lf 1941613) (lf 1941613))) (node (node (lf 12147925139) (lf 3416479) (lf 12147925139) (lf 12147925139)) (node (lf 33538661834789) (lf 1144027563506122780) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443449493) (lf 1022398488668962828) (lf 16443449493) (lf 16443449493)) (node (lf 811091) (lf 122055320649742) (lf 811091) (lf 811091))) (node (node (lf 1946329101) (lf 138546786844677) (lf 1946329101) (lf 1946329101)) (node (lf 94905178124558541550665754) (lf 1080977167783411742) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389353501) (lf 1022435872735952918) (lf 8389353501) (lf 8389353501)) (node (lf 136905641238745) (lf 96767089967126) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1368199) (lf 3326241) (lf 107763951239216) (lf 1368199)) (node (lf 11879653541) (lf 131950321729626) (lf 11879653541) (lf 11879653541)) (node (lf 8486430125394151096454) (lf 837768492777685044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66528037642281) (lf 124809469460540) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 783705509597364358) (lf 3227993) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403519221903) (lf 1008900880973791260) (lf 131403519221903) (lf 131403519221903)) (node (lf 131406606491791) (lf 1080981565830021206) (lf 131406606491791) (lf 131406606491791)) (node (lf 1941677) (lf 747674508118507532) (lf 1941677) (lf 1941677))) (node (node (lf 5972893719) (lf 138547391594503) (lf 5972893719) (lf 5972893719)) (node (lf 101716973625493) (lf 1026943867054456860) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441748119) (lf 16845471756) (lf 119311441748119) (lf 119311441748119)) (node (lf 1859795) (lf 5903651739295679725588) (lf 1859795) (lf 1859795))) (node (node (lf 53328528793625) (lf 1144008872278605868) (lf 53328528793625) (lf 53328528793625)) (node (lf 68723570860077) (lf 1080987063388209182) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510288929) (lf 1022435873004388378) (lf 6510288929) (lf 6510288929)) (node (lf 2072701) (lf 90170288537626) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1384583) (lf 3457327) (lf 12616974396) (lf 1384583)) (node (lf 12550774955) (lf 1035953267547095140) (lf 12550774955) (lf 12550774955)) (node (lf 14027399367) (lf 9150611980239078457396) (lf 14027399367) (lf 14027399367)) (node (lf 9150666052579048063176) (lf 124809469542470) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9731956877) (lf 3457381) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914660876304) (lf 1116988373152940060) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14027448521) (lf 1080989262411497562) (lf 14027448521) (lf 14027448521)) (node (lf 17114718439) (lf 999880490666328078) (lf 17114718439) (lf 17114718439))) (node (node (lf 14564139161) (lf 117653515763719) (lf 14564139161) (lf 14564139161)) (node (lf 16577257623) (lf 1135039055815114780) (lf 16577257623) (lf 16577257623)) (node (lf 9076798002144061571222) (lf 124809469083662) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2072821) (lf 747678906165018644) (lf 2072821) (lf 2072821))) (node (node (lf 11476967587) (lf 927840488210939956) (lf 11476967587) (lf 11476967587)) (node (lf 139100905971885) (lf 6862999537914772619308) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876195) (lf 1022431475360464928) (lf 1876195) (lf 1876195)) (node (lf 140204511772894) (lf 118757591285786) (lf 140204511772894) (lf 140204511772894))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 127554087092256) (lf 1204357)) (node (lf 1368103) (lf 1135009369605242938) (lf 1368103) (lf 1368103)) (node (lf 5570617411) (lf 9298185928430976794668) (lf 5570617411) (lf 5570617411)) (node (lf 61029808136231) (lf 1022420480646676518) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403029131) (lf 3350935) (lf 127557308317776) (lf 10403029131)) (node (lf 95119232770189) (lf 1144046255204073477) (lf 95119232770189) (lf 95119232770189)) (node (lf 13624713357) (lf 1144016568389943354) (lf 13624713357) (lf 13624713357)) (node (lf 1941707) (lf 6124958620587021942796) (lf 1941707) (lf 1941707))) (node (node (lf 10403111059) (lf 3473779) (lf 10403111059) (lf 10403111059)) (node (lf 3959840787) (lf 1080966172666970140) (lf 3959840787) (lf 3959840787)) (node (lf 6107586627) (lf 9298276031209849946212) (lf 6107586627) (lf 6107586627)) (node (lf 1085498367919587504) (lf 90169483231246) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 33537051025429) (lf 139646903238684) (lf 33537051025429) (lf 33537051025429)) (node (lf 2039993) (lf 1035926877187244062) (lf 2039993) (lf 2039993)) (node (lf 16711950553) (lf 1022401787874983958) (lf 16711950553) (lf 16711950553)) (node (lf 2023655) (lf 6493947550754970746902) (lf 2023655) (lf 2023655)))) (node (node (node (lf 565253) (lf 3211543) (lf 127554355527716) (lf 565253)) (node (lf 3825541159) (lf 1035945570965700694) (lf 3825541159) (lf 3825541159)) (node (lf 56630151028807) (lf 8265105211006091182126) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908841) (lf 1022420481854636088) (lf 1908841) (lf 1908841))) (node (node (lf 11611021453) (lf 3490127) (lf 11611021453) (lf 11611021453)) (node (lf 1433647) (lf 125351036698652) (lf 1433647) (lf 1433647)) (node (lf 12322920480632667160590) (lf 1026933971449757774) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389501029) (lf 693631312589963276) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256524826167014998022) (lf 3539325) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 31339638464533) (lf 1035945568885194780) (lf 31339638464533) (lf 31339638464533)) (node (lf 134154915823764) (lf 1022407284762116108) (lf 134154915823764) (lf 134154915823764)) (node (lf 2023669) (lf 8560181040999756775438) (lf 2023669) (lf 2023669))) (node (node (lf 18144022454287) (lf 783720902088310828) (lf 18144022454287) (lf 18144022454287)) (node (lf 103916399648923) (lf 1026938369496236062) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025162959) (lf 16845553686) (lf 123710025162959) (lf 123710025162959)) (node (lf 1121531563521933496) (lf 1044917583901868054) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 335879) (lf 3260709) (lf 14899609648) (lf 335879)) (node (lf 15637815465) (lf 139646903238746) (lf 15637815465) (lf 15637815465)) (node (lf 1646665) (lf 9297996781644673400884) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 16845865020) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 927837190347636870) (lf 3391835) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 8781442908838841073806) (lf 1116987273641295900) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8781650092566125297806) (lf 8855473100950141190230) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211023) (lf 96766418878476) (lf 7584211023) (lf 7584211023))) (node (node (lf 3825475609) (lf 94566925828124) (lf 3825475609) (lf 3825475609)) (node (lf 6936804533563976614036) (lf 1135030259721961500) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804250415303) (lf 1022401787338113038) (lf 135804250415303) (lf 135804250415303)) (node (lf 2007157) (lf 84672327663636) (lf 2007157) (lf 2007157))) (node (node (lf 87046200935750735069642768) (lf 1008901982968873006) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 68723570810909) (lf 1117018059967332382) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025179297) (lf 1044959918455324698) (lf 123710025179297) (lf 123710025179297)) (node (lf 1139548161054703804) (lf 96767358402586) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1384581) (lf 3424565) (lf 118759872987196) (lf 1384581)) (node (lf 11745452171) (lf 1117018059967332359) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 9371981916323250487348) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579047833768) (lf 1022435876628267088) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 10805715085) (lf 3424615) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849705) (lf 927840484519739420) (lf 132503030849705) (lf 132503030849705)) (node (lf 123709085573321) (lf 1135039055815114842) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718383) (lf 5903633721598635327502) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738724379) (lf 125353251864604) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107986675349635222) (lf 1144052852273938460) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1777753) (lf 16845488142) (lf 1777753) (lf 1777753)) (node (lf 2007221) (lf 828743699457835028) (lf 2007221) (lf 2007221))) (node (node (lf 55528357437477) (lf 1008905281503756340) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216705567) (lf 9297969755648862617644) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 1044959918857977888) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 7674638256163890004000) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 936836688792502304) (lf 548869)) (node (lf 99517413499043) (lf 1035926879402246196) (lf 99517413499043) (lf 99517413499043)) (node (lf 12685025441) (lf 9150422824656682041388) (lf 12685025441) (lf 12685025441)) (node (lf 107598678076771388835266596) (lf 1022418281489170468) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1384601) (lf 3277113) (lf 13959299134) (lf 1384601)) (node (lf 33538393350181) (lf 1080990361923141637) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 9372062981116543303732) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 124809469689944) (lf 893003) (lf 893003))) (node (node (lf 14027202705) (lf 3391851) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833321) (lf 1035926877187244060) (lf 132503030833321) (lf 132503030833321)) (node (lf 15101206729) (lf 8486529217773582450784) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488510992464) (lf 6125012664882062114830) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 102264984453258) (lf 126450682527751) (lf 102264984453258) (lf 102264984453258)) (node (lf 66524279119897) (lf 1135001672419213342) (lf 66524279119897) (lf 66524279119897)) (node (lf 12691792317210438467608) (lf 1022408384810631188) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800679) (lf 8560136008302017871892) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1204363) (lf 3244303) (lf 828752495550857252) (lf 1204363)) (node (lf 10847144907794660253702) (lf 1008919575289135182) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1613893) (lf 9372026947921477763116) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 124809469280294) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 13624270987) (lf 3260741) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 1135043454599921784) (lf 103915728511117) (lf 103915728511117)) (node (lf 129756332376260) (lf 9298185936127558189114) (lf 129756332376260) (lf 129756332376260)) (node (lf 1958059) (lf 5682263784414951669772) (lf 1958059) (lf 1958059))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1532083) (lf 113255738097692) (lf 1532083) (lf 1532083)) (node (lf 14430134467) (lf 9298276032309361573990) (lf 14430134467) (lf 14430134467)) (node (lf 974965) (lf 96766553096206) (lf 974965) (lf 974965))) (node (node (lf 18143888187405) (lf 98964972404766) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622825) (lf 102260621656094) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930329) (lf 1022408384944848918) (lf 136904298930329) (lf 136904298930329)) (node (lf 13872496543863466164280) (lf 84672461881366) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1105927) (lf 3162395) (lf 14899527718) (lf 1105927)) (node (lf 3825606697) (lf 1135024762768031830) (lf 3825606697) (lf 3825606697)) (node (lf 98531217821732469624815622) (lf 8855446057362144362542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129454243881) (lf 124809469427768) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 43433863536651) (lf 3293521) (lf 43433863536651) (lf 43433863536651)) (node (lf 91277957943850287122169894) (lf 139646432690204) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131406606508239) (lf 8855446074954330406990) (lf 131406606508239) (lf 131406606508239)) (node (lf 1974509) (lf 720652910354235404) (lf 1974509) (lf 1974509))) (node (node (lf 14429659287) (lf 3473791) (lf 14429659287) (lf 14429659287)) (node (lf 93091568025198314593222676) (lf 123151745499164) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587207) (lf 124803965501452) (lf 48934106587207) (lf 48934106587207)) (node (lf 2056439) (lf 118756785979406) (lf 2056439) (lf 2056439))) (node (node (lf 17044242358287) (lf 94566926204972) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224218816401005428890) (lf 125351037190174) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123160269340878) (lf 1022413882771505178) (lf 123160269340878) (lf 123160269340878)) (node (lf 1024123) (lf 14899396630) (lf 1024123) (lf 1024123)))) (node (node (node (lf 335897) (lf 3260711) (lf 12348538936) (lf 335897)) (node (lf 3154468899) (lf 1035951068658057312) (lf 3154468899) (lf 3154468899)) (node (lf 5436416069) (lf 8855401024664405458996) (lf 5436416069) (lf 5436416069)) (node (lf 136904835915977) (lf 811070) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5435957263) (lf 3244381) (lf 5435957263) (lf 5435957263)) (node (lf 26941189365801) (lf 927837185984806940) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192783) (lf 9298276023513268551766) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 108861046964236) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416393367) (lf 98959536390151) (lf 12416393367) (lf 12416393367)) (node (lf 9002857885867424645268) (lf 1135032458745249820) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 1022408384407977998) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566517) (lf 87970862596116) (lf 8389566517) (lf 8389566517))) (node (node (lf 15100813465) (lf 1080959577006932014) (lf 15100813465) (lf 15100813465)) (node (lf 16980091067) (lf 1135039055815114782) (lf 16980091067) (lf 16980091067)) (node (lf 123709958062240) (lf 1022413883174158368) (lf 123709958062240) (lf 123709958062240)) (node (lf 1720444884832141422) (lf 936833390257618970) (lf 1720444884832141422) (lf 1720444884832141422))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 107762877497376) (lf 155659)) (node (lf 125906229469349) (lf 1135006071070359604) (lf 125906229469349) (lf 125906229469349)) (node (lf 12617973920) (lf 8855364991469339918380) (lf 12617973920) (lf 12617973920)) (node (lf 9003074085041039229124) (lf 1022425978070679588) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 1138699) (lf 3391803) (lf 14899773508) (lf 1138699)) (node (lf 33538124849165) (lf 1135033558861054054) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695947) (lf 9298086856935755857978) (lf 1695947) (lf 1695947)) (node (lf 811083) (lf 127558584352872) (lf 811083) (lf 811083))) (node (node (lf 1812111379) (lf 3408241) (lf 1812111379) (lf 1812111379)) (node (lf 16174686353) (lf 1144013269854748700) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 9298240000213807661152) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 6493974567954688507918) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 102264984453258) (lf 136348368306204) (lf 102264984453258) (lf 102264984453258)) (node (lf 1405189058262794264) (lf 1035923578652311582) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14564384969) (lf 124804502372372) (lf 14564384969) (lf 14564384969)) (node (lf 16712130791) (lf 107762072190996) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597587) (lf 3178773) (lf 936838887815757860) (lf 1597587)) (node (lf 127005338427555) (lf 1135020364721520718) (lf 127005338427555) (lf 127005338427555)) (node (lf 1614019) (lf 6862999539014284247086) (lf 1614019) (lf 1614019)) (node (lf 131407143297191) (lf 1022425978875985968) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 3260743) (lf 1155085) (lf 1155085)) (node (lf 130303739076749) (lf 95660598870044) (lf 130303739076749) (lf 130303739076749)) (node (lf 129755929673868) (lf 9298276008120105762874) (lf 129755929673868) (lf 129755929673868)) (node (lf 2056363) (lf 6936642381429482881036) (lf 2056363) (lf 2056363))) (node (node (lf 10182836929063844724740) (lf 3219847) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12550824083) (lf 1080977167783411740) (lf 12550824083) (lf 12550824083)) (node (lf 14161584277) (lf 9372081028500401651824) (lf 14161584277) (lf 14161584277)) (node (lf 974947) (lf 8560136005003482988558) (lf 974947) (lf 974947))) (node (node (lf 2214830093) (lf 9060433950) (lf 2214830093) (lf 2214830093)) (node (lf 33539064487963) (lf 1135009369000722462) (lf 33539064487963) (lf 33539064487963)) (node (lf 12765696388194831515674) (lf 124804636590102) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 136905775456473) (lf 87970996813846) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 581639) (lf 3211553) (lf 8560136023695180660784) (lf 581639)) (node (lf 11879653543) (lf 126450683035653) (lf 11879653543) (lf 11879653543)) (node (lf 127008023044291) (lf 9372026949020989390894) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227497) (lf 1022425979681292348) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81605370723237347941498886) (lf 3490135) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524510351) (lf 927836086473162780) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439694991) (lf 9298239990318203011150) (lf 122609439694991) (lf 122609439694991)) (node (lf 15906676909) (lf 6936714439023520940044) (lf 15906676909) (lf 15906676909))) (node (node (lf 1677910037) (lf 125353386082309) (lf 1677910037) (lf 1677910037)) (node (lf 99517816152213) (lf 136347495645212) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788950) (lf 124809469067276) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2056419) (lf 6789077440436839301140) (lf 2056419) (lf 2056419))) (node (node (lf 10551816850933027127310) (lf 1080958477495304236) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 33539064504349) (lf 138546787336222) (lf 33539064504349) (lf 33539064504349)) (node (lf 139652943757518) (lf 137999044558874) (lf 139652943757518) (lf 139652943757518)) (node (lf 2072827) (lf 999887088541499418) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1106053) (lf 3457325) (lf 14899675192) (lf 1106053)) (node (lf 3959775243) (lf 1144037459580928096) (lf 3959775243) (lf 3959775243)) (node (lf 7047094345) (lf 9298167918430513791028) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 16845930564) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3288604689) (lf 3375461) (lf 3288604689) (lf 3288604689)) (node (lf 62125695672337) (lf 1026916379263352860) (lf 62125695672337) (lf 62125695672337)) (node (lf 12396716465226540187664) (lf 1135030259721961562) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114734831) (lf 127552744914956) (lf 17114734831) (lf 17114734831))) (node (node (lf 14563877013) (lf 113254932381701) (lf 14563877013) (lf 14563877013)) (node (lf 16577405095) (lf 1135033558256893980) (lf 16577405095) (lf 16577405095)) (node (lf 135804116066455) (lf 1022425976594284558) (lf 135804116066455) (lf 135804116066455)) (node (lf 2040053) (lf 999889287162134548) (lf 2040053) (lf 2040053))) (node (node (lf 2886000675) (lf 1135002772669693998) (lf 2886000675) (lf 2886000675)) (node (lf 12685058221) (lf 783720899202629676) (lf 12685058221) (lf 12685058221)) (node (lf 843875) (lf 124805307678752) (lf 843875) (lf 843875)) (node (lf 14093884496544902529086) (lf 107762474844186) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 548883) (lf 3326217) (lf 999917875270189088) (lf 548883)) (node (lf 8412526037914533249156) (lf 1026922978548154426) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 1080958476085837868) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 1044959919126413348) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5033271307) (lf 3522875) (lf 127556637229126) (lf 5033271307)) (node (lf 97318390292645) (lf 1135039056419192944) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 1080966172667232314) (lf 13893197963) (lf 13893197963)) (node (lf 1958125) (lf 15571116136) (lf 1958125) (lf 1958125))) (node (node (lf 10403094675) (lf 3359091) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 1008908577555300380) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 9371981942711529554020) (lf 1728595) (lf 1728595)) (node (lf 132507057660081) (lf 87970459942926) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 33537319477275) (lf 138547391594524) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622837) (lf 963869282075574302) (lf 16711622837) (lf 16711622837)) (node (lf 136904298930391) (lf 124809469132820) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114783959) (lf 1044957169273602068) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 106501) (lf 3293461) (lf 8560181053094384680996) (lf 106501)) (node (lf 1384489) (lf 1008923973335646294) (lf 1384489) (lf 1384489)) (node (lf 15369576645) (lf 8855274920576303972398) (lf 15369576645) (lf 15369576645)) (node (lf 8781695141208057757862) (lf 1044959919931719728) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 9887652997286160605188) (lf 3408207) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8707709976289488486540) (lf 117653515780124) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 8486466157483194499150) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194661) (lf 82472767504396) (lf 7584194661) (lf 7584194661))) (node (node (lf 12147957909) (lf 3441021) (lf 12147957909) (lf 12147957909)) (node (lf 29140480991253) (lf 117653784674332) (lf 29140480991253) (lf 29140480991253)) (node (lf 16443285653) (lf 1022399588180606988) (lf 16443285653) (lf 16443285653)) (node (lf 811059) (lf 1044913185855356942) (lf 811059) (lf 811059))) (node (node (lf 4093878293) (lf 138546786844679) (lf 4093878293) (lf 4093878293)) (node (lf 94905178124558541550600218) (lf 1135020364117164062) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389402653) (lf 124809469149206) (lf 8389402653) (lf 8389402653)) (node (lf 136905641238713) (lf 101165136543766) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1630343) (lf 3178789) (lf 108863462883376) (lf 1630343)) (node (lf 12416524453) (lf 131950455947354) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 8264979113515059462196) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 108807751456828358694338600) (lf 138003608993852) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 927820697673220230) (lf 3277145) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 96218744414351) (lf 1026915279751708700) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297862) (lf 1117010363385856086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 792710504392294412) (lf 1957999) (lf 1957999))) (node (node (lf 2214797333) (lf 2013495301) (lf 2214797333) (lf 2214797333)) (node (lf 134702591025317) (lf 1035951066443415580) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881991) (lf 1022398488803180558) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859763) (lf 6936669407425293664276) (lf 1859763) (lf 1859763))) (node (node (lf 53328528793617) (lf 810743599364210734) (lf 53328528793617) (lf 53328528793617)) (node (lf 68723570860061) (lf 1135030259721961502) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510223393) (lf 1130522264061280282) (lf 6510223393) (lf 6510223393)) (node (lf 8389500989) (lf 747682204699901978) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1646727) (lf 3211569) (lf 107764756545596) (lf 1646727)) (node (lf 11611234443) (lf 1035953267681312868) (lf 11611234443) (lf 11611234443)) (node (lf 14564270279) (lf 9371972909123995729972) (lf 14564270279) (lf 14564270279)) (node (lf 9150666052579048063144) (lf 1044959921408114758) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 10805715087) (lf 3539301) (lf 10805715087) (lf 10805715087)) (node (lf 11879702701) (lf 1135002771930857500) (lf 11879702701) (lf 11879702701)) (node (lf 15101206735) (lf 1135032458745249882) (lf 15101206735) (lf 15101206735)) (node (lf 16040911055) (lf 8559955861018387841038) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 117656804573212) (lf 1269787) (lf 1269787)) (node (lf 101167016493206) (lf 1144046255204073500) (lf 101167016493206) (lf 101167016493206)) (node (lf 9076770979996205891734) (lf 138003608616974) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 792714902438805524) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013838499) (lf 927840488345157684) (lf 12013838499) (lf 12013838499)) (node (lf 1135011022429913260) (lf 8264952087519248678956) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1892579) (lf 1022435873407041568) (lf 1892579) (lf 1892579)) (node (lf 140204511707358) (lf 14899429402) (lf 140204511707358) (lf 140204511707358))))) (node (node (node (node (lf 1335429) (lf 3260685) (lf 6936768495413189017636) (lf 1335429)) (node (lf 56628003282983) (lf 1144016568860000314) (lf 56628003282983) (lf 56628003282983)) (node (lf 13356277955) (lf 9371972904725949218860) (lf 13356277955) (lf 13356277955)) (node (lf 65427854647335) (lf 124805710331942) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 11476770955) (lf 3547567) (lf 14899937368) (lf 11476770955)) (node (lf 103915460059277) (lf 1144046255673950320) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906513093) (lf 8855446063959214129210) (lf 15906513093) (lf 15906513093)) (node (lf 1941675) (lf 6493893502061884063756) (lf 1941675) (lf 1941675))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 1482931) (lf 1116994970222805020) (lf 1482931) (lf 1482931)) (node (lf 6107586579) (lf 9372063007504822370404) (lf 6107586579) (lf 6107586579)) (node (lf 8892402629997261095088) (lf 8560036925811680657422) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1946378261) (lf 139646432673799) (lf 1946378261) (lf 1946378261)) (node (lf 16711622809) (lf 1080962874132037662) (lf 16711622809) (lf 16711622809)) (node (lf 15101272217) (lf 1130488178931875862) (lf 15101272217) (lf 15101272217)) (node (lf 2023639) (lf 693636810148102166) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1155205) (lf 3227927) (lf 96768163708966) (lf 1155205)) (node (lf 7046766631) (lf 1035945571099918422) (lf 7046766631) (lf 7046766631)) (node (lf 47834057990211) (lf 8855401021365870575662) (lf 47834057990211) (lf 47834057990211)) (node (lf 62129454243941) (lf 124806918291512) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 774698310208405636) (lf 3178833) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 34637904994343) (lf 126450682544156) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858300559) (lf 1035941170838716494) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693613) (lf 999883789067042828) (lf 7315693613) (lf 7315693613))) (node (node (lf 84023517438318590189256710) (lf 3359103) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 33538661720085) (lf 1080981565829988380) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098997070428668052) (lf 1022408384273760268) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2056437) (lf 108861181181966) (lf 2056437) (lf 2056437))) (node (node (lf 34636831121435) (lf 783720902222528556) (lf 34636831121435) (lf 34636831121435)) (node (lf 103916399583387) (lf 1080981565829988382) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202833862871) (lf 1022405086678351898) (lf 140202833862871) (lf 140202833862871)) (node (lf 1121531563521802424) (lf 10066837526) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 598023) (lf 3309861) (lf 127555160834096) (lf 598023)) (node (lf 15637881001) (lf 139647037456474) (lf 15637881001) (lf 15637881001)) (node (lf 4899528773) (lf 9371783757939645825076) (lf 4899528773) (lf 4899528773)) (node (lf 128108608659625) (lf 124808529051710) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1187857) (lf 3440987) (lf 1187857) (lf 1187857)) (node (lf 1071953480082866318) (lf 1135001672419213340) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 8781650092566125265038) (lf 9150621006130030886998) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584210991) (lf 101164465455116) (lf 7584210991) (lf 7584210991))) (node (node (lf 5972959257) (lf 95666437472284) (lf 5972959257) (lf 5972959257)) (node (lf 9002857885867424759972) (lf 1144037459110920220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 1130488178395004942) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599349) (lf 6789122476433113088020) (lf 8389599349) (lf 8389599349))) (node (node (lf 10625756950164884652056) (lf 1008901983103090734) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570745373) (lf 1135032458745249822) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025113761) (lf 15234973722) (lf 123710025113761) (lf 123710025113761)) (node (lf 139105000128700) (lf 101165404979226) (lf 139105000128700) (lf 139105000128700)))) (node (node (node (lf 1646725) (lf 3473717) (lf 14899707964) (lf 1646725)) (node (lf 12550758563) (lf 1135032459349426276) (lf 12550758563) (lf 12550758563)) (node (lf 15638012101) (lf 9150666023434607001652) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052578913616040) (lf 124809469624400) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11879456909) (lf 3457383) (lf 11879456909) (lf 11879456909)) (node (lf 11879702673) (lf 963869282075574300) (lf 11879702673) (lf 11879702673)) (node (lf 132505178595529) (lf 1144046255204073562) (lf 132505178595529) (lf 132505178595529)) (node (lf 16040714415) (lf 675618013592076302) (lf 16040714415) (lf 16040714415))) (node (node (lf 50031738740763) (lf 125351036682247) (lf 50031738740763) (lf 50031738740763)) (node (lf 135252279607446) (lf 810742494416699422) (lf 135252279607446) (lf 135252279607446)) (node (lf 53332287348809) (lf 1022399588717477908) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 8560117993903508357140) (lf 2023543) (lf 2023543))) (node (node (lf 55528894308389) (lf 1026919680013271092) (lf 55528894308389) (lf 55528894308389)) (node (lf 69823216607263) (lf 9371756731943835041836) (lf 69823216607263) (lf 69823216607263)) (node (lf 57731139018789) (lf 15235022880) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227907) (lf 96767761055776) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 972865486348337184) (lf 90119)) (node (lf 125905692565667) (lf 1080962875541815348) (lf 125905692565667) (lf 125905692565667)) (node (lf 12416589985) (lf 9297996777246626889772) (lf 12416589985) (lf 12416589985)) (node (lf 130307766132901) (lf 1022420480512458788) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1646745) (lf 3309881) (lf 14496235582) (lf 1646745)) (node (lf 26941055082509) (lf 1080990363332509798) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107553867) (lf 9372080995515052818484) (lf 6107553867) (lf 6107553867)) (node (lf 892971) (lf 1044959922616074328) (lf 892971) (lf 892971))) (node (node (lf 7674638256168252850316) (lf 3457387) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879686289) (lf 1080962874132037660) (lf 11879686289) (lf 11879686289)) (node (lf 16174948553) (lf 8855464099248444571744) (lf 16174948553) (lf 16174948553)) (node (lf 13577312605488510992432) (lf 693632412101591054) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10403070090) (lf 126452897726492) (lf 10403070090) (lf 10403070090)) (node (lf 1405154423310975000) (lf 927837185984806942) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 12691900403601495359512) (lf 1022413882368851988) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523800663) (lf 103364025614356) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1335435) (lf 3260687) (lf 101166076067876) (lf 1335435)) (node (lf 11745435815) (lf 1035941172919189582) (lf 11745435815) (lf 11745435815)) (node (lf 1459205866317692932) (lf 9298276000423524368428) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407277777063) (lf 1044959919260631078) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11476885643) (lf 3342661) (lf 11476885643) (lf 11476885643)) (node (lf 130304007577741) (lf 1144050653720461432) (lf 130304007577741) (lf 130304007577741)) (node (lf 114362766885004) (lf 9298194943326812946490) (lf 114362766885004) (lf 114362766885004)) (node (lf 1859787) (lf 5903624713299868942348) (lf 1859787) (lf 1859787))) (node (node (lf 1220629) (lf 3473785) (lf 1220629) (lf 1220629)) (node (lf 1466531) (lf 1008919572671741980) (lf 1466531) (lf 1466531)) (node (lf 14430134419) (lf 9372063008604333998182) (lf 14430134419) (lf 14430134419)) (node (lf 958563) (lf 999900281875922958) (lf 958563) (lf 958563))) (node (node (lf 33537319477269) (lf 113254932398085) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711622809) (lf 1008908577555300382) (lf 16711622809) (lf 16711622809)) (node (lf 9150593986187843141784) (lf 1022413882503069718) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543863466033208) (lf 6789122477532624715798) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 122887) (lf 3277083) (lf 127554489745446) (lf 122887)) (node (lf 7046832169) (lf 1144031962022789206) (lf 7046832169) (lf 7046832169)) (node (lf 118211393167559) (lf 9371954891426951331886) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500754985) (lf 1044959920468590648) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 43433863667727) (lf 3342673) (lf 43433863667727) (lf 43433863667727)) (node (lf 91277957943850287122169870) (lf 783720896249823260) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609573945487) (lf 9298167932724164952142) (lf 122609573945487) (lf 122609573945487)) (node (lf 16175177901) (lf 7674566187574735667212) (lf 16175177901) (lf 16175177901))) (node (node (lf 14429642899) (lf 3506559) (lf 14429642899) (lf 14429642899)) (node (lf 101716973740197) (lf 125351037190172) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106488855) (lf 1022425976460066828) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023651) (lf 14899331086) (lf 2023651) (lf 2023651))) (node (node (lf 34636696870935) (lf 1008900883457245228) (lf 34636696870935) (lf 34636696870935)) (node (lf 1126002723126591642) (lf 126450683035678) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 139653010940118) (lf 1022418280818081818) (lf 139653010940118) (lf 139653010940118)) (node (lf 1040507) (lf 127553416003606) (lf 1040507) (lf 1040507)))) (node (node (node (lf 598041) (lf 3309863) (lf 107764488110136) (lf 598041)) (node (lf 3959808043) (lf 1080987064797626464) (lf 3959808043) (lf 3959808043)) (node (lf 5973286981) (lf 1080962874132348980) (lf 5973286981) (lf 5973286981)) (node (lf 136905372803301) (lf 1859646) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2214731789) (lf 3277149) (lf 2214731789) (lf 2214731789)) (node (lf 62125695688749) (lf 963865983540641820) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434513) (lf 1026943867054456922) (lf 62127843434513) (lf 62127843434513)) (node (lf 8523735087) (lf 114358605185036) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877015) (lf 98965106622492) (lf 14563877015) (lf 14563877015)) (node (lf 12416606375) (lf 1144039658134208540) (lf 12416606375) (lf 12416606375)) (node (lf 135804653068487) (lf 1022413881966198798) (lf 135804653068487) (lf 135804653068487)) (node (lf 7852564533) (lf 6789140490831622602772) (lf 7852564533) (lf 7852564533))) (node (node (lf 15100813457) (lf 1080959575597105159) (lf 15100813457) (lf 15100813457)) (node (lf 103916399665325) (lf 1144046255204073502) (lf 103916399665325) (lf 103916399665325)) (node (lf 123709957996704) (lf 1022418281220735008) (lf 123709957996704) (lf 123709957996704)) (node (lf 14093884496544902529086) (lf 122056125956122) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 286731) (lf 3227913) (lf 108862389141536) (lf 286731)) (node (lf 125906229502117) (lf 1144013270325116980) (lf 125906229502117) (lf 125906229502117)) (node (lf 12617908384) (lf 9298086849239174463532) (lf 12617908384) (lf 12617908384)) (node (lf 9003074085041039229092) (lf 1022431475628900388) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1006739467) (lf 3440955) (lf 127556503011396) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 1135033558995271782) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663171) (lf 8855401027962940342330) (lf 1663171) (lf 1663171)) (node (lf 811051) (lf 1818723) (lf 811051) (lf 811051))) (node (node (lf 1812127763) (lf 3441009) (lf 1812127763) (lf 1812127763)) (node (lf 8855234388183685070992) (lf 927843783054671900) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 132506252353737) (lf 9298276029010826690656) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074417) (lf 720654009865863182) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 102264984453258) (lf 136347495137287) (lf 102264984453258) (lf 102264984453258)) (node (lf 1515701) (lf 1080959575597105182) (lf 1515701) (lf 1515701)) (node (lf 16711885015) (lf 1022425976996937748) (lf 16711885015) (lf 16711885015)) (node (lf 16712130775) (lf 8560181044298291658772) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597603) (lf 3195157) (lf 122056797044772) (lf 1597603)) (node (lf 15503515811) (lf 117656670388310) (lf 15503515811) (lf 15503515811)) (node (lf 15369543875) (lf 8264952088618760306734) (lf 15369543875) (lf 15369543875)) (node (lf 135805189808295) (lf 1022431476434206768) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 80999653353768227677749252) (lf 3293511) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6936768500368374268044) (lf 98959536406556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 129756332327052) (lf 9372062984415078187066) (lf 129756332327052) (lf 129756332327052)) (node (lf 1663147) (lf 666609714825691148) (lf 1663147) (lf 1663147))) (node (node (lf 10182836931263069331460) (lf 3375485) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1482805) (lf 1117005965339246620) (lf 1482805) (lf 1482805)) (node (lf 16443449541) (lf 9372081032898448162936) (lf 16443449541) (lf 16443449541)) (node (lf 974931) (lf 103363622961166) (lf 974931) (lf 974931))) (node (node (lf 4093911069) (lf 123154362794014) (lf 4093911069) (lf 4093911069)) (node (lf 33539064422427) (lf 1144016568389681182) (lf 33539064422427) (lf 33539064422427)) (node (lf 8389402715) (lf 1022425977131155478) (lf 8389402715) (lf 8389402715)) (node (lf 136905775456441) (lf 999889287296352278) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1171591) (lf 3244321) (lf 103365904662576) (lf 1171591)) (node (lf 12416524455) (lf 126452763508826) (lf 12416524455) (lf 12416524455)) (node (lf 127008023109831) (lf 9298276001523035996206) (lf 127008023109831) (lf 127008023109831)) (node (lf 66527500738633) (lf 1022431477239513148) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 96216999387275) (lf 3178841) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318524477583) (lf 963864884028997660) (lf 97318524477583) (lf 97318524477583)) (node (lf 131406606491847) (lf 9372026966613175435342) (lf 131406606491847) (lf 131406606491847)) (node (lf 2072813) (lf 999889286625263628) (lf 2072813) (lf 2072813))) (node (node (lf 2214797335) (lf 126452897726469) (lf 2214797335) (lf 2214797335)) (node (lf 103916265447589) (lf 138546787336220) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104419007622332438) (lf 1044959917515800588) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056403) (lf 675621312126959636) (lf 2056403) (lf 2056403))) (node (node (lf 1318945) (lf 1116987274514333740) (lf 1318945) (lf 1318945)) (node (lf 68723570860085) (lf 139646433181726) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 1022425977399590938) (lf 1843297) (lf 1843297)) (node (lf 2089211) (lf 87971265249306) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1187975) (lf 3522861) (lf 882808885621538876) (lf 1187975)) (node (lf 11745468587) (lf 1144037459715145824) (lf 11745468587) (lf 11745468587)) (node (lf 7047159881) (lf 8486529193584326639668) (lf 7047159881) (lf 7047159881)) (node (lf 136905372803273) (lf 1022431477910601798) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5436088337) (lf 3391845) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 1035923578652311580) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 101553901350691461298454544) (lf 1144037459110920282) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16175194319) (lf 6124985643284297842702) (lf 16175194319) (lf 16175194319))) (node (node (lf 12416458905) (lf 113258757996572) (lf 12416458905) (lf 12416458905)) (node (lf 16577405079) (lf 1144040757645852700) (lf 16577405079) (lf 16577405079)) (node (lf 9076798002144061571270) (lf 1022431474152505358) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712114357) (lf 8560027921910960783380) (lf 16712114357) (lf 16712114357))) (node (node (lf 3422871587) (lf 1144009971790233646) (lf 3422871587) (lf 3422871587)) (node (lf 16980091061) (lf 8264925065921484406828) (lf 16980091061) (lf 16980091061)) (node (lf 811075) (lf 1022424878290599968) (lf 811075) (lf 811075)) (node (lf 1148555360443678942) (lf 108861986488346) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 118757993938976) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 1080966174076698682) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4765294659) (lf 1116987273641672748) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 15235055652) (lf 1892455) (lf 1892455))) (node (node (lf 1812062219) (lf 3309885) (lf 118761215164496) (lf 1812062219)) (node (lf 97318390292621) (lf 1135039055815114759) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027415749) (lf 1116994970223067194) (lf 14027415749) (lf 14027415749)) (node (lf 1941731) (lf 16846225512) (lf 1941731) (lf 1941731))) (node (node (lf 12013707411) (lf 3391859) (lf 12013707411) (lf 12013707411)) (node (lf 3557187603) (lf 1026922976333217820) (lf 3557187603) (lf 3557187603)) (node (lf 6107619411) (lf 9298240002412830916708) (lf 6107619411) (lf 6107619411)) (node (lf 132506789224625) (lf 999889286759481358) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214830107) (lf 138546786828295) (lf 2214830107) (lf 2214830107)) (node (lf 1515689) (lf 98962086723614) (lf 1515689) (lf 1515689)) (node (lf 123709622509721) (lf 1044959918052671508) (lf 123709622509721) (lf 123709622509721)) (node (lf 2089207) (lf 14899380244) (lf 2089207) (lf 2089207)))) (node (node (node (lf 172037) (lf 3326229) (lf 114360215797796) (lf 172037)) (node (lf 2751782949) (lf 1026938371710943318) (lf 2751782949) (lf 2751782949)) (node (lf 1876165) (lf 9297996778346138517550) (lf 1876165) (lf 1876165)) (node (lf 9076843046387410583718) (lf 15235153968) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9731940491) (lf 3440975) (lf 9731940491) (lf 9731940491)) (node (lf 8707709974640019669132) (lf 6040043548) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920481182758551622) (lf 9150548944137946316878) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389533805) (lf 5903651734897633214476) (lf 8389533805) (lf 8389533805))) (node (node (lf 810731505810817156) (lf 3473789) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538930286629) (lf 1008923970718318620) (lf 33538930286629) (lf 33538930286629)) (node (lf 134154915823812) (lf 1022401787203895308) (lf 134154915823812) (lf 134154915823812)) (node (lf 679987) (lf 9529966606) (lf 679987) (lf 679987))) (node (node (lf 4093878285) (lf 138547525812254) (lf 4093878285) (lf 4093878285)) (node (lf 94905178115550791936065562) (lf 117653784674334) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 191321466421276) (lf 1044959918186889238) (lf 191321466421276) (lf 191321466421276)) (node (lf 136904835801273) (lf 103364159832086) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 139271) (lf 3195173) (lf 114361021104176) (lf 139271)) (node (lf 15637749925) (lf 136348368306266) (lf 15637749925) (lf 15637749925)) (node (lf 8486466157489772093574) (lf 8855274923874838855732) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132506789404901) (lf 1044959920737026108) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7600842263877932630150) (lf 3342681) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 792729753094504590) (lf 1035922479140667420) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 8191291231262545068174) (lf 8855446079352376918102) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211047) (lf 7674638245168773726220) (lf 7584211047) (lf 7584211047))) (node (node (lf 3825410069) (lf 9059942428) (lf 3825410069) (lf 3825410069)) (node (lf 103915996881045) (lf 1080987063388209180) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653084887) (lf 1022399588314824718) (lf 135804653084887) (lf 135804653084887)) (node (lf 1728691) (lf 693635710636474388) (lf 1728691) (lf 1728691))) (node (node (lf 53328528777241) (lf 927837189676056622) (lf 53328528777241) (lf 53328528777241)) (node (lf 33538661785629) (lf 1144037459110920222) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332287299617) (lf 124809469181978) (lf 53332287299617) (lf 53332287299617)) (node (lf 14020088513050675347516) (lf 91269800181786) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1187973) (lf 3309873) (lf 108864268189756) (lf 1187973)) (node (lf 11745452195) (lf 1080989263820882020) (lf 11745452195) (lf 11745452195)) (node (lf 15638012103) (lf 8855473082258443518004) (lf 15638012103) (lf 15638012103)) (node (lf 8855486620552901755048) (lf 15235334214) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879456911) (lf 3359079) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849709) (lf 1144009971319816220) (lf 132503030849709) (lf 132503030849709)) (node (lf 16174948559) (lf 1080990361923141722) (lf 16174948559) (lf 16174948559)) (node (lf 16040911023) (lf 81373390077966) (lf 16040911023) (lf 16040911023))) (node (node (lf 32437673631771) (lf 123154362794012) (lf 32437673631771) (lf 32437673631771)) (node (lf 135252279705766) (lf 1135043453861691420) (lf 135252279705766) (lf 135252279705766)) (node (lf 9076798002144061472918) (lf 1044959917650018318) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007269) (lf 999895884231999508) (lf 2007269) (lf 2007269))) (node (node (lf 11476983971) (lf 963869285229969460) (lf 11476983971) (lf 11476983971)) (node (lf 34638576082975) (lf 8855247897879028072492) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859779) (lf 124809469231136) (lf 1859779) (lf 1859779)) (node (lf 1148555360443678942) (lf 127553684439066) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 999895885305741348) (lf 1597573)) (node (lf 10846892702916925472774) (lf 963883579015348302) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13624729795) (lf 8855473077860397006892) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 1022425978204897318) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 13624254603) (lf 3178821) (lf 127557845188696) (lf 13624254603)) (node (lf 103915728511141) (lf 1144046255204073479) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027366541) (lf 9298167921729048674362) (lf 14027366541) (lf 14027366541)) (node (lf 1958115) (lf 639588117061419020) (lf 1958115) (lf 1958115))) (node (node (lf 14161207443) (lf 3375481) (lf 14161207443) (lf 14161207443)) (node (lf 12550840499) (lf 1135009369000722460) (lf 12550840499) (lf 12550840499)) (node (lf 1761491) (lf 9372081021903331885156) (lf 1761491) (lf 1761491)) (node (lf 1085498367919390896) (lf 91268994875406) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 33537051025421) (lf 139647037456412) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622761) (lf 1116991671687872542) (lf 12416622761) (lf 12416622761)) (node (lf 16711885001) (lf 1022405086409916438) (lf 16711885001) (lf 16711885001)) (node (lf 2039929) (lf 7305604289999667413014) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1220741) (lf 3277079) (lf 101166210285606) (lf 1220741)) (node (lf 3288670245) (lf 1080981567239487574) (lf 3288670245) (lf 3288670245)) (node (lf 56630687948871) (lf 1080959575597465646) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755045) (lf 1022425979412856888) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171471) (lf 3211601) (lf 1171471) (lf 1171471)) (node (lf 26941189316623) (lf 131948911771676) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609573945543) (lf 1080977167783510094) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389500973) (lf 84671790792716) (lf 8389500973) (lf 8389500973))) (node (node (lf 10256777027746147745798) (lf 3383707) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 64325524299797) (lf 1117010363385823260) (lf 64325524299797) (lf 64325524299797)) (node (lf 134154513055892) (lf 1022413881831981068) (lf 134154513055892) (lf 134154513055892)) (node (lf 2007267) (lf 999913476015652878) (lf 2007267) (lf 2007267))) (node (node (lf 18144022421519) (lf 810742499852582956) (lf 18144022421519) (lf 18144022421519)) (node (lf 1126003273486450858) (lf 1117010363385823262) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202833862863) (lf 1130491477735243802) (lf 140202833862863) (lf 140202833862863)) (node (lf 9187586568371679461560) (lf 108861718052886) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 204817) (lf 3162407) (lf 846777889176649784) (lf 204817)) (node (lf 1400875) (lf 1026943869269082208) (lf 1400875) (lf 1400875)) (node (lf 5436416071) (lf 8486430114392524308532) (lf 5436416071) (lf 5436416071)) (node (lf 136905372803303) (lf 124809065988158) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1140973581) (lf 3473755) (lf 1140973581) (lf 1140973581)) (node (lf 1071953480082833550) (lf 1144008871808172060) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 8781650092016033906830) (lf 9150666042126304673878) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735143) (lf 103363488743436) (lf 8523735143) (lf 8523735143))) (node (node (lf 5973155865) (lf 95666571690012) (lf 5973155865) (lf 5973155865)) (node (lf 9002857885867424759956) (lf 1035953265466703900) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 1022405085873045518) (lf 135804250415255) (lf 135804250415255)) (node (lf 8121131109) (lf 6936696429023057936404) (lf 8121131109) (lf 8121131109))) (node (node (lf 10625756950164884652048) (lf 1026916381478387758) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 11658617006051033448476) (lf 1080990361923141662) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 123709622460577) (lf 16845586458) (lf 123709622460577) (lf 123709622460577)) (node (lf 139105000063164) (lf 7674692296060883664922) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1253521) (lf 3522869) (lf 127555966140476) (lf 1253521)) (node (lf 12550758539) (lf 1135032459483644004) (lf 12550758539) (lf 12550758539)) (node (lf 14564335817) (lf 9298239976024551850036) (lf 14564335817) (lf 14564335817)) (node (lf 909421) (lf 1044959922079203408) (lf 909421) (lf 909421))) (node (node (lf 14026940557) (lf 3506535) (lf 14026940557) (lf 14026940557)) (node (lf 16174686383) (lf 98962086723612) (lf 16174686383) (lf 16174686383)) (node (lf 132506252353743) (lf 1135043453861691482) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 7305586271203111387150) (lf 1974385) (lf 1974385))) (node (node (lf 50031738707987) (lf 125353386082332) (lf 50031738707987) (lf 50031738707987)) (node (lf 135251876954262) (lf 837764092583575582) (lf 135251876954262) (lf 135251876954262)) (node (lf 66526963769431) (lf 1022401787740766228) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523817079) (lf 101165002326036) (lf 8523817079) (lf 8523817079))) (node (node (lf 55528894341157) (lf 1026919677798285319) (lf 55528894341157) (lf 55528894341157)) (node (lf 1432179320012783646) (lf 837764094731173932) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 107598678076773038304280644) (lf 16845635616) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260675) (lf 101165807632416) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 122056528609312) (lf 155655)) (node (lf 125906229436579) (lf 1116991672560844852) (lf 125906229436579) (lf 125906229436579)) (node (lf 103366442483872) (lf 9371783753541599313964) (lf 103366442483872) (lf 103366442483872)) (node (lf 134705812644005) (lf 124805576114212) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1646761) (lf 3326265) (lf 1818686) (lf 1646761)) (node (lf 33538393350157) (lf 1117019160351539302) (lf 33538393350157) (lf 33538393350157)) (node (lf 6107521091) (lf 927843783860142138) (lf 6107521091) (lf 6107521091)) (node (lf 909387) (lf 15235481688) (lf 909387) (lf 909387))) (node (node (lf 1204243) (lf 3285391) (lf 1204243) (lf 1204243)) (node (lf 16174686381) (lf 1116991671687872540) (lf 16174686381) (lf 16174686381)) (node (lf 16175079633) (lf 9298185957018279116896) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510795824) (lf 999883789201260558) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12483518610) (lf 131950321729564) (lf 12483518610) (lf 12483518610)) (node (lf 1405189058262892568) (lf 963865983540641822) (lf 1405189058262892568) (lf 1405189058262892568)) (node (lf 12691900407449987383320) (lf 1022418280415428628) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 7986798679) (lf 122055723302932) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1597579) (lf 3293455) (lf 846766894060372004) (lf 1597579)) (node (lf 15503532199) (lf 1080977169192976462) (lf 15503532199) (lf 15503532199)) (node (lf 11953940559313576148996) (lf 9372062976718496792620) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805324288167) (lf 1022418282294476848) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624369291) (lf 3162439) (lf 13624369291) (lf 13624369291)) (node (lf 103915460010125) (lf 1144052852743716988) (lf 103915460010125) (lf 103915460010125)) (node (lf 1062963874826322060) (lf 9298239979323086733370) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 1859755) (lf 6051198665889813790732) (lf 1859755) (lf 1859755))) (node (node (lf 83417800140907063963435012) (lf 3506553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466515) (lf 1026933971449659420) (lf 1466515) (lf 1466515)) (node (lf 14564352197) (lf 9372081023002843512934) (lf 14564352197) (lf 14564352197)) (node (lf 958547) (lf 8560117990604973473806) (lf 958547) (lf 958547))) (node (node (lf 2214830101) (lf 113258757996574) (lf 2214830101) (lf 2214830101)) (node (lf 1531963) (lf 1026922976333217822) (lf 1531963) (lf 1531963)) (node (lf 6107586635) (lf 1022418280549646358) (lf 6107586635) (lf 6107586635)) (node (lf 13872496543862660726840) (lf 720658407912374294) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 188423) (lf 3408159) (lf 999900284157624368) (lf 188423)) (node (lf 7046897705) (lf 125353251864666) (lf 7046897705) (lf 7046897705)) (node (lf 127008023060679) (lf 8855473078959908634670) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 15235219512) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81604190059559036492267526) (lf 3424599) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 91277957943849737030778894) (lf 810742494416699420) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405666967695) (lf 8855464089352839921742) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484325) (lf 999887087601975308) (lf 16980484325) (lf 16980484325))) (node (node (lf 963853893275631750) (lf 3539327) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 101716973740181) (lf 126450683035676) (lf 101716973740181) (lf 101716973740181)) (node (lf 65426915254295) (lf 1022431474018287628) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023635) (lf 127552879132686) (lf 2023635) (lf 2023635))) (node (node (lf 34636696870927) (lf 1026915281966759980) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548349) (lf 131948912263198) (lf 1548349) (lf 1548349)) (node (lf 139653010940110) (lf 1022420479841370138) (lf 139653010940110) (lf 139653010940110)) (node (lf 1007707) (lf 6936696432321592819738) (lf 1007707) (lf 1007707)))) (node (node (node (lf 598057) (lf 3375405) (lf 114361557975096) (lf 598057)) (node (lf 3154468875) (lf 1080987064931844192) (lf 3154468875) (lf 3154468875)) (node (lf 7047028805) (lf 1116991671688183860) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388489) (lf 2056254) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 3288473613) (lf 3318163) (lf 3288473613) (lf 3288473613)) (node (lf 62125695688745) (lf 95663551791132) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192777) (lf 1080987063388209242) (lf 62128917192777) (lf 62128917192777)) (node (lf 7449731119) (lf 118756651761676) (lf 7449731119) (lf 7449731119))) (node (node (lf 10805780629) (lf 102258473926661) (lf 10805780629) (lf 10805780629)) (node (lf 12416606359) (lf 1080990361923141660) (lf 12416606359) (lf 12416606359)) (node (lf 122609976533143) (lf 1022418280012775438) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980582645) (lf 6936714443421567451156) (lf 16980582645) (lf 16980582645))) (node (node (lf 123156108083344) (lf 1116988374025961518) (lf 123156108083344) (lf 123156108083344)) (node (lf 139100906021045) (lf 1135043453861691422) (lf 139100906021045) (lf 139100906021045)) (node (lf 123709555343520) (lf 1022420480244023328) (lf 123709555343520) (lf 123709555343520)) (node (lf 1720444884832141374) (lf 1044919782925123610) (lf 1720444884832141374) (lf 1720444884832141374))))) (node (node (node (node (lf 548875) (lf 3260681) (lf 999913477223612448) (lf 548875)) (node (lf 6641602578041397330052) (lf 102263507599418) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12349472928) (lf 8855401020266358947884) (lf 12349472928) (lf 12349472928)) (node (lf 8707908163813707907236) (lf 1022435873675477028) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1812045835) (lf 3473723) (lf 114362497499206) (lf 1812045835)) (node (lf 90673421238059478307651596) (lf 1144040758115811430) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663115) (lf 1008908577555562554) (lf 1663115) (lf 1663115)) (node (lf 614443) (lf 1859806) (lf 614443) (lf 614443))) (node (node (lf 3422773267) (lf 3457393) (lf 3422773267) (lf 3422773267)) (node (lf 1466419) (lf 963872580610506780) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 9372081019704308629600) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507191877809) (lf 7674566188674247294990) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 18143888236565) (lf 136348502523932) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416622761) (lf 1135002771930857502) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 1022431474555158548) (lf 14564384921) (lf 14564384921)) (node (lf 2040055) (lf 114359142055956) (lf 2040055) (lf 2040055)))) (node (node (node (lf 7158066364012550996100) (lf 3227925) (lf 1044925280483262500) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 117656804606038) (lf 15503581351) (lf 15503581351)) (node (lf 1646789) (lf 9297969756748374245422) (lf 1646789) (lf 1646789)) (node (lf 9076870068535266394310) (lf 1022435874480783408) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9887580933094851559428) (lf 3342663) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 8707709976289488486564) (lf 102258473943068) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1695823) (lf 9372080998813587701818) (lf 1695823) (lf 1695823)) (node (lf 9224444023323630321834) (lf 999880490532110348) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10268876947) (lf 3391869) (lf 10268876947) (lf 10268876947)) (node (lf 31339638579237) (lf 1135020364117164060) (lf 31339638579237) (lf 31339638579237)) (node (lf 14564237461) (lf 1022395190134030348) (lf 14564237461) (lf 14564237461)) (node (lf 974899) (lf 891790796243058702) (lf 974899) (lf 974899))) (node (node (lf 33537050976269) (lf 131950321729566) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 113255738097694) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510305309) (lf 1022431474689376278) (lf 6510305309) (lf 6510305309)) (node (lf 136905775325369) (lf 7305658333195195957270) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1237127) (lf 3277089) (lf 11811668016) (lf 1237127)) (node (lf 15637749927) (lf 126452897726554) (lf 15637749927) (lf 15637749927)) (node (lf 7896134315035445444742) (lf 7600896326860307644468) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500738601) (lf 1022435875286089788) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 113811198697611) (lf 3211609) (lf 113811198697611) (lf 113811198697611)) (node (lf 131403519221927) (lf 94564040146972) (lf 131403519221927) (lf 131403519221927)) (node (lf 122609439662223) (lf 9298276019115222040654) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484269) (lf 90169349013516) (lf 16980484269) (lf 16980484269))) (node (node (lf 3825410071) (lf 131950455947269) (lf 3825410071) (lf 3825410071)) (node (lf 103916265447573) (lf 139646433181724) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110882003) (lf 15234859020) (lf 122610110882003) (lf 122610110882003)) (node (lf 2056371) (lf 82473304375316) (lf 2056371) (lf 2056371))) (node (node (lf 53328528793629) (lf 1135001673023848492) (lf 53328528793629) (lf 53328528793629)) (node (lf 33539064438813) (lf 1026943867054456862) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510288977) (lf 1022431474957811738) (lf 6510288977) (lf 6510288977)) (node (lf 2056379) (lf 738675005445144602) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1253511) (lf 3359023) (lf 1044938474622795836) (lf 1253511)) (node (lf 11611234467) (lf 1035953265466703877) (lf 11611234467) (lf 11611234467)) (node (lf 13490512069) (lf 8855464075059188760628) (lf 13490512069) (lf 13490512069)) (node (lf 136905372803241) (lf 1022435875957178438) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5436219409) (lf 3424613) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 1080959575597105180) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12396716473473078722576) (lf 1035953265466703962) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175194287) (lf 666610814337318926) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563942553) (lf 117653515763717) (lf 14563942553) (lf 14563942553)) (node (lf 12013854871) (lf 1117024657037197340) (lf 12013854871) (lf 12013854871)) (node (lf 8191327264458147414166) (lf 1022435872199081998) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549861) (lf 90169885884436) (lf 16980549861) (lf 16980549861))) (node (node (lf 11208532131) (lf 837768495663366196) (lf 11208532131) (lf 11208532131)) (node (lf 16980091053) (lf 9297942734051098345516) (lf 16980091053) (lf 16980091053)) (node (lf 811043) (lf 1022425977802244128) (lf 811043) (lf 811043)) (node (lf 140204511772910) (lf 114359544709146) (lf 140204511772910) (lf 140204511772910))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 14899478560) (lf 1138821)) (node (lf 8412526040113757855876) (lf 1116994971095728186) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5033730115) (lf 9298167914032467279916) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 1022413883576811558) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9597722763) (lf 3309887) (lf 14899871824) (lf 9597722763)) (node (lf 103915460059301) (lf 1135039056553410672) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027415693) (lf 1135009369000984634) (lf 14027415693) (lf 14027415693)) (node (lf 2056429) (lf 5903597691702104670220) (lf 2056429) (lf 2056429))) (node (node (lf 14161191059) (lf 3424627) (lf 14161191059) (lf 14161191059)) (node (lf 3959840803) (lf 1035930175722176540) (lf 3959840803) (lf 3959840803)) (node (lf 5839151171) (lf 9372026978707803340900) (lf 5839151171) (lf 5839151171)) (node (lf 1085498367919587536) (lf 8560027918612425900046) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 15944730714125) (lf 139646432673797) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515673) (lf 1026919677798285342) (lf 1515673) (lf 1515673)) (node (lf 15101272265) (lf 15234924564) (lf 15101272265) (lf 15101272265)) (node (lf 16577781975) (lf 127553281785876) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 303109) (lf 3162391) (lf 14899511332) (lf 303109)) (node (lf 3288670247) (lf 1026938371845161046) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 8855364992568851546158) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 16845766704) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11610988683) (lf 3457359) (lf 11610988683) (lf 11610988683)) (node (lf 8707709976289488437388) (lf 123151745007644) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12322920481182758551566) (lf 1008919572671840334) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584194605) (lf 6936669403027247153164) (lf 7584194605) (lf 7584194605))) (node (node (lf 1237015) (lf 3506557) (lf 1237015) (lf 1237015)) (node (lf 33538930286613) (lf 1026938369496236060) (lf 33538930286613) (lf 33538930286613)) (node (lf 118761350267028) (lf 1022405085738827788) (lf 118761350267028) (lf 118761350267028)) (node (lf 111830139851395718072385586) (lf 107761669537806) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18144022454295) (lf 139646903238686) (lf 18144022454295) (lf 18144022454295)) (node (lf 94905178124557991190806554) (lf 1008923970718318622) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 191323345518620) (lf 15234940950) (lf 191323345518620) (lf 191323345518620)) (node (lf 1121531563521933528) (lf 122055857520662) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 204807) (lf 3227941) (lf 118759067680816) (lf 204807)) (node (lf 12416589993) (lf 136348502523994) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489704943750) (lf 9150422829054728552500) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835916005) (lf 15235252284) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 927837190414786694) (lf 3359067) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1071953480082866342) (lf 1080958476085461020) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 8781587041621250719886) (lf 9150611998930776129622) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523751535) (lf 8560081960708442816524) (lf 8523751535) (lf 8523751535))) (node (node (lf 5972893717) (lf 94560953008133) (lf 5972893717) (lf 5972893717)) (node (lf 134702322458773) (lf 1117015860944044060) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881943) (lf 1130485979371716622) (lf 122610110881943) (lf 122610110881943)) (node (lf 9224480056518695862450) (lf 999883789603913748) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10625473221738958618640) (lf 95666572050478) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 68723570810925) (lf 1035953265466703902) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025179345) (lf 138003608715290) (lf 123710025179345) (lf 123710025179345)) (node (lf 139105000128748) (lf 792718200973688858) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1253509) (lf 3375413) (lf 114361826410556) (lf 1253509)) (node (lf 12550791339) (lf 1117018060839911524) (lf 12550791339) (lf 12550791339)) (node (lf 14027399365) (lf 9150620987438333214772) (lf 14027399365) (lf 14027399365)) (node (lf 9150634525732254580904) (lf 16845946950) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 14026940559) (lf 3408231) (lf 14026940559) (lf 14026940559)) (node (lf 11879702697) (lf 837768490630152220) (lf 11879702697) (lf 11879702697)) (node (lf 14027448465) (lf 1117024657037197402) (lf 14027448465) (lf 14027448465)) (node (lf 17114718415) (lf 5682272792713718054926) (lf 17114718415) (lf 17114718415))) (node (node (lf 50029859676187) (lf 125351036682245) (lf 50029859676187) (lf 50029859676187)) (node (lf 135252279705750) (lf 1144050653250650140) (lf 135252279705750) (lf 135252279705750)) (node (lf 9076798001593970114710) (lf 15234875406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443547829) (lf 96766955749396) (lf 16443547829) (lf 16443547829))) (node (node (lf 1351717) (lf 98964972716084) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 9150395803058917769260) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 138003608764448) (lf 1859747) (lf 1859747)) (node (lf 3162371) (lf 90170691190816) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3162383) (lf 8560081973902582349860) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 113258623877198) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 9371981911925203976236) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 1022431475763118118) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10403045515) (lf 3195205) (lf 15571075176) (lf 10403045515)) (node (lf 97318390243469) (lf 1144046255808168048) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906513037) (lf 8486529196882861523002) (lf 15906513037) (lf 15906513037)) (node (lf 2056431) (lf 7674485122781442850828) (lf 2056431) (lf 2056431))) (node (node (lf 12013756563) (lf 3408249) (lf 12013756563) (lf 12013756563)) (node (lf 12148170915) (lf 1144016568389681180) (lf 12148170915) (lf 12148170915)) (node (lf 1728707) (lf 9298240003512342544486) (lf 1728707) (lf 1728707)) (node (lf 1085498367650955440) (lf 7674638246268285353998) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1946378253) (lf 94566925828126) (lf 1946378253) (lf 1946378253)) (node (lf 12416622745) (lf 1135006070465789982) (lf 12416622745) (lf 12416622745)) (node (lf 16711884953) (lf 1130491477466808342) (lf 16711884953) (lf 16711884953)) (node (lf 66527500640313) (lf 999883789738131478) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1351813) (lf 3293463) (lf 103365233573926) (lf 1351813)) (node (lf 3825541157) (lf 1117010364258517078) (lf 3825541157) (lf 3825541157)) (node (lf 98530627489893313900199942) (lf 1116988373153300526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 1022431476971077688) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 43433863553039) (lf 3244369) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637904994319) (lf 136347495153692) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 1117005965339344974) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175177957) (lf 6493974566855176880140) (lf 16175177957) (lf 16175177957))) (node (node (lf 10256777031044749778950) (lf 3408255) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 93091568025198314593337380) (lf 1135024762163740700) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134154915709076) (lf 1022418279878557708) (lf 134154915709076) (lf 134154915709076)) (node (lf 2007251) (lf 114358739402766) (lf 2007251) (lf 2007251))) (node (node (lf 34636831121431) (lf 837764097616855084) (lf 34636831121431) (lf 34636831121431)) (node (lf 1126003273486450842) (lf 1135024762163740702) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140202699579599) (lf 1022407285701640218) (lf 140202699579599) (lf 140202699579599)) (node (lf 1121531562716496056) (lf 114359276273686) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 335889) (lf 3211559) (lf 103366441533496) (lf 335889)) (node (lf 3154485291) (lf 1026943869403299936) (lf 3154485291) (lf 3154485291)) (node (lf 5973286983) (lf 8855364995867386429492) (lf 5973286983) (lf 5973286983)) (node (lf 132506789404873) (lf 16846143550) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214731791) (lf 3490139) (lf 2214731791) (lf 2214731791)) (node (lf 1071952929991475342) (lf 810743593928343580) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 9298239994716249522262) (lf 1712209) (lf 1712209)) (node (lf 7449927759) (lf 9395748876) (lf 7449927759) (lf 7449927759))) (node (node (lf 10268893333) (lf 98959536390149) (lf 10268893333) (lf 10268893333)) (node (lf 9002839869819446395028) (lf 1080989262411497500) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631495) (lf 1130491476929937422) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131061) (lf 720657308400746516) (lf 8121131061) (lf 8121131061))) (node (node (lf 10625756950164884619280) (lf 1035923580733145134) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12685107381) (lf 1117019159478976542) (lf 12685107381) (lf 12685107381)) (node (lf 123709958062288) (lf 1022407286104293408) (lf 123709958062288) (lf 123709958062288)) (node (lf 1139548161054703804) (lf 999902481704517658) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1384593) (lf 3211577) (lf 13288128574) (lf 1384593)) (node (lf 6862972516324592599178) (lf 1144039658604183652) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638077641) (lf 9372026952319524274228) (lf 15638077641) (lf 15638077641)) (node (lf 893027) (lf 15235416144) (lf 893027) (lf 893027))) (node (node (lf 11879587985) (lf 3342697) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849681) (lf 1008905279020367900) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709085573265) (lf 1144050653250650202) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129722695761) (lf 999881590177972238) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 50031738707979) (lf 126450682527749) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515577) (lf 963864884028997662) (lf 1515577) (lf 1515577)) (node (lf 66526426882121) (lf 1022405086275698708) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147495) (lf 846758097967349780) (lf 8121147495) (lf 8121147495))) (node (node (lf 88253503491431971867082756) (lf 1035926877187244037) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685090993) (lf 8264979109117012951084) (lf 12685090993) (lf 12685090993)) (node (lf 107598678076773038304280612) (lf 1022408385884373028) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293443) (lf 999902482107170848) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p39255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ed49069209240e1ed43a7874323de484e0b28376a42305bc907c0ff01114836027805106f1482e1e883cd1379482639d874307321ee2903c7430d3e1cec336871708fa1eda902c1010111480e40b892b107148062cf87ba949329245238088a3ff297452f8088a3fb23ec43d51fb8b0e203e034880f11a547d68fa880ca3f311a40ad85d50b0e13bc8fbc8d123eb246c45f48579236215a540ca7f150202228f9c0f7011147c60b88088831316342b841878312008c0c351ef86160c2404451ed84c20f441d951eb85ea1bbc16d51e9829e05742a551478766451c2d551e786fa0dd408c8163028d14fe11e81fe8a6f14dc39f853ea3cb107c20d8534a3c70cac1949182a1cf1f3487351479126226c47051458f9a1e4437887ee98af1f2c8a34b9d973a451462b51b3a3661fba463c923118d2e765ce86cd1901478647488b8a3bf422c2fd903692031b5c3c28900a2e3040c0444bf79136224a5cecb9d0da22fda8a8c2f305ad319e17982da91f7244447d4b9d973a24f449683d10f921ac48b846918d2245444474b9d98ce222413083d10d2e1a4c5ce91df19061e543f751df87f2429a8eec44d0c5d24ee49d88890fcb1f143f2872f075d476e86e892ca3b31c148ebc2e105ad475649688b1927a22c28aac5eb22a9474e3c186dd0fc5474607a80d2a39f09dc8bb51cd887a18728e5c741065214d4215802e8fb31b043ec51c98ace0df28e3c323229d471627a84d6a387122c25151c188f60222421c929108546fe42791bd901e01a28ddc84d1103246c44051b984aa19e28dbc0c51e8922164738884a36b14542a551a58b1246928a2cc6722fe45128d9c749077946c636b87e2a35f1bbc38e4905920a1a423f6c6eb0fd946b63c987ec925f10f48484803900624ba403c807125a1f528d5c7cf04ee0f028d4c2770d5d469e21a84a2a34b14742b851a38e821d5429c48d7927a235a3f4c7c50fd14686040808503cd467e22690a2a16b1f3c85a519d82320612855c7cf2155466e28f8521005d0f163e783c48ce71f3c33951998f9e1e4c3f845758f9e1fd22b7c5750e8e15ba248c493092200ba8cbd15b232b1f143c186dd0fc918862f58620a32717cc379844d0f2e18da8c8c48b22d5463e12782490c19462e360918aa15317cc2fb8230920342a43f148df900e24043484805900a237a8c6c59b0111462e3b891898f9e1f5a8c3c93111b1461613890bea307123c246802ea1b7436c46c5181805606128bfc7cf07c645ca8bec63b0c3d45ee8ac8940a2f317d42fb802ea2e31b343648c8122e231c28bbc7cf06460f128bac7850fc545ce36687dca2e31d843ea516f925e24c4485516da14a2422437c6b722ae1c14437893d121145ae368910aa2d31b5c8b3c7c50fc9459636486aea2c740247c481a31dbd4576403915ca2c309dc16d515f8be21b2c885515d92761f8a8a4d14918cd456e8a0893aa2b3248c47c515784be0b94161490392061a428aac43d0c41454e47d8911119144ee3f5913b058545464888904a29f1a8c34f83bca29b0c1c157514b82f2435a8a4c5b1160d1f8e3e287e2a28f1dc43eb5145960e16c4640514391ae450649e892ca27f2444438513d8f8a09941fb82c70fd644ee4388911128544e606c80d7004601f40a351378f1e0e643de5135871601a4441880f920e203a899c3270eae04741bb513188361142167c0510c4a0b3c1184363807e09240f7821286b30d643a08362817700ec15180baa25f20b4896c92b109544ae08b81150ead44a618e83bca24f1e6c0a3512586360dda891c03d06360c9c09a50a38f32428a890c5db0e39447e2a785550ead447601e81690111446e0f78210a2331de41ae511780a61074245844ea22b0144136826f0461444e36486c30ce91326264841d089d4446886910f08aa114c25e841b0945443e23784710945443626490a0a2171f3c13886aea2131bcc883c48b0d5d4416028824d0111440e0898134a203090c1c250ff822605a409a455f8aca157c3ab50fd88e212f428850fb80a611d404450f9a0321c0480850f78242061287ac2a721dd43ce0898351026943c687786d1055d43be01d80baa1db1014827485592562152453c929114d43ae3e6878921cd43a62818088a1cf1be43f741cb87ea03140e550e58f961b1c3b787d8a1c70e8c1d28088a1c311fc044467f8cfe1a1439b83af122e248c44650df8f8a0fe486690bd0fd5437649e8888a1b7200c49f50d98f9e09c41f083c0880f0fac20350d78f8a0fdc37282650fd242f41d950b38bd21d9435d90b2a1ab0c741b050d38be2182a868c83b1236208a867c79b0ead43363e283f902ea0f3c13083b2a1970e841ae50c988f21eda863c17b076d431619187568fb71f2c3ed50c38be210d430950c18ec61af41eb87d4a17f1f3c19183bca1731dac3dd50b18f8a42fa445c7c52172201c49690b11116200c49f90bf8fce1fa4391867d0fa942c61d88729216142f649f90bb9262222a85cc7c5111224ec1d8872f0fcd42de18883aea16b0c8c13b83bca15f42bc67a47df8f961f7a859c1fd0c0542c61d986850fa942be2d78b66a15b207c49488baa1570c8c1df50a98d2224fc481c93112051fce3e687f2a14f1f1c0bd83b2a14b24f449d4945900a2512851c5f30dea08bc31b50a1883a115a339c7950fe919c633880870ce5) (ReplayFast.packedGroup 6 0x1832308c5f10c2118d62f986348c6717cc31946318be618c2317c5f30c5d083e01f820e842f00fc10b4213807e084a10ac03f04290ef63e783bc877f1f3c1df43c18f9e0f021e1c7cf078543063e190c08c1f17c430746138be2184a3eec7cb0fb91f5e3e587d6a53b013494e4d018f863402924c6bf249149a63629268a15301448544287850e0a0c76752ab818a10f479d47f78fee0052954c45d09d9028e06880a101461aba953cf4703723fd2952c4530bea107c3ab52a38d4e09f413d87572543148c292802ea53f400483b85d520f1251635386a5015245e245cc6dd0c3d1fae3e286e3096e1fac4a288b8a53b03dc25d9296a537107422852998e7a1d143db52978146034a94ac04d00a20b6293ac5f3045e49d2332c7690cca1eda949c6bb03fa0a32680c7c70f8a34028eec78d0dda17cc32e91dc8dc31b843c187eaa52317dc3538213056148063b59200a1933cd415e90408c171da4864860aa51f1e343b5928b8b1a1eea920c51d0a751f063b592408f7f1efc39c87c0a473179c2d09238a50705940b187baa5031bb424584d8a4fb489c014811904620df288ac1a703563aba507c01f004206124ecc6ed09ea1c724dbc76b0b3a1eda478c6ed0a021c72035d24300d5201e3e188068d234294475406b80d6005c03a80770d220bf4377871d11e249a41cc89b691e30bf4377827705b60e6420781e709fa034a348d243240e23c4941804124924a3c940869113a627ec4f78a0d0d721d84132898093731e3c92b498187ee4a2a348d20711e24a0c94789810d2126de1f9840893030e6414083f324f91a4601d803f00f21a444dc830705621e3c1cc926b0d464454207895b0e3a0dd43a087bb0bba21c62d989d88d234a04941869110e20fdc1fa89b690e325a42d88a0e8d234a04941869110e22602508ca110b6625a2947c03b007e0f1c946920b13de0f5c4df528d860e0ada945c6e512771f0c49d513582aa44d293cc03d008249e24c0c7630f86010492489b9137e271c85b86b9100d21c6941803b007e0c1c158926b0d461a9c38e887112b616cc28389d890e31e3c3e18041249226044388a1293034a2c4c085b30a0e2982945c6b90ec623e2348c041249229fc4e8830724d61a44547528380d601e400d928290ef17a447588770bfe0cfc31c837f0f714a263b086b90fab1f0c3ea52878be649d2942c30704e20ac2941c78f0646495c118865d24a54a063c49258a4ff21ec435c91110d549f601e803f24f740a47c2833920bd49e62cc8536a4ef00ec0208507095942de13290b6a4eb19743c5925090e31b94020924904ca0c441d7888f1126244444d8871128e4654538865d24a249ce935821905c20b0a938cf631d92065c7e6526f8dda13f438e526b8cba45063748718a0df07f4810493b8faa450449d506da0da41ba45bc911116d41b62fd906ca4cb465c76081971f8d465e0c781a31d6d1a4635c85e90f8600ec02086911113120c2554807900e222247cc7c3232e1f52348ca1b13da099418883af0dc21a42478d2530cba2a2c31c8041249229ec47c86ef24d2273c17e90eb154e49ac93286dd0f061f1435d85e90eca17fc47588ef11e224f44918911111223d4434887b0c3e086416b825d04ee286418883c924e123e693283990f1e27a403c806b24a6197400d823124de2a2c31c8041249229ec2f492070eca0dd4187832314321f2413288f9139e1aec1e485ff11d623bc478893d12462444444886910f649c61da82910682065c4c948f98dc200ec01f88f8a4df494c32e8a8b0dc201049248a7b007600fc903878f07320dd418d8a0b03fa273c47cc30705621a8c3f788f8a4db23c4488887aa4d707f49325269807600fc17a826d0561499e477892310d1499650592438eda490a47ccaa70f0623e2931c6a30e39498689f888ea48700f401f831b2485497e11a8e24a45348a4034525d80d248a4059525b8dda13f438b52598dd61fba92bc39906e949561cc840ea4a71dac92652518dd218c2927c6ef05fa1c62926c3990f1e1ee2924c5f1249123e601d803f056e0f1c1f58a0b05621f1412e827114320fdc3f58311127e42ec1d748b591f2248c45a524b86460dd2924c7690cca182a923c58d0ad9491648888f0a40f481c01e80410e9a1cec29e524387320d7a920c5990a75207e0228929103e032291fc04501920fec06551f58dba1872406c91b101a01a2428c8c503b2226442844ed89da47d4034523d86c60de26cdc8ef124624ca468c91b11a2161a6b9c1630111356e2a98e909aaf366c6b98d5b0ace06dc6ab4d9b837a06e46cd85671bad367e908920f0f75357e6fb8dbd1abe159c0e18d9ea477233441bc929106d48e62d18088a41f05b490749159262245439b5237896635e291ac4b30a8a287290dc1d9243620ea919c8cf105b24ac4165231879a2ffa917cbfb245b0f34603522b88ca161a914d21710154856468891b242721340f05209821204ea903d2090cde481c34f92150e3a0e64909512d83ae205e89688168a1f143c04452138e861cec3dd874f0e8648a49159213011148ae080840ea4531d3c3a19227809e01441be52258eca245e49189170e6d488e48d88d0a443212490fc929103d4876468921b9236213290ad2150e861cec90cc3990f75454e3c3854922a6187290bc92b102d485690487430e9e)) (q (ReplayFast.packedGroup 6 0xc6c1c9835aa6fb09b416d537b84da1aba9bcc17b07694dde3b59218a6eb1e242cc87b6a5470c749519128a6e7121437384b8a6e30ee43ab52dd8eee4b722c9c59326cd4dbe1e98b72a6db13cc245932b8de64caa9b5c77721a54da604b802ea6cf1e349b153658f124d8e3b6936187421eea8f3c6e723cd4d7e13e83c0a6bb18e4318535b84ee4ca29acc0c50dce0b128dfd1bf03ad432e3b690caa6af1ab41595355890a031437384b6a6a74d4c63e83cb194d4d4e1ec83d318a94d4624585c2a69f01fc04181e6a18f1a4c34d90c6a29f1ce43a0914f0fdd4d3637c8277218d4d2e9a583d907aa30829a5cc7d07b62fd29a4c68f0b554d1e28e8538a68b10ac29a534382ea0ec29a0c31d06b94cfe15486aea67b083499dc6cb0c254ce637d86aea66f09c41de5335863a1d5a06cc0a101b14cce13d933184fa466a997c09b21dd4cb610182aea6571134269532987be44a295fc657257d4c9e3c886f10fe94c962bc87a0a647456c3ea53218dea18ba98fc1f3041d4c7607b82daa637106c22753198de21e4431b862f049e19ea98bc51d0a694c560db8fba819b09e406682daa627404480684b31e254c46895834702694c3e08c9126a61b109444c8068a6171d742fe530991fa43ca983d0f30f424c16460891ca607239c31c87a0a603405480685451f55182e335860aa5ff1b2421890d2a5fb245449f52fb86fe0d6a97cc09f01a14bde3b5859d0f754bd6401891ea5e7137c25a52f183ca438a977c25b0ce94bb63ae863d0f45478613883c291fb121428a88f711fa461c8f088cb0b5612e40e1854ca5d721d440552e982d204d2973c27707794b961fc889325614b8e04f80d8a57f1b2495f52e1a25604d296fc80b10ea0bba96ec20d06b547368e6909ea5b7217421252d9848e08e445c52d7886a14d296ac76d06b94b4e09e883710014b4621a851d0b121dd429a52cf89e64b3624591a6a59719c48d3c6c9234d4b2604f91d0a58f027c06942fb85f60bdc04451ad8df246b2962c6f90fe54b0e18883b6a5831b243ba92bf886a434a95ec6c718ad4aee07b80d6a57322dc46e52b78dee46b295ac6cd0fad4ace08081e6a553154c2d252918dee4a362de87f4a50b3c4c0df8f00a4fb096433a4305860a0c04044525d81e6022292bc57d0f41483e13283b6a41306f480b51f98dee1fd28fac8c70a9147b607a80d6a3cf097c47f44d58d4213528e6d06b0f3e426a8e5c41b08a546ce48188f6a32f18f43d048778eca21da8abc32b2395454e02592a8a28f00cc92e513d8f92451a480c7c5120144ee3e2913a8147013405151398be24a42888c32724f9357e2f591529aaf355c6af486fa44e479a340c2e510dd19fe340867e8c1717c430550f781da47e2879c7872399431e3e691b2a16f1b9489e493d80a64442498c7c9218d22e62f588b88dc31f14370492b834a465a494c7c9216d248e0239208924317ac8fa491b8d8a4a3248cc6c52509244e12b920e92230c8c92b490f8f9247b229fc0370a7d241e36d9156920b013c89c48f582d243ca476c09921ed0ece3e483b28bfb17a42fe4127806a049a30ec5eb0c39080601b820083ff00dc0ff442580721092213c039084d02c601980b0815b00cc05640af806602ba059c033016504f6023813c8277011c09d413f808e04fa09cc047027104ae01a812a818f011406340cb808a032a064c0450191087e024821e84430124110421d80920872096c035025910a601c8428844701241114129806a04a2220c04b0881110e0258442887f012c21f47e78f8a1f9a30fc5eb0c3d23a649888ec902324f440848c1927a23d23fec9070ff9228e48388a290c7241c4314859920e216240dc9071035209648388249157241c46048a1920e22aa3fdc91b0ff5226e48d88a090c3246c430483b923620ea417c91b105d21f644d887c90db226c43648cb91d2232a47fc911120923be488890e91cf248c4904879924621e2452c92311dd226644c88a491ab226447f48c591322352457c8991189227e44c88ae912f239c44b489591ce225243ac8e710e92196473886490b7239c42d47f992561fe242ec92b113d1fde49487f6902724a442e473792321cda408c9130e6d01a64098068901720440344809901601a2400c80900d1005640080148ffb1ff400a47ff8ffe00523fdc7fb00291fe63fc80149127224c44d894722cd45f636a85eb22f94ac61fc817b07621cd43e283b30d1e1cbc344916711b324fc49888d90b550ebe3e483ae876f1f241db43b18f920ec21dac7c9076916ae3e385aa8bff17a42ff46018bd21802301c5e90c054a6e029929aa52f013494b52598f9a49628e8c04d23a149462f99250a50313d494049d98d86276293bc6c324ed47ae13691ea8fb31f2c3ec47ed8f9a1fb28d6c7cd2359449e0279126859f092c16740bb81f602ea8c7c5f1231d44c60299130a2e71f2c8b952af8dc645d2894c7cf22514436029910c8993014c264511b8492446a87fc03d21fd440e01e9102a55b026487a423180a208c2229c05308a5115e029845688a3014c228444f80a6113a22ac05308a9428602990a08fe31f343f847ef8f9a1fba3fac7cd0fe9084601f8210884317d42104135807a04d206ac04d01a9036602680d88c6f17cc31b4147809e051a06bc04d01ad034602680d081a70134069460d8be2) (q (ReplayFast.packedGroup 6 0x17f4a4a54f58f3253ac2f990c4a9e7137c31c8702a9df1ad49b088f711f623a4401892529de1f52a78c6470f4153be9b0876b0ef21dd45788adf15d6191c3d194ed866a17faa75d4d315e653ac36b87e3127e200c3a0938f158a43043bc8adea9d71df43b58af0a927524c8bf8af2a21317cc88454e9884617f2a73c65d24994ad63b592b4a18b1f3c86254e59282239c3d054e3925a538685291d2a1871dd486154df84e20f8485f54dd87d60d6aa6dc23106e9529ea5385fea9b3534c579487381ce0bb4056921710e5535ea5387a0a9ab1e84982861ca9a71dc495a54d18f46239c48654cf8d82315a3f6c7950fd9533647f8736a9934f7c8b3549184aa085a9b0c75929222ba4a648aeb0eba1d945788adf0b324d82a64d4c9257a2bcaa65c8b709695326a488ae90eb62bc42cc876315be1d649b054c78dee1fba6afc43d1abd53163e687952849530e13083aea9831b349c354bfa3a62bb2a5ec63905c21c12a48d49315e61d6495a5475886a4922998c7990ead478636b877d0c8e52348b343ab927e200c8c389410f860f1c4ad895d0a261d5428e8ae515ce1e1424285ab02e6478456f933115c252441d5820d122e17a457553318eaa51d499883c2a3c30f1c1e690c115c2478456254b58c72191ca5a8af0a97713cc8e152fb9286250492288e70bfe1e8c0fb92fa841b1de410686cb218552e63a4835aa94352844a154b786aa14daa5ac59929670e843df54b191d2242aa57c927128152b632385ff294e1e8aa55c51d0b4952a632385fca94f23a448f54a58c7244daa51c63b0bf952864778704a93f1a442ff549d8f1e0e4c892549b8ec60f343ea5499a2da1f8aa4bc6d10946525621a8aeaa92716cc2d68ae6a9232b841e88ac4a91f10d429e52a38f9e4a8aa46d16d0e0542be8578d08a91719bc0358088a913144432e84548f57046c08e87aaa90f04043d8c5dd03cd1eae3d887ab0ead52160cf81c328250506014802302824f929e5c453089e445c9e547af8f6a1ebc1b48630a907047408d8756a903025c07890ef280e0344a3fc48b0df64deaa3ec89f105151ee0af81350ef2449c8918756a8f31bd416b5477821204aa256c6930d42129a252c4ad0d321292428c0ed10a213a2a3ac32904f60f0aa39c127070a2214419547188b610540949445084951be365860ca8db03b445f84e9095e501aa35c813043a0ae4068546981ca00cc0238109101220b4a3254678d361ab425440b3834602caa32c1a30251518e90b885d016210a414085f9042d5186085818f02514856033806300be48542c1545f8f6a50f4a2ec6bf0ced516e3bb8612a20f11d43149113220e1142420c89f1081136e20a842489ab135426d54598baa426aa2bc42511322072a2ac67928a7020c2d2545180fa1692a27c0fd0a21513609c80110439512e23a8454a8931ce43a38538a88f1a4c35084a8a6f71b449bd5445913220d2a21c16f0b49336e31d8cdaa8831c0484f543f810e01fc288543d8f6a19e240fc095103d50ee230880ca8730c6c9fe54378f2a1fc2a1ac7990dea08bc31854338d321ab415747738d9e1dcaa18c497093e1aba1bdc23f006e011c0a791bc86e70dec3a4837290b7096c24087b50cf508060f4805d00be2194442885b04420e2431e8200a85f16943b5878b0ead50b6293852d0ead50ae08f8756a8531bcc3cc8630a84f0424094542586361d5a1a5c34b02690d5e12a802922560d5ca11c607042550861b683670ead507e1b78756a83b4efc094541b8216065c0945419897a159c2275417814a0612a0ac2211026214aa09c08d019202bca08d2171041503e09393cd02755036193802ea8171e4c3f75409811a032a9f5d3eb1045501e04b80f101a51f9685290dd0fc950163a9874506f1500e8b39401a17a0eba9ffc25104254ff63c78374a7f706f40a693ed021a208c41d813aa38301048e053f9a37a01a441e889f027a004c21f44ed88d2175407684ec924f239c3d148cb9196249a9fbc7810afa15229fac81112394fce6cd85fca7e31cbc1d753ef81c2037c7fc53ed812a0322785c0ed01c63c2a9f5c83b02714fa63cc8636a7cf11a473e4e219cde388430b8e84a7cb4a842b853e38f0646548bd8920a7c31d542b851cb88de472a9efc8e712814f760f481fea7b70a7c10853d99b2a0cec70953d7808200ec25353d58f9e0c8c867525da4ba0b6a9e9c0f301ad4f46379822d0c6d4f3e09393cd905a20e29e5c6f30d5d4f2604c8184a78f027c0c253c58dca459a786c1c31e194f0e12091bca7832b5c8608b04a75b0c8c9d693aea77f206c41853bba37a4eea9dec77d0fcd4eee469858487d31b3c1f487dea7731e3c9b153b7845e0df29dac119028d4ece8888231004a06129d8c25f26b14b561c992d4a75f1e543f753ad8d460f129d5c3e70fbd4d863c79360a7531de43ab53a78d9e4e961f787dea2771b9489d53a38de61e5c226862ea743120433d539f83fa1d942ff539d8d1e0eda498d0bb12614e6e1fd87e6a7270fec9c95399871a4e5e18d9118a72b0f3449453938dca1fa296ac31b25a94e461c683df08154dde3c79376a71f0f8499b47738ee61f7a8a7c6390bfd431e1f1914f218e1f7a44ac8950ffd4e363ca90e6a7171dfc48b538981fe079a9c3c77307da1f7a9c2c32504614e0e1fa826512614e061cc928ea6ff) (ReplayFast.packedGroup 6 0x35e46bb95052a1a058c0b295071e523d0c314879f1e8d54163bc832d000e015ca8681332a0a3bd4467882d025554363bc80491e3a35e46bb837106d244cc0a3550b87be42aaa82c05700b605840b28f131e8654142c34a798f3e17ec53c55099146234a2b5c3390bf627f22b1c5630ad61d5aa0fc5630ad6507aa83c08508a6107c1b8941eaa0b012478e804b1e7635e46bb85d51e7e3d1423884bd2832159c22a841f0c5a507aa81d127283d54060af81631dea0ce479454ff83de083aa7cc0fb21dd18d612582590c694fde28a93f6a9530c8c3cc8376a93f084c1b182550c61524e194827b07794eae309825521a54ea636882b4a6cf05ac88152f38eba52a28c5c101020610328aec0fb0206129a6afc6c30a161c4e07c84a88e1f03cc97c43e98e261c3c35743ab87562bbc1f491dd15ea462c579915d15ca0fa41d58aef15ce256c4ae85150b5a2ba436185070bbe17942bc85970b3607948f780890e3a49bc38f92f30dd22b8c31c8d5f15d94bce36986dd0e2e198457652d78a2a16aa8eec6eb0ce5475638f84050f7d462687180890cde1efa8aed49315d20fa41d58aef0b12141c2ef5143a5e6177a863d15d12391cbe12982168abf1e5c95143e987562bbc1f487790abe2bcc36093aa8abf0fa43bc91d50e5e157c57590c70e8e4b5a863c72f0abe2bac2f8914315ca0fa418e87cf26111cbe8a18ae5218e2bd41f4877912b625748e98aed0f2e0f7c951455f8d72431c57a872f15e2450c57283e90ef21df418e83ab15de4d843e7918929de4bec57686390be61e5c374855ea3ab450c572855507d2256c4ae92a323130f7c1f4472fa2862b941f486658b1a4d9a1f4cadf218e2bd48a18ae507562bbc9d48af10cca2bac1f48ac50e5e2bcc360876723111cbe35d81fd0f1a4d8486083d7126a24cc496924510f242942ff91d30c722bb437491dd0c5e2b8c2a986e30f7e4a341bf872f067d0fa68a18ae527522bc43c690c715ea0eac57793610d8a0fa457986b929f22bb42f986e923ba1974a7f862f22162b8c26f949f086e120c37183c7096a47543ea54f9a7522bc41f48af30d7209c48638af507562bbc9b086dd23a61e0c9468943127e0f1c9228803293e53e21f4c76707d153fe374865d0e2d527e3b583ab15de1b14138914315ca1e348638af526c20fa457986b90b1a1edc31c865d0e2a2bb415791d303ee527a332c78d0be21da4332854f27a953e68608ac50d8a4d8435c8307055e453e38f81f7229d4ea68c58af32752462c57990c715ea1df48a18ae50fc61b8c57185b9292f525c573455f8abe18baa77c6b90c7a4beaa5fc5f30f2e4c229d4c93f10064304a6f8ac4908b209442253098a3a4ea2983c78f06ed4a3699187e2a3170eac8c58aeea4b71dc43ec4721a3de1c7e39086930e3d466636185070e2d43ce2f590f2a2870eac57791430a82257457386c30a0e46642e5848b13b2496c184830b094647042cd81e30bcd46661d58aef0dd616f438b8ae324b2451431c877b15da1b7c94651438a822ba457394bf0b89431e1d58aef10231bac9d743ab87562b9a292c161028d0eaea698af30a4a1d1c3aa851307562bd49c787ef158a1a8c37b83c526522b8c0b98adf090a16ac8a190c08a4b2b9c8638af3292e0eac57a8525228a2bb2292d0c715e62044578919915ca1e0457383ab15ea1b54320928d2612149432086d50bd61e0435a936121e64c1c47b857911d253bca7c530987561e5457a528d8bd616f45718aab087a4c22408d0c715e62b9c1d58af50f1220442428ae30dee16b49468ae8a92f16b4574481187562bd43c487ef29fe431c5798ae723322b9428a87c707562bd49b086a30d421b4c37b86f115c62bb421e85eb0f0e0ef4187831d122a2b7c45988f7102212d48798ac509be18eca4b54ff87562bd43c490c715e62b9c8cc8ae50a2a1f1c9b087cf07be0f843f7914515be2b1434e8aed10220c3c3b5875690231e1c2f58811125a43028cccae707562bd48cc85bb15d252fe2d694bea9ef16b457954f58f261fc28ccc3ab23322bd2a75c61d0f4210dc2bc856ca18f0eac8638af4a97f431c57953078db217ac3209306a96b1bdc3f95495918224b22bac93511de1c0a292cae30dee15d21d5cae7075653aca498ae929a62bcc35a86d726c21f3c29287d5078e122ca5f8ae50f0a45d4a4a8aed0be61bcc8b58ac521822b7c18e94f50eae1e2c57894b5259e2baaa5ad4d315e61ad49b094b525f553d64ad895d266642faa4ac6d729262ba4a698af329d60eac9b086b50a4a52fc57291751282239c4a19245127e14543c287d5078e1f144ad895d0bd653dc48a830f292a14d499983bca97f13cc24585b929ea4cac47594e115d9149649690a5297e1b5ca498ae929a62bcc49690a522ea2b94a7f874712ba256c29283ab126a16e447786b5089a4e8c31c870309be4cac9e88490a9ff524c57483ab0dae24b4852917515ca16e42c494bf089a1e5c2b654f58b72534c57986b526c2122c279851d0b124cac29a8aed084610d4a518aea8757534c57986b526c22b8ca7a851d15ca4abc49f83ab29fb200c3ea43aba6c20eaa909c80d242553ee3c790c4a9eb524c57494d315e61ad4a7594f515da1e0c8e989431282491447394f729f3525429a54f7a6c215e42cc8af10c821e82a4ad4f70c765252a7bc42326c2)))) (q (q (ReplayFast.packedGroup 6 0x579619c955e856f1204aef42ad855a1a6c15b55e3827a210422155e1865a04aaaefc16f2b054cc60148231064e4cc2aeec62504621bbc33c55db8c1219daaecd5090b05575e0cb95d0abab03e4877436d8e720db41ae55d381d202baae8c08f015d573e22e843ea43705340db921b0275573612d8088ab97053c123838b82720e2caaac885107d31be0a5955518dd572602084790111571e04680dd01915716a418146ab8705c488255c188e6113aadfc84b03c1553e084954eab7b095487d55b9a42e2174adc55bb8a5214c4a1055b9835656de212800f015d50ee025943aab6b0064010808886a7005c00f8088868b0d4c1a28756ab6701f404094aaab63011c0db91beab5f245447b8620ab5b11f425e8553089d56ae00580aeab5304d43b5912aab4f012c20a930cab4b096c33b55a38de618c2ad0c34f25d151860a99460ab3f0d3c87f559d81360274357559b8aae5622accc03503c2212c426882d101a001c09455978582031aa7fc24929fd565625980c8ab27070c9f653ff806a4ffaac8c03502ae11a49ff558f962a2c041e68b62ab1b105430b8440ab170234058558982ca4ed2ac3c0f121dd561628e8576ab0700ec07c8088897712ec26386aeab03116c20a843f2aff109442e88a8a56f1d6c3ea47738b7e4ada1f8c3f10ee555f616582d10d5d55ee2a2813aaaf30a140585577810602143148678aaeb17440d3921d83b248742c155738c0e0d8aab8c1650aae051aab7c80b2adb22141c2556b8092118430b880b2ad3219411053c3806e0544023846d2785559e0a6810d036e486c09c55658216066c919c157025248cc2c155638ac204740a3556189964a5aaafc23f07095576267844eaab708c401280d0aab3133c96355578a3a16343b5853aaaab4f340944003914246f4001843eaaa71444aa8c6c30955553e0d3954d83b244bc094554b88de133c98d50e182064382aa4c2cd0462009406a4ea3807211948de492b812a031a0c9c92b1d46064c755554795862abc1fb8aaaaa8b15146da40b381ca02ca1c3c159070d54f604f9178941328245a853fb81be4fea92fc6a724bd38e6a9e8e031c720cec6c3554381be35b29d2c6cf0e7a4e9292fc2b519ae0aca62ec61718b931c60a58c6f821204e2636c5f10be631b4638864118dd37fe6ff925f1c25550619d93dcaa7f1a9c66d87510ea617c439e805106c645e41ae836902454ffe8de883102513376078809701a1336e01f803b0569335e2f885f727fd31ee2f885f319ba336c66b4c7798f631daa9ed53d1b120cd46c0553d866e0ce47024dff848208ec6ff4e09807200dc704553b81ca03b46a35521aa422d5aa9cd2a51bb154de1a888d4aa6b01240228d62aa67025c06a5531aa6238cc11b8e24aa63091411d8e16a83f11cca0f552fa54a3a4aa96c2bd1ae9544e0ca8dd4a3c31acc8f052a58be217cc9524d91829a054c6d895051b2148ee09d923b0b054a9695295132a5719043238b5c98f718ec63d552981ba46f2a93c8d30b0d5496881806f0c5954160af9504aa47205c0ec48d58be217dc46a55218be217cc5a9863d16a134166828d030c8e3422682c63d0c823412a8fcdc51b7e0ce46be4ded8bf637b2a8ec14d0275546e02580471b5954663a287510be617d42b98571097a1142a8bce931d0e1e7c7235515890219daa89c5f10be6543e5b3863d16bd54362e985d11cf1541e2f885f704aa084aa80c4c5280d507e2f985f50aa6114a975c96112ca0222906c7450ea64832316c03d0c594a962f885f316c32d845b7863b16d13d0e034889908513cde2f885f3160a2c0c31d8b009e5317c42f9807300e219d2329cdf9032a069c3298dd91b2a01bc8814f19834e06ac6984a7994f234dc0ca81a71a6a4d9c6984a798356067c0d88dbb26ce35fa504cb530c762d52329c1950ca50bb697582ec93fb0d8c16b48d584a6084a443ce711d0615146d947af85ea1c62329cdd9034e06ac6ca8d4d0c5b044c04c91788c5717c42f9856b810a020c33a456388fe1c54081851086df1b5c3be916680af011c02b8f0080b7203c2c140598d261a6c16d40578096012479d8f1d0ac618a4315862d13fa015c3db87af0f71015e6bb8d7900923c740258f3b0ac618b44fe8629283e15ac02b8f4306de089ca1690d30c221b2ca7f40578ad617e40248f1d06d23ca40258f3b0ac618a47a3861500ae016c02c879f0ca62354443838a8ad7507c0248f1d06d23ca46bb8d7900963cec2b1862d13fa520c3148f4706c63c642b58f430f3e2824a808339026a3bd22b5c0491e3a507c1b18f191aee35e40258f3b0ac618b44fe86291e8e0dbc3ab942d0a5215aa4fec04b1e76012478e85630c523d1c316941f1af235dc3a0877506d20d8c7948f192a1a3d0ca1685310ad73cdc2b58ef48ac7507c0248f1d00963cec0278d791aee0dc41b783691e5227f42ad8563251e3d0c3ba8363254a3c64a868f4693fb3ca40248f1d00963cec8e58f3714f21dac3ba83631e324a947a3950d0bf63d0c4fe85312a0d4a96127950e94f3012c79d91cb1e52012478e8d79254a021c239847525ee3d0c53c836329fe544636590d294f33d1c79b8f190c2229e2a87c4750ced54363ba876b14f21e7c79b8a090a66541e19c8ef4aa0b044409a541f80923c740258f3b1af235dc3bc941f0ef2012478e804b1e76) (q (ReplayFast.packedGroup 6 0x4dfe36c87048edb1db49bf56f38efe1872b78c5eb0dbe23fab77c6df11bd10b6016842d2d455a86a1a96a121455bb6076921aadd70214041867aa9634bcca588702add31a2c48b56e782f22f329aed13f11de0b0c382821926b95b9610c837f06e91a363e488db11c2245c5fb868d076d5b8e406946c91fb10f447e90f2adc31a6435682b4ada3122cb6856df807e00ec15656dd82ea05ec5a656db89e65b6624584a89ee70f1c85a4ed39ee63f5c0cb8ed2adaf09c418e83e507855b5624285aaada7190438256d189e61362b67cd291a2a18f468f4d238c8e348a339c3c50d4619caa56c6b329595b3634996cb8d42128ab64c6db0e095b1e3c58630a303009c8c056c580d222bc27456c380a6112c01756c1849a08c2b5fc0fd2c295af616b82d50df64b1ab5dc165028d51e61179478a76f1e649db4d138c82344ab5cc0a7013212a2b5bc2d723a20b7ab5ac02701a55ace194967f07895ac633c860cad5f4eac33c90d2ad575a8c043847b2d55463e8c78230ad5b08c41b956ab841e1832982c77f0daa190430f93050f455aa635b828ead4f1294254804123055a9636f843d11fa1882b51c6132756083a940c48b0d864a04a9984a8ad43096c23a867aad3f0c1cb4ec6c50e3952e639c94b8a65b09bc996569ba48a23bc2ff82830e095a660b18146ad2f08bc3cc943506ea18e41bf87a2a97b1bd416b94bd0c615a5613b9128ad2704440a356918b7646b2b47c6b90ec217fab46c6d1095543a628490e8ad17191cb44d4af06dd528636b86b306de191ca505687a38e4eba8ecc6f5286a08bc31c91d8ad0b4c8cb38c92d0d1259c2939d273250d5a0e13686c50d5d44f60bd87e90fce1a24343872d22795a0623a844ea2b743048ad9392acff00940148184acfb1a4c39c87eea9a35344382567b87ae097c17290c1252659e64368938a6474c8c8b3450f8a1a143ab3bd49b23b64e529a1c31107964d0aa61c3110792530aad7c5eb2b5d56660a99598ab630534ad8548b8cda522a883c24f220d00060238000a2af1d548ab400388be000ab27c2592c9d52262eb9488abb31194aec554d82a65532abac15b2ae9553e0a6954ea85f507ca1755a788b6569aab5c23b2ad554fe34a953ea8e70554a3944ed82b613b2a84c45f2a11596e236965aa7d7070c9f5521b821a486aaf3c23b2bcd57be07195eea66342a4998560b8efa582aadcc0e52b71521606e9484828301dc0a05469829a51a2a3dc11128f551562409454a2731a5489c46818db61a02b2ac46d2ca959360aa964ca40b013c90254dd871a5372af8c0e32be155e60739578ab2b038caca558d88ce5632aeec24f2bb955ee0a8957aab17038cac55541846a55026c8c15b1b21552607a9548a8cb054ca32541381ba504aa43c167290d59d622f84daace70544a3b545f8902517aa1ec25b28794bb63bf92ecabb70954aed5665898a4aeab2fc4752cc957e612a965ea8470954a1153dd846a4f72979c6b325e5497e34a925ea8730e4ca1c50f38dbe43caa0cc47128314f463cc93d0a8130374a0453db84a24f6a9f7c0e327dd3c2e0778f0aa5b31e0c96c52bf8ed24afa45cc7831171248e0a5892292431e0c49049118f1e244247ac03d11e92b861d58ae0ab0f03c4afc5533812e561a02bc04500ad4cf607895328eef1ddc99e531b88de4c6a903c697240d44c62379130a23700fc88d564186425902b38d0dd075d59be33e868528054726851822f239147c612b91f08c671bd4319566d84a2083aa84c151082a151421395090b0959ae3ba8610acd311c425e8454abb711ecaed55f9812e501c37d80d0a7f34b1c37d92f88007012c2a28001a7f2000c00095f8accf011c0a8880ca6d7083c9b58210accb18a4228566381ee131496356618df6135ab2fc609042559760858157033604a2b2dc2472cb3057440656578d8a1c6ab2ac15d0f3e161a004c039113620340048424aca703ecb0a565181ea4be2856d0ad09d1593e38a90c30cf5593619c812c902f205c0f048e590362392a44c4bd0aa652242d2564b906204aab24d3190ce1591e0dc892aac8b1a4c35182aea1c309648705643814e029435740b5816a00bab20c31f005d58fe376848b2c7b1b0c357520582c24812aecd5d9084958ee3c99258a66b1f3c99a56398d86122c9409637aafa58d607a80a2a9bb0c6ca6e56338e7e1d1c3dd56318bea17cc3a887450ada58be2388450a8a314dc29a877922054faeac9810d27d50b76040945085ab0b7435182d4ac5b195ca1a562b84da0bcc02c82b2ac5341ec0d98f94ac4f251c3f451378ed244dab12c2f30811588e18e83df2195581eb0384a2ac43537c568561f87a22c4ab07c3232c1d528e35994a2ac3b03cc963561b871a4492b09c4e32c2558663a08376ac2f03e4b0ac09921dd584e0628f3eac231b0c12c87152382128ab07c39906ed583635a949aac171d6c946560984e602a2b03c6d121de1292b02c6e90c5d31be0848c6ea84f052ca1356038ace051aa15c121285558060d895fd811a57f2affc67121871b2486155e78582579aafec0dd015d57ee14c86aeabf320f409e55f783d20872afac41508b61092af9c021003205ac23e8088aa47548c05755f1812a5652af7c1c72b2957b62679406abd71e7c2c255e9a37a213c0ec55e78c2e088aa17c47302de154c2ec942f08a5) (ReplayFast.packedGroup 6 0x216642c888297bf18ec5ef582f8ce2427ac16c38d081160ae36b87e8b05318ec87958278f0e23f2c12c1730b555b9649988e7126a23ec3bf87590e821ce430f96e50f45608e23a82550cf51c4638886ae8c43012c0248620b0431b0c8d4581f971e0b945c154af8efa52bcbbe4d198c8218ec68c581d8b3242e2c0dc5bd286d6066239845284eb08a413a82d6b02f130c357548d8dae52348d858158d261fba0c6c09f031957363ba8435094a4eac8744ca588fe573258bd4d3162e3292648c3990f1e1eea58bcb171921604e3be87e28c1b1dd430641898a3a062258bc5b1162d077601281dca89b20ec430944cb0230234063580f8546594ac06c29d29fd602e3b387d6b01311e4020804d01ea47c2c03c1672205601624584f509454ce613b9338a96f430c21a94b6aff31b0cbfc580382124ffa89ec3f922795d2635d9748aee717c4bb956ef8f8e5bba8d4c7cf235110b6364842cad6709ecb5955ef812a57ba0a0c06f028160063c297a8a7af49dc9eb46218f061882b90c6c32e414e7e35d939ea87b1204a1e53758ed64dd29c3c6c1270d53be3b094eea5f71d7497d57ff80fe19eabfec6c30e315fee32a92c0a22b44547b081b11d8d5c763c8971caff3141c38e57f78d861c5cb08871cafeb13d426957f3879230a2bf8c25108215fbe2f986e90e36567418394f88d8f1b1cb8d57ed91de5fae36c84e30e055fa63238b64afcf2f843208be2afcb0e7488e53f58bd24fd4a78540f8212503abf1c265075d5eb63cb97acafc318e4b47539da176461c9ce55118eea54423d7c6c50dde1ebabefc6ed09ad5f762718706afb7137c8d357d98dae1c0abebc0e5237d53a631c94e8a64b1dd496084350c724c9429a51e186de250447391e10b9e53c291dc15124755f5627284b4a31b1dd429e853908664632bdec7790a6a14e421797bca73b4e742d557d383de57e2be8c89d08495f3e18397cd8d8a49babe5c6a109555f263e486e504ca23fabe3c175178d5f1697994f1084615e429a54f18eba53c2be1c6dd215d5e3e3ae978eaf8311e429e56cb8d86141c24084792d964662bdfc25b0e3d517e12d945eaf7b04cc04457bb8b1216e42ef57b9af722fd41e58ad6af730f241e78b04a5631bec9be513da56242f489e57b784da1bbc17a82d691232fdc4a38891100a14548b386870b555e9e28397a6af6b15c43cb9130af6716242f157b18c8243cabd7cc1302f22b5abd6c44d0aed5eae37686c309ea1c5abd4c6e322cd30be1e58c2eaf4f1b0c8d744478f2e111c2b657a585260a8435757a184da5b7c36286ef235e493c15792952f415e8e31c871eaf430954287579f8a0e1c7abceccf5274632f2bcdc5070bc95e6636b86e317614db62dc936c8bc31e8438185790bc14ec617293b0af2f1aac16d5795818a4dca991d66f26455e4e0bc8bc0af231b1438c57618dd25d82a58c64729615e3e323969aa7af1b0c020803b2e424f5ab61d6c30c6d5e36349978c98cf1be4633578da88e12ac23b8510af17095c88e578980fa0c32bc3c44908415e160b681e6af07010401d84aaaf031e4c8735765aeca0dba0eec0290305076e0ed805d03b952f613a94bcaec31afcbb054d78c8e535c979577f8c821872bbec77d23615dee86d9174aef31b5c8ba577785fa2762bbac30713b15dce2f986711d25499e35982e5273e499c949577186220d02bb7c3f706dd49b60fe939f24da0d02bb6c3f929853d9e0fe83d51ecd46be17e91aeaed70c443be940387ee1b941329402865f17fc19787a2a5db18f4976832f0bfd5da686e88eaaecf0c6c1c68374add30864982488d82f61f249c1868d111a5ba42d55765927e42eca6157639092077abb0c6550e315d7e0e6840eae031214b80575d8f2a5d6e3f787f10dee170a8fad1f512815d6635182b2aeaf1b94b0550d38d7e434abaac6bd2c155d4e17982b0aea324fc40190c0ae9f1b8c3f1574d8c7a22e2ba5c6c505655d2631e939e8c431b74310498187a2098435e8980ad0b0c44b37968529355d1e1fb93c4ae8b42d4a498230ae87444408c839506ed5d063ca973f87be586c99490ab0232505ab85c083072a5c2a681c6471a055cf613682f328f15ac635988fead57083cb5596b0aa93092caa4567787ea59dab9dc0f301a55ce607f940d84960c32192c32528195cde83c907d0f3e417ab9ac7930ead5cce01f803d06c15a4e0af9692ae6309f48bb572f8dda13d438d572da14a0dba928c79924a15c5627a97152e455cae1248230ae531b5c35a9322a3531bbc8d45727811a037405856838dde5a0ab77c5eb090a5bbab1cd63913b15c961dd86aea50313d494053d780f6010401d80752aa64f5ab91c6c309ea5b62b90c4f52e3f122c25353cf8212052c9e74eb5835e3ad2b8ec6f10c5d5c6e020803f0c255c6607980a2ae2f07bc158538b8bd61b7c24288fe927317ac9c5487d90fa24e2b8ad53309ad5c4e41788beae2301fc33b45e189be1782b87c17b02ea2d3aa5ec22b29795c3636484a6ae17051c1bb57098ed25a8ab83d2292bf95c163c5862eae071d043a487bcae031b9c47f56ff8c7250d2b7ec05100a618dab7dc6ad0561218e10e886310795b4e36a96d2adf307bc11856f78daa19043bf861ea44348840ec5523811e03940c89522a79f4f3c09c56f58c821dfc3d14673864619ca340c2190d01))) (q (ReplayFast.packedGroup 6 0xcfc60d8a99184f1d143a9830905fa42a41ba4c1f808211dc28590e2867f0cfc60dc6390d2a2a6434e8718867f0dfc68e8a990be217cc1708d27071a0ffc1838c7319060cfc60d83d71cad0cfe613863d162e0cfc60f4c27984e32b419fc3d7067d349e31c8d129a3b1cf431c85f11a3a17cc693863d249a34b26f6cded1bbd630e9368c2907923812936cd1d03fa30a254cd8c51532630c3a9926d1371631654c8d138e7a493254ccd131531630e54c83991a27344cbb958c1958662fe2d88bccb17b1d143a98376b17703c404458b99c2a38d41428d4eaa7b385472383391b2d519612790a89a4b020403f86749a2717cc6894d1b8a5e128a689cd130c8e18ec6924d138be217cc6898d1aa6df1c0471a527f8e8a1d4c1668374a4bb17c42fb829d04a2084219fc3110eca09840fe929324fe0cfa68bc00b28c9308e3dd848124f92a662f985f1153219c41cc87450ea649b41ba4a99953217c468b8a9b0be634846118399071a2dbc31e865316e5398608c953c984717c468b85f31a421d1439e87b916de2a7e31e8e92953b092c2074a998be2345c54f8a9b0be634843a286a70ea61cf40e698bb1846100c1bb837502c249b43dc8b6f0c7a545c7228e6115322a7403f8225189662e497c8be5078a0fd46544a9d8d3a1a9c92e90a89533100c2f98d210be2345c31e8e3304862a6454e808708b211f48548e7d057203bc96f81551b2a5a4c2c891a0a4db1d142f885f30e7a19c412787bb18ff120433a4c23839a62ec2f88d170d4e1d4c39e90bf317a32a45b798bf0c72308c9d28d2b0d721d8463f835b03ee17fc452893326de4a2263fc7450d4e17c434a85f32a0e0abc97b927c984718e42f88d170bee308cc3586bb0eda31fc3b28e3906220f24092926cb17f0734c5d98bd16de1d1439e87b8b17b1a9c85f8ca90be2345c2f98d210d2a1cf43ce863d0ce239543ef936f1a5562ee2f88d170be63484353869507320e343388b6f11aa31fc31e8e131bf207f42008405055e308ac5ccd751cc20afc719552daa5a3892c5bcadd29be2c7ac5ac47d0a21629e2f898a6a4cf097c9334c83872a0e6434a86a70d3a42fc1ff87190e3a31e623f940098e7320c639863d18f162ce34d86a30e314a8e3bc9733254562c62dd87f0b15f2db45bb864116e562b63779160b15762ac7e6819f1d9162ae0ca81ab1d7962a67c48f77057e3bd2c4ed89d1ec606ac758589d834e6272c53c51d0eea4f5267fc5b119fd629635a928cb14714742b954e1a9c224728f9c47d23e5628681b9059050a3ba2c4fc6d70d6a582a493c927126562760d88ec8b10f1474c4357cb8d265f2ac4dc03d007600fc7b78ecf03463fdac4cc99307aa282a975c3d707b64baa535c5ad14d5625e80081ab1db962562e985d12129624e2c687b6a19f0c94867466d8cda19bc044589189e61352c47d097212212cc7a251c58dda014c026848b2389465e3bf9196b11b1b8cc0957ed8d72474c31d97ed12855c1632e9704ab7b0f64c38514f8d7a453a472c03f2b7916d60d880af11ca16d2c45c02b089d28a602780530aed289e5148a27005d622636894bab10f1dac9ea5885aafa028a243c4870b555e0e356869b2f055e1e245842b2f0d4726191822f239e4edc8e483753107058c9da5135928221e44a1886b248a1aec130831107921d940fe939f051a0cfcc2383410c06119c1229134b1030f7c9cc90ab217e044ca0b4cf7823e06125b7ccf716dd61fe1e8826107ee34a6372893a91231e144484cf799ee534c2d88d28b0fb16eca1b535f81a24be49af587b83723cc29cec51511224e741db893f0d12459ab6ac5152da961e68ca917b117161de2388452b05b0facc164ce98f0a459a449c89319d161d639487d4a2ab1e1c8aa4d0d845a4fa2449c89329a63432b58c5e92d614986132935924c2429a403c807076960ce1329832a80317cc2f88676927724ecc3a8729280161d68b38723127561ce8a28230b0e31ad43ea586f8e520ed2c36c6370c621074b40515184da4542c35c255042109ee194827b078961a6ace80bab0cf0c8c3bc838d07be0d6ac32cfb5037a3cb28aac6df22a9618e3c2928cb0c3093c1b951518df245425abc099005d224e2d88b568e5b1cd439683f71126483ab38d66f264659c43ea585f8ef200fc01e835e8abf1de418e97330abd608e88d8637304618c2bfac48b2fe950560f4941527b94e0e3e49382b0bb18f4879582f8a2a05ec2d55327a64e60ba9c1c17b090a5c0444788dd108f4e0c39a85aa839705ec24281cb108e461c85d85ab0e6a483aa6ac781087a1b7ca6a52578f02495ac20c5e93081616e07796c4a9d71dfca75585987be061ac2bc6ad0945615682885fb2041614e97a92b6b0a318f4490584f87ee2e3ac26c639307d535631e94d4b0971bb4269584987ee5282c23c29101ce0a32ab6d56d107d611684b85dd202d60ee1fb983ab0870e3420558418d76479ac1fc6e92331112622484d2b07b15e426f85e6a37705640f091bb070960ee132913ab07350cc36884a2888315fc220854ca7bf1df4bbe93df29e160de5d5935b171d60d63c28b3cb0670fd41d953d187ee1fa28a7c25f120541b6183914f20d94cae22697ad26564f440a28490a7e31fa43f3868927e15c0613297008d1b1a342d558318cee1c7a836c6c52c8a1c72441d06d204d) (q (ReplayFast.packedGroup 6 0x1a5439e83530bb21f5c65fccbf196e16c46624353b2260d4ac8dc7ef0b8164660208751010601bcc8bd7bd2b6932fe2d985af19810d4e352849d0d3a02f426b912101f21d4435386950e7a10bc29c81670fae4a6465f95172a6e100420290f100460d4c1ce8134997f333c2d88cbea24303e402087450d3a17c434a85f308f631ec6cf816703ce4484977981d0ce156d63a8873d085e14e40b395b50269364e7348dd5322e066c6c959179baa39c424e8e7b08ba038c3a28751322614bc2b68e830b9e42b407195932d2636cac89c49d322639fac8ac49d1cfd644e2f984af226212cc73a433f8d3a17c434a85f30ce20cfc38e400180023a3ac88ce7b096639c2c87c161276948fe027811916ad00060008e690ea21cf491f8539093a64346bf81b11a6d64362eb990b820257ae0b781e6a47f00043a8873d1bf648fca0f8538a47f02f434e86a509ae48fcabcd3af0b8d48fe3a8873d0bb214e291ac7510e7a14e435286950bb205bc2548e5181f2079a6cfc0ff0e8a1cf412c833f1b3e01bc0f38405303931ee3a8873d0a71000673480410d2a14bc08980010ac631ecb5c917898f737c46f980bd0d3a1a9402780533206367426b92351bdd158e0b391033102061a000c52f008a17cc23b849d000244c42b18e831a9637d47388033011a03740da816708be3944881959f06aa390c708815d047e203440c9579080638c22b1c0450e8a1d4491f862b18f637cc69b8def0a8215cc019808d01ba06d422f95051bce0d54acf8ddf1bca08fc0ae880d00d2206446295790b0a378c3cf85631bf148fe2ed8dfa98f701142f885f70c5637cc69b8def011a03740da845f1bce567c6f2815d18f6020c0af8133042636746ef8d1d0a8a0deca0088d32bd637e263dc62b2b3e37940ae845f0066440c9da83551b3a377c2a2823f06f6203446988190b0a55e43ce879f1bc6593c6fc462b82ce4aca000c477093a14bc02084af09e613dc27a990b097a48fcc8487450e7a37cc69b8def01ba06d46f3959f1bca00040af862b1b3a37e43de85450f3e31ea000d59f1bca057422f9103276a0d546ce8ddf0a8a08fc000523f895e044c02287450ea2640c2b985bf22f2057c0f39505056a022c1a98df31a6e37bc1c782330066037422f8de502ba20346f58823247d642e6fa990982ce079ac83c54524356416977981cb2071d143a8804f00a615ca527ca4f14c616b45465369809a4da2c80c4011a39549e9e19526b1ff05acc7ec47d0b49331ec758cc69a0b17c42f98d04b1f704448bc58f98ea21cf429a570f809a5c3ac3bc5f30bea61dac7bc0f303cd2d5e2fb85f500762d5ac7ac24b059a42a2440c84d110257960aa95e4b1e717c42fb986b07d6541aa1dc2452875335e04680ac98f3096c3da8c7890b303b40ec4389809208ec40441ff871221640ff435d8ea61cf492e835d19ad63c604b80bab1df1a7435382db28c9632606f80eb1ac9501634e8695280a6324a328718b193632434a924f235e63b61278c78b1930bf434a873d0732103c3eb98c8b1d718f431d8b6eb1d306f46ac58e5b1ca639e0db81b91aa945be382916f30e1308e3a285f10be61cf461187b8b1cb36740e18d5cae1f00f42fb85f5013e044c01756e7ae1e5b9c56157f3995e321462d83d3161532bebf983d9079632babf9cb79079a2c7a916d22d195e5fcc64258e39b4636d430b8dacb1c318b40369614b1bf382456e58dd8b324a62c6dd505234963166fa8d931a9651a46d9522fa45e39b28a6d14d1bdd630e2579130a7cf095c35287510d2a1cf4254853901f644729ecd3d908da11ac73c53d9a7ce3a12936c46108be3a12917ce7d0c2e387a8a6cde10c2e37e272ace931cd217ec70a4e4f9bda37e270cc25b0e8a17c42f9873d25de367cc6b4c079c1230a456e83d3180d38267048caf07b62c7a704c3d1079e2de215ac2b51ad31cf434a87d695330d4c87744ed84b631e219fc25928010ad6c6282b504b62a6437e869d0d4e17c434a85f307320e3433b8c7931b2235404084750902382472a914d217e0cfc9168e051c9a393c725804b235e1c74a3284051c32379c11a84ed095e12cc06b8d689cab1a7434a83ff0e390cfec62838d190a235454c86a70be2453485f98c2856b631419f8a99056a49b41c6922f27b23952936d8c5067e2a64353926d071a48bc72a90bf245949b6c628a990d4e1a541c68307245e235415742b5b18a2a6415a922f8d3a1a541ff8718856b631419f8a990d4e1d4c2f88e5531b6235470982b52a4a0f0c8a6922d24da3212916d22d245d45363538695229948b61eb83d118b50ad619f98c511aa384c72a86a70d2a353415a828b18522fec85f922cb1b70e34c6253d991aa4f6464258d98be217cc12d98d4b1af1a7434a871cb1ab11ec33b434d84220d341595853b0a61e8ac69cd991ab206f46dd58d1849e08c2c67d39f114a24cc86058cd9bbe379419a8de6b197092c85458c9a41a6322c62ca99184e6312c61d8c3195d6316c62920d153263263a2875306ee0dd40b0869d0be21a542f9871d0e3211fc080824f291619dac63c23f04863802a02c5f30bee5012c62c5f315321d143a985f7318a0dd2c56c2fd31596316207940586120bf41184d2788fe5a7a68ec7450e7a1eea656d0a92809320e2e98e6c98e717cc2fa855b08a5306e1838210867f) (ReplayFast.packedGroup 6 0x1d1434e87510e7a35fc29c94270bae36742ab991a82830004734814106a637bc41385f32262014c05e869d0d4a1d4439e8df109b2507c6f98469145e14e431685cf103e36ea413cdef0be644c425e8df486a739a42f886950be60d4c23b8101093a209c91a96db0a0e386c5948b2731ba63ac73948278be644c4279810124690d4e05e8e6900821a7435285f10be60d4c23d882700a644c48e584d90b724d3c33b8e19251d209e352869d017a135c2f88e6906a611ec02087450be625b441386771c324804734847b0be217cc33a896d0d4a357c8e04827817a1a743538259049e38ac70e82d9057a2b8a1a9c0bd0d3a1a941a984d71ce61a742f886950be62ca442b8b2686a71a7435286950be644c426c941f05df1c5c94c952e8283000405e8e690d3a1a942f885f3086e050466082ef06a6135c73e8b29164e18ec3d88b2a86a7209cafe941310322054417921f281223e41a98d851a8e38a46c58e3b06ba59347034d858e8a1a741fd87ef05690d4e41395fd102a487ca04941302021d1434e835307f60ad43fa85db24690d4e47c83531c76351e2028e2886a714bc41384772bfa206406e8033086e01046a3920506a5351e02282331cca397247cc8272bfa205490f940905722064417921701ba00cc02280bd0be617dc15f82bd11f254b4118824d049208cc7228e131cca5934742852f1b2923e608084370ea21cf42308245101223e409285391a63177491a48f9893a010447c8d31009e25140888d8a9a63351c297835388ee546424e81010d2a48d4b6d85db06a523e60a4849d02021a546988d470a5e48d4b6d85db11f1351e2f985f71b0635ec118824d029e361a698cd8b1043643c08087450ea214bc2b685db03cd0f9e0a5980285df10dc23d82ef01ba03841f3849d1bd634f2177c47b086e0bbc40c95fd10420f9e23d80bd0d3a1a9426b8d471b2625b4ac18259049e0f9c71682bd1c3d209e24e8d4e85df11ec21b80bd1b0a367c177808d07ce20860808e1b24690bbe05e84371b3e361402280cb104e208443a9217015e0f9c24e8d3d1a621bf41779405046e34ea698c82f0be211ec2f9867525de08cc12a8d3f1a7200dcb268e651a6214bc6a452359b26079a70dc7450be217cc39e85070bba19c497787ba87cf11ec34e86a50d4e135c6a3896d1b262b8c1f395829b3f11ec0208d9e9b0b11ec02082b928ca361470f82bd1b3e38b26c2c47b1b0a37ae2f885f31bd536166c282b928ca385c15f8e1a9b0b20bc15e82c11b0a1c547144e6588be59626c2c5f108f61d142f9873d0cea19c4977927d04aa389c700964d1b0a14bc3dd4cc18be217cc6f88477093a34dc019808d01ba02bc40c8815243e032c15c8cc128ca378415e8de31bd71c5493e4cc1905e01146fc846112d637cc2978d7f284e36746608de502aa091c4064cc186d237841608dea92d7118443080450ea21cf42bc965b0a723794a9b8ddf0482599c6ce83691bd6579c6f048f98e8a1d442b6990f06a7221c5904141886e11740008e6906a623e435284df0d2a050425448578c761c5c59541419cd21a9421b869d017a137c26b845d01c601146608b2310ae16b40a048579b2625b42179583046625ac2f98b290be22c9c3a8873d164a13a445f880d10ae35f429c81550b32371459698d90c7a376242bc52f1ba203e4020842f09d2560c45f823310ae2034b33815d1b323714a82953712264414196834f1b7e370c6e08dc705064f72660c0f90d4a10dc34e80bd09ae25b43a8873d2c2e48fc31693a5165e14e42f88b270ec239a46c9896d0be62ca43a2869d0d4a1d442bc92350aee2c8c59085ad0f0e2c942cc97f7165a535c59548f98d4a1a7405e84df09ae038c02285f10be636ec47c923f1b3a2c9c594896d0c5a2d5c6bf8107029631ec23c942727fe20c4119863f115637e42758cbb8dfa19d247cc4df145d0d4e35284370d3a02f426f84d706a623e465cc5ad164532de2ab85c291f31a9421b869d017a137c26b814087cf093c16c435388ba038c27488bb243e57bc73241418d2a1cf43eb8b2e800302f4734869d0d4a17c42f98001028236ec1a9849d1be2038c0d0819b1bce35fc2978df30b9e11a440f84d71bde12cc2748df51176487caf895ef02ea05dcc728c87196e32e465d95052d260f9c2dd82b519821ae43b088f8903f038c05e869d0d4a17cc89891cb095e136427485671176639440f43539b76067c69b4141800239a41a9814108ee28be34a86a509511ec634e86950e2d05066c986a50d2a12a408087b10d2a1a9425481011b2617cc0a091310ea2011405e80410e7a14e451780710466251408899131ba234d46e68d9908be00cc06e81510a8a016c2e681e6b227067c6a74a2f8ea21cf429c86950d4a12a40808d930be605048988041240a56d40449519145e06840cf8d41069e4832517c0451ba234d46e68d9908be00cc06e81b502a215146e38a2f069e0d542d78dc51b7e08fc02d4d9380821d44041806f00fa05bcc8b4141817a1a74352814109ae04046c9816f3231364e352869d017a050426b84dd0bb64aca0a0c6a500821d1434a85f300a6472c4a284a909e613dc25e81e702de05021a9c0bd1cd21a7435285f301f212741a99131239613642dc941f3232079a1a9c0011b260d4c7344cc58dba4a321a9c6a5093a1a7405e84d73226))))) (q (q (q (ReplayFast.packedGroup 6 0x11a443a80710466093c12a862d1c3a382c6e68049006e065490940b585e239a423d8c7b00021274a8681cd0e8a1d4405a88bb10ea373c91f862d0ae636bc2a285e7146522ee22f804b02b601c411982550c5a36fc01b805b0a821514b498d98816b0bc40008e6918f61274a868195016921d62f885f3280219d43ce86fd21ed02d60b9845f009600040ad85f10bea39a423d849d008217cc2fb88751176500433a879d0dfa31dc0278111016a470245dc23304aa22ec706487588be012c000815b0be239a423d85f310ea1bf427790f7117e1e7491186772bb6160c11985410a8a2034b4980371b4121d622f804b02b617c42f986750ce208cc12a879d0b0e23344699223243e46f4a368cb3006e3582178c5f11cd211ec63d8001093a54340e685f31cf2288c3168dd1032a21d4737804b08ba0bc433a92ef0466095465a8e0f117700dc90948758002065473485f32396150490d8db10ace3a0a178c6fd1cd231ec00081cd093a5434511862d1ba239e4352845d09de22ec461921f10ea32cc6b780f12a664704b08828104660bc47174cb3837257c2511ce79009a014c79491c51ade39bc25985e7144531de87b8dcf1cda641c6d74c1f88f617c42f992ef183e6362066c00101be17cc73484772a32472c6a38d372a36127465980cd1a9a35246998d451a7217442a2824100b50336734849d1966000406f85f508ee010434e85f72bfa206440682331bfe31dc028802f0112040c0664d31836e21ca682c5f31cd211dca8c91cb1a8e546c2fa87510e7a14e424e8001008217dca9b8cb31a0a013407b970f005e4474045823304ae34c46afc0eb01ca34f2698cd371a62202490b80af0ba235226a3d26d1cde11b47394d3782b605346d84d31a37a2024427921703b202bc69981b71a693416659951b1aea35bc6b08d2f1aaa35ac236815b0ba20904072854500b533063808d65096638aa65bc04b0092387265ac15b02b23902659c037006634e2658c045000239a42f981b918da076415c8849109e487c9f684af226231dc8de80371c1a57c47054c77846642a46ff4c6d83724884b234c1b81da550a594cd531b1a363c593c4b310a12a7e01a80371b0126ee6ec8e7d1b6a5bb44b6ce852a8a39ca47ccdd11bb21e7c6e2462b8be631b431598eb0c8e31d2439c10d24752086c7a882080c7013402086a50d2a11e40b898bb0951000600080631bf51c4e12d911c82830d54a8340639cd2018c0a08713246905060a08d770bbe364c34e86a50ea601340798a2f2242025ca9997f701a221cc0c383e125cd21ce17992990d3a1a9c34a99150f622dbca8b840105ae0abca9b953e8f634dbc74940639cd21d4403181410e7a14e424e8d772e1e353c0cf8dda8e271a9434a81010e25018e73480630283050419fc5dd32150bbe260913082831a7435286950be612a415a85d90b12472c2698140856b03e4af540639cd20ad403185f10e7a0bbc23d8deb093a04043a286a70d2a17cc19f87bb0ce2576c27a82b131722b2a19fc25b31b20e84ada42ef8be211ec02087450be61cf419f87bb25de38648e2896c80c70bbc031462b8be631dc63643539a0a224a177d2991cd20ad43a885f10d2a17cc39e849d0a720bbcb6d85db226258c4b498887196232cc54f8cb485df39a423b810105de14446bb84c51d1d0bbe23b87510e7a14e40b380410d3a1a5438c8d77009a47ba15ac0410d3a1d4434a873d095e0bbc23b8101056a14e40b383531aee0134315851123de1c62315d2990a0e54ba1a9c2ef056a35dc080847700821d4439e853902ce013404482330be612bc70d85110d2a534ca4595db1bd61274257874501a6035c04582b924b2171c6a58e111c620a1443942b5856a0bbe25786a50d2a12a40a0d4071aed018e34e869505dd0006734800102820d4c73486a50d2a018c3158167095203e40f387b10c56059c2f984af226217c44dd88f90e8a17c42f9990531b926ee34a86a5095203e43a2869d0ea6489cbfb47b18be612bc898847b10ae26ec3d892a493771d144db496b8d3a1fba315c7510e7a14e42f984af226218acc8848f98ce24a9442bce7d096639ca315c5d90d4a1a5423c84a9196e03e40b780410c561d143a9922680c739a403187510e7a0ad429c48278296503a410c7450ea60df23fac69d0d2a31e420287188c5702241ca98bc856b040469840639cd212742f984af226202f4020816700c6013c08888211289018e734852f08ee127408085f3095e44c43a287510ae6018c40c95fd0c56352a031ce690a5e17cc25791310ea21d142b985f108ee127426f80410d3a1a5439e8827110e018c3eb85071c3663743fa82b50dc62cdc59f8b3b167a1ae4a584063820212bc2888e711a96018c74148278a5e17cc89887510e8a15cc23b81010c57176c28892590b8108862ed862a80c70374019922302ce040402280bd0d3a1a9c34a845f00c6599c7328da72a6e44146d08da303d208846f5825b05b236941588089050a0af44dd42219b462184c71822080c7059c08085f10bee08cc044805100c637fc60d953080c7018c119845f0be217cc33b879d0b0a15146db43538be612bc8988def096637c46fa8477093a34dcafe8819105e0d4c2978df310c234dc06e8033008a02f44b58df91bd663bc6f18de1057a08dc10e8e6503d23794a9b8dde86a7) (q (ReplayFast.packedGroup 6 0x5ef23dec033015e57f40068d751ac655ac6b543b783d60004743815b0be239a409784770ea21cf429c8043008217dc02680f7049a2184072880f046637fcbde8212849b1d1439e87bc83db07ac0008e8702b639a409784770ea21cf429c804300821d142f980eb076e07b402680f705de351c1268cb7101e21843ded0e30f79203eb878033101a200440c80af01160034047946b1b8109360f585f31cd204bc0f682ef1a8e1d4439e84770a725c3c1db800101d63a1c0ad85f1008601041268861101e012c4bd8983131a18f4739480f806617c48a3880d05020a1440c911b2ba236fa0f6c7510e7a39a409784770a7207ac1db800101d63a1c0ad8043008207b440b824d10c20b6440748619a9a0e6e2e892a50a0e5482126c7450e7a1ef41cd824c902f17c42f9804b008a25ec4c18d6b1aea18ec89884f51311203e01985f1101a451c40c8281050a57f488d8d60876f091411e82431c2654dc72242d99cd217cc6a3846d226212f474541ed800203ac17081eb1d0e056c09780432a6254d40f6803305b238946b1846d2e0d0b660008043025e39a474381eb03da00cca9a82e12a6203ac0ad82d91aea11b42e8921285b300cc2f995fd057a206440a880d243e351cc61940883db1a9c34e82e105b217c42f98d4d1a5e34ec2e882bd15d62bb4574863b0a0e2bba0f5c0011d0e1d4439e8e69025e11dc29c80430e8a1a7435387531bd6357c0f6880f05b207ac69d8d2f1a7a0af44ae83b683d754d473484771bd600042f9803303d6385c6b285d12bfa230c40c8c1f1c4e08e47328e2b1c6212f4898480f83da1d143a9804d076f307c1ba41ed80a2203a0f5c00102b607ac6b185d1102e57f20f5c6a70d3a39a423b8deb05b218e42f88001046e23e4afe82bd103220545758ae126c2218490f821d3022591c0f481eb03da07041db97690c0123e673480010e8a1d4c2e888c3183e359c1bc9505065a46ea461cf290a0e25d242bc25b2381203ec768c1f1a39093634e86a70be617dc1268231220a040c98e412f945e010e0008e6900821d4439e849d0086036c07680eb183638b4026809722f202ec72681ad101e14e424e8e7d009a010404b9179093a1d1439e812f085e28cc9f387bd2549203e63d8259025e4702021c7510e7a010c29c465383722c9a178c195034e35f205ac1a71b1d010e05a8e69093a000434e86a505e25c3c91f862d00a6640c26b8653008635d44b688571439010e029923f1a6e4f64a86880f1186010c45788c509de39e47368daf0a8a160a021c0430be223e431e8645129601a247cc0430be217cc539894d0c9e01a2461c5f10be6191c3208a72901f014c91f8d3727b2543440788af118a161c73c8d6f1cde12cc274480f8d4a1a7402984d700a2010c91f8d3727b21a542f9880f0e3654c40348949129e2534660922e901f48fc69b85f10bee4f6cc078dff00d206b401b8e048ca7640c02980510be217cc4c2897d12e63884917896d0c7a18ec87b42f1944639a424e80b527b20004a8682f12a6e230c6c89505026a28cc3298c770f3a203c47c8dd8901f39a424e93d90002203c4dd92230b0e36c47078047006e090440649bb909a07640db98e728da36ba329c0011b224f64a8681cd1cd20104329819511f317cc6e88dbf1b3200dc120804700b615042a291cb1b99230e1788001069e230c469c1951b09230e34a82f12a6e1d44734849d016a4f64000950d00821a74461871b04ae03ec47c88d31a6e013cbde48d38d3a1a54734849d0e3603ec12b9537000232c44dd8dff11a60134217911c91a735844698d62937763d41b495671aa923e66ec8dd11b7e056c01b824111a63704c7a8d59008a484a469c03711f1230e05a88d31186376247cc0492425234e17895371cd2127405a80012a1a203c461d4b3254922ee02798fa901f39a424e93d9000201042fb85f51d0a26ec0ad804f022232c401780971ae90bc6734849d016a4f64000950d00821d142f885f30bee17d439e87bd196a0bc440788bb18ee4a9402781111bb200bc04b8d7518da32c415c93db1c665caca9648bb800232d4734849d27b21a743a985f10d2a17dc39e86fd0e364f6c1ad80bb012e22ec46188d2901f02d4734849d0002203c37e81951175203e000819505e2000465a8745016a1cf43de8e69093a4f64a868dd91ba2373c6e288f9035a091c5b78dc70e020d546e18dbf017600dc04b8d59008a203cb2a42f1800232d43a280b50e7a1ef45118e69093a4f64a8685f10bee541409a8a3318ee0bc46bf8215054e36160d68dc698ef31dca9c4a33893a01042178a329aff06540004c77a54a26ea519c02300421a7434a871b29f203ec18180889377000473485f31b6a26ec90d85412395288e734849d016a4f64000950d00821d442f885f70bea1cf4041806f00fa0524bde8539025e54149749525042600bc04b82f111863764469ccb11ae9230e3a2873d0f7a4f6400092a50dfa22ec6588d6d1ade359c3cf90f6917737446e788f921ed0bc600081cd1cd2010432982f1032a37446df95271b310bc60ca88f8816b39a43a2847b18f602d404181692402500205ace6918f6000424e950d0be60bc40ad80b500a644c48e5862d095e150443a8dcf032a486c6d785671cf521d623484e923ee160a05ac00105e2056c734847b18f61274a8680b51cda) (ReplayFast.packedGroup 6 0x473480430a5e018c24e8f1900ca357c17881530199057e0008e69008614bc031849d1e3201946af82f102a631e4066cd4d2b7e02d690b882d02bd018e03286a50d2a12a41ae87bd00c602d473e8e33019a090c72240b580c6019417780b5048e091471342ef9cd217cc23584610ca639b4426805305de44c205ac80f06ba0bc4acc800080c71a543de835d0d4a12a400082f1016a018c06681a70f6103361788001102e069c025845d0199018e03280431cd21a7435385f30bee08cca98806305b608c2066c00105e2054c06683e71bb248fc6da47b18f621a7434a80650f7a1c6c9524817808639cca0f8e8a816b1ec4021869d0d2a01943de871b1cd214bc00080b5254a39f23d8ce7f00861a542cc869d00ca1ef438d87b116aa203e00081a705e11ef60218e690f7a1ed4c6c47bd86ba39a4021800105e211e42f885f3101e19c433a858d046609548e58817034e0004178815303c25664425845d105a1ef240bc2f11c7e38344408652901f0194c6b47bd85e200047058e3d034e5932329c35d00020bc40a98e69008614bc05a81e086bb019400080ed01d638b2177c82f0d2a39a402186a509520004178815300821a74a0f84d9012e45e408381a702510b660218e690be60d7417782d91b990d766b5941f1ae10b662f982ef2cc639c2100cdd91aea598c74540659cd2010c23c86950a5e1a9403284a91bd600040e680410be60b6402682ef31ea60241ae8dff0402598c7308e8b1ce21184c6242019cd2010c23c86950a5e1a9403284a91bd60b64c7a980906ba37fc2f982ef196e0bc400081531cd2010c23c86950d4a01942548deb1d26353c6ed8e7501ca080216cc00105e201940218e8f283e194c16c8d2f1ab20ede0729461277e04ba16cce690d2a010c352806509520b6423c8deb0002205c17881530206010406f83b7009e05944a28089020e08cc09493ff1062206cafe8d4d08c23512329c2f11cd2010c23c86950d4a01942548deb02060004020941f2b360edc6978d751ad635542309469048e08ec6b395c31ac50ede178806505b20edc32995fd103220bca138db68ca731bc69943b7800206f40e08daa85e339a4021852f1b2d019603280010ba66454734420188c20332032c2f1301e03ec2fb85f127b639a424e80430a5e11e400080410ea21d4c03280ed1836363c7068dcf009a025cc7a980928c245e470f8e3f1066048c19c8165011209641008e7c80cb0bc4c078e69093a0b64021852f000207341db8d8f1afa194c6a981b90f7a20a490f88af1092076403284e9103e12cc6c647bd800206e473480430a5e17cc65993ed31863632329c5f70be24f6c73480430a5e0edc6c0849d1b1e0bc4c078a9f08f2000402087510ea6013404b98f5301245e46c18d870246012411a815918e6363422e96e2876f03ec7348043076e025cc04927f01a10ede178980f01f617dc2f893db1cd2127416c804308f2000402083b723e2194c3de880f1b3217dc2f893db1cd2010c29780fb008211e48f882f1301e547c24e8dcf0ea61cf41af869d0d4a17cc0b28c730112135c12c824b1b8237346ec84b318b9203e08581b92a991ef600081531cd2010c23c8d671ab235b46b08d55047e31cc6b5804b08ba0332329c001026e194a1dbc00102a6013c029880f076e194e084954d31ce63a21dbc0011b5a35546cc845d0ca50bc607d85f70be24f6c734849d05b2010c23c852f0002010434e86a50ea61cf41b082f1076e60248f88c1b009e014c26b87bd101e21846d68d551b4236a4259833b13e521860008153069a509a407c001183635b46d781bd2a9d1ef6352869d00a6135c027800102a639a4021852f0e7a1d4c1b085f319061ef47068e4d1ada36bc19d81bd281e280c21e89f28f7b174c00043b780020edc2e9800105e2054c2fb85f127b639a4021852f1c720b640968833110a127471f955f1c190ede734804305e20b6400081530bee17c49ed852f1c7204b44198885093a0edc02f80ed070a38fa1dbce6900860bc416c800102a617dc2f893db0a5e38e41cdc12d069b20b4adf42f19cd2010c29785f70be24f6c54f80fb093a0b6423c80010082363c2e980ed05e2013c0b28c7323e202246c68d870466012c22e815924250bc673480430a5e35ecc5e8001029a39a4021852f093a363c2e980fb05b211e4020980923e2354c02981bd1b1a117459442d99cd2010c29780011e320b64c0782f1035a3622178c1a700010b6673480430a5e0bc4000424d8be217dca9893db1bfd07b635385f10d2a17dc700834d11a907ae8688c7082bf345c057412f83225742066c18f02164ffa021c0cd000206ac0218d4e819b3a1c3a8873d1cd204bc23b85390086000402087450ea607ac0f680cd076e093443080e505b20e6c125911d0112057c1bb439b873638ca1dbc5f10be6040c28585091c66174450442d99cd20104097847703d6203c06680011d0e056c02185f3049a218401983b705de205c3de82d924510ede0008043025e39a423b8e8703d60104066824d10c200cc407815b1a8e32dc1db880d10321ef2066c1eb0ea21cf40978539009e0084037920d1a0a54dc06647bd83d60004743815b1cd204bc23b8043008217cc12688610f7a02bc8e5808b2a3205148bc480f8ea21cf429c85f10bee08cc6ff95312a6e084cc5e804f0206))) (q (ReplayFast.packedGroup 6 0x250cb0594af248a53b2021d7a715c100466db98bd0022010c00084230ea21a9c34a873d0802101415795370a790046021816d00aa004406d800108461d4439e90ef003e008c29e8535026a11f4bf240558d2a1a9400084230945010e03187450ea60334031801100ba07b46dd810d00861d443a9812301b6008c3e880551bc603846ae82011bbe008405d821f1bc207a4000815f1bde1054030805f28d65f4205dc0630002108c72780ba843f11fc127911d317908063a287532a6e0dda05dc00100c600443e887510ea6048c02a8de301c2357421185f10d2a02ec2d985b119ca52eca0340bb8002108c3a885f10e7a2d1429a85ad1bea175c5a84055804636ec00084230d4e1d4c2f885f727b602d405d8e4f1bce0f0c0d081312b1d010e0318dbb002200ec06d85f10bee010c6ae80e1012a378c9ed80b51bbe087c02a805330ee11c410082ee843f17dc2f893db0002108c05a8e4f1b76010cc7298cb239e2e9c55c81791785015600080631bde10546fc805500be00e46f0914d03d200543fc889f10be563405f821e83db00440318001084617c42f985f7060637c40f68b57008601440298d5d01c2378c9ed80b51c9e453453941ed8002044c0f643a9800207b6211873d03d90c0e031830280bb018c02e83a88607038c0778d5d1042378a02ec01101b60174b0a93a50002108c3a8873d0606044c29e430380c617cc5ab804300e601440298a8d1aba45340708deb1bc5017600880630002108c2f886950bee1cf43d88303008635740708de327b602d472787d700b90c0e3a880110f62008c3a9812300c6036c87793a5004236ec00084230e8a17c439e8535026257cc32983032a6e48f2181c0db002243bc031806100be00042118ddf06060a8c6f180e11aba057c6f78415084a2274727824f1bc207a4a3546538be22d8c67985af0ca6341a181c47d01b643bc01d80630d4e43c46f380b523e20c0c0d08df9319a3cda3d8c06307531d143a980cd9be2038c0778d5d1bc663d41be405d9b7663942f88bda808700ec2fb85f526d100466a783a90086004407380631bc6036cc848c7a802362f46a780dd00c60044c7a84051ab90046c5e80cd016a010c177987700c60174030805f00021ec42028df31bc245346f784150a8a110caf188ad002255a23d8d8bd00c610146ce42ef8e8a1d441778572819b353c07380e900c637c40668e2c8087353c0748e7f0752036c23e87b1008614443fa98bc80871ef46a780e701ba010c6b247bd819a1ec60318dfa8753353c03182f107521774329c5d71be90ea60748e7e86bb1a9434a84aa85e3000421198f885df11c4a8c40cd880a62f2031c06101b6000407280df00c60334a9d8d2f016a63d46a68d3b02be351420a861705de34cc1788d35021a06dc1ae8443108254721aec15f1a8a000421186a50a8a352c6a484c50bae11f4aa942f1acc6352a177c0e5019a018ca9d80b51a9a037c69798f51a76057c6a2861705e2013473082ee85e300042f885f3007e0bc453842ef819a039403180df1a5e63d469d953b016a35340af8d450c2e1a9c3a985f31a6a0bbc6a083c3162e0ea46a142f18bf634e2177c0cd01ca018c06f8d2f31ea34eca9d80b51a9a057c6a286170002497469c85fb1a6a17c42f98d4303762f5a066c06301da1a9c3a985f10bee1cf401d93db019a306cc788e0d009a025cc7a8e4d1c3e0bbc1ae8dcf07860bc445d83611b1e396c19d83a903762e421aec5f70be24f6c706862d1b1e5504140965285e30334031882118350bbe07680cd0bee018c2f893db1c1a306cc7a8e1f03d2025c429805f01b651aa16cc85510fe0e12066c0df019a35da100d1f13179057e260815e819b033439e80010846013431681ed8ea214f2066c09700c603348e8415f8be617d4b1740cd809a00ec04b9179020e018c05a85f70be24f6c25784c509821d4c03198f500aa000401c86a70be217cc7118e111baa39c474581e9082a17ec30b958d19de22a43fc83c502fe327a05ac47f1bd502ce20a843e80cb218c09c406381d6357cc6480ed1c5a501c021c4c51c610006734800100ca010c6af849d06b9010e0008e69008614bc0318f1905e2019405a80cd1a9e0edc0598233048a091c12081ed1c4d02d603182f10086000405a83b71a96507c6a240b5800239a4021852f00c63c6405a88390d2a1a9425482f10be60b640af8109284e06f4418951d10361504afe91cb1a89057e734804308f2057c7388c731b65057ea0f8dad2b363732066c0011cd2010c29780631e3202d41788153006a012c40484611a9e0edc059c0b3103220bca138e8f1b6e566c6ed40b3800239a4021852f05e21a5435284a91a9e0edc78c80650be217dcafe80b305020804c3598b880c739a424e80630002174c73f40b59cd20bc4000882d28c2018c05a9427019a12740af923f0ba636ba0afc0630002174c6e740cd808634d4699959b1a95018e00082f102a600d40328e69008614bc031849d1abe3c64066815f05de212c42680b51a7a50ec6a242ef800239a4021852f00c6127478c80651abe0bc40a981e082bf03340318e69008617cc89891cb09ea13cc2c68352819b000473480430a5e018c24e8f1900ca357c178815302be0334adf80011cd2010c2978f1900ca357c1788153105a02d40968d3f065a0ce4a838d38819b) (q (ReplayFast.packedGroup 6 0x274c50386e525d6582a510c75b0ec6281a4f9c9f30ec21d8c5108a2b929227ea4f9c53d007a010451589e31302555c372892d13e628f2515c7d10d8601aa512c53d007601049e291670dc65c844ea4a2387ee4e52444c53d13c61b943e2803b0082537c3688a1504ca0fdc9ca888f111223fa4c0c53d13c600fc4c090c1142a619c5024a2194ea230e3b488c29413437485283f927e127062eb84a4931b1de41d087b892e7273c36389c6918700fc02086c90c2522ee36b870490bf1b04c0547f584ee51e230fc03f0082217a29ec53d117600f402094d32aae1dac30f8a430f0a1fd44a188ef118626344e7826d24d22a4c36b86b3138218e431d8972938300ec01f870505c20ac24c6c943248a14f49218a0b273e18e492648c38c3e22ec020853d007a555c52187850fea250c47788fb0ed600fc53d8a092cd6184c32b86d70c721a4c34d86b115161c1451088b88feb14f445d91d30fc62a2c36b92751525187e4e0853d0c3e1dac46186b5008214f401e95570c3e2634921878f073260743fa87d50ec6287e4fc85ad13ed270630f853d008200f4aab92430d72263494487f5878e42d43fa920b137d263645d8935125a23bc85291d3131a287c36b9779138209b48ec4a1f8a7a49d4b9e89ca931b22ec4e48a3924d25de4542461f8a7a010401e9557117600ec50f861f23a628e49579779144a5c84542461f808214f401e9557143e1af43b59243117600fc4a1893f11f623bc40190c113ea28043c286dd131a27ecb3592490c2618e450286930d36187c3828a218432475a4c6c6bd0a7a490c3b092891ee6263250fc6bd0a7a490c45d92752c5a50d431c8a1f128624fc40190c1140a27ec36b87612d364a2250fca1f319e2814bbc89f4943f29d4bbc8a34943b08649434a09808229ec9248a92918714f401f80411186492430986cb1395280e02383e69187230c4e3498da1821f541e889ee931300f4020851d0b1214ea29ec53d007a00ec01f804100f201ec4c690c3131229da4c6c53d131a26ea4f9d0a522e926ee01e803b0062007401f804100f201ec8618537094a49dc3b784df0bae13cc33d8a75089e3ba4c22909f1f2a422c848815301ca1944ad3498d8a7a00f401d803f008201e403d85f9131314dc25292770bae19ec8ef909e9307473c191919f045e1e64437497b889a19da4a2c92d214a5df229ed4d3007e430c29e86391042251453d863d12e750d454549458a7a208431c803f2186251452e864712e629924a2c53d104218e42d6894512e71b0c9274945807e430c4a2496d904200fc861803b00825c842d68944929b1904538494594a2191c5234821a9a6253229ec8bb29a62514934894d00760104b9094d3007e430c4b6882112e628844e286e30a7a1de44fc897587ae582a4b9c03f2186534c01d80412e4225b43ad877d007a25cc3d085790a6d25ce01d80412e42247485285ad311a287a4b6c77d007a01045348a7b139e28ac3ae988d1286250492288e7273e1e8492b8a0b0af2290c3bc9240928b534c4a2894d91262a842d68a54928b00fc03c807b218619ec81c803d1f2e534c45d877d128a2a4c53a86b9124e25345024945807e40e401e8f9700763baca6990c3117601044a28a7b0a6e15e49ef494591761b5c3be86b5124e25144a6c7791295251645d960b078e0a2c3fa89bc924f1d6c19d833930a522ee01e803f00f201ec45d8945154a253454d895d218629fc33d875d12da534c55389730ef228347cb903906760ce4493928892e72a6c552803f218601e403d867b12ba00f401d8041129614dc25285d7213d252e03b803d008201ec4a5496d91762514552877f286a2a3a4aec07700ea00fc020807900f618e4323966b1501253645d894d0ee2253e553927714d629624a6c9450a7b01dc01e804100f614dc29e92772955252e29b94ab0a79252601f80410eea1afc30949459176296493c94d314d62a9a42ac855095523f62f4922491f315f43c087a4918749a453a48bb90ce439a456c1c31f5122063aa853c90cf00f402088638e721d1c29e48619f923c347d3485f8ed24cea158c6d105612156245851090a73aac7ae81911ea5210614589bc9053284c3638a1890431ae435e89c6903f16643b587b6902f01648d7480f8bd2237c43392928ff300fc02086c92e36183c3b486788feb0bccb6f476f807a01042c485368d8f1dbc36347bd86360e34c2f47b187f20c441e693228ca71de418d9732860703d4a0642ef80660114a94421f84960dca100c5290a621d5a0f6cb1302bf16b458840cd86723e0a021cb1100862c4c3b885ad1639010e02187751629010e39c8043163e439c5709291161a2abc3b58b11019a204458c40cd963617e437386fd0c8e4c9c2dd8b0f0f0223f405dd145162d010e021876b1635010e3bc8af70eb21dd43b88b15163a010c58c805d8c8e1b5c35c877d00ba46c2021c0bb161e1dd458a8771163a1ae43bc8af70eb22abc0218b0d0dc6057c95740438dda13f4b4f8ac922b6010a05dc0bb0eea2c543b88b1d0d721df43bc8af70eb2033458686e32e9e057e4a1960b248a0f1c1eb8ac90a0e41b2066c73d0e7616e4376963881771dc458e8775162a1e743bc8af70eb21ce458c86d70c8e02ec586936d0b722c5c33891a52dca541494494af066e3e4a05dc6470dae1ae43be974f00bb) (ReplayFast.packedGroup 6 0x5a2419a83371ed91c263be80311296285450283e90796261a066c06b0d8e1df43de894b00ee1c241f780cd105227ec1f483cb12f1033603c803100f601ac363879d0cf61df44a586e5007a1d74359864729421c14a6883f7121a27bc45280cd0bfd1c26018894b00ee14f403a8079061a1c244b99849137d1c2603c803100f601ac363879d0cf6252c03b8709105227ec1fb97648e1300fc32394a1203e0fdc0fe89ee80d71ef403b8a0b0fca01ac018853d00ea00fc03c8709061a4082384c077101e2a843f280311526252c372803b007e0104461896906de29ec4a186cb11de183c31c870909be537c50c84a712da5b82407c06b007a00fc40788771edd203e4a58075006214f403c880f061a230c03b8a9329be28644a4c92912372fdc4a3982a918701dc4ad4877866e09fe1cc827e901f1f94035803f20411f9603b80311526252c01e804105c20b944e796df078e0f8448d406b80ee00c4549894b007a010403582e112911dde0cb8fd880d701dc03580771296203c4e7877704ca25423bbc07700622a4c3bb880f139e187c53d86b3007a010443b87e5121222ec2fd8f8b06760ce483983ff20c91f964a586e500ee0e64a6f8a1907ee1f9419a827e90ef01dc0188a930eee203c4e7861f14f61acc4a586e5007a00fc0208f772dbe615419d83e10e0a286448483f70fc9203e3bb807703fa230c53d477780ee00c4549894b0dca00f401f804115421df43bb8f7710ee203c4e787bd14161d7c19c81fd29a229ec31c966a901f01dc4078aa08eef01dc0188a93129614f403a8079061a1ddc4b48a7a8eef01d4018853d00f20c343be80771526252c01f80410d961ddc309860f14161d6431c94df14320fdc1f483352d1125a603b94a112b70fdc4a8d4df1431252617289cf2dbe0fac1e383e11416246e50c896d07d22a843c29557148521de03b803115261adc4e7880fadbe19f44b68a1885131de486a406b8f7a282a018c07700d600c43de8a0b051200c403b8993007a00ec01f8f6f03623b3a144c1fd101d00c6018806b129601dc01d93870ca60a241428edd07c6246c0fe88771051246e4a5803b13de21de1fb8ede851301ac0188653270e252c12f803b007e3b3c814828907c621a44f783f7206121a601f902907c61b1c4a586e5123225e44b4886907ee0c443f283e90ece1dec43b491987c600ec01f8ecf007a3dbc00c8017032e062c7e84869929625a4bb5898a8ca700ec01f828684ff00f401f902506763df2018c031078e496c01883c700ee09fc3298a0a84ff01dc018806b065a6262018c07704fe00c4407c94914f50fa61889402806301dc13f87bd141625444a5806b04be00f401d8031007e07f49498869114a42cc9cf846707d240847b78ecf07fe100c812903131363fdc0aa824707f65f5a1f4c03f205109fe92d894b0dca01ac12f87bd0d8e01dc1f1827f13f620a41fb94c30622223ca01913f0efa1e0c1618a77143a29c213fc53d0036005c03582810f8a252c372825f0f7a1b041f1827f0f960fa44b089ef229627da1f4c6bb007600fc02081fd101e408470a848307d2129a035c07700d6496c01d803f1236273a035c07712b6273c362891900d62a8248cc077007600fc4b68919143125b63be83c7129601dca01831107d6282a4adc3ef270e1b041e3894b0dca26f41f189bf07ee099418889292806223c3be8783227e273493989c8929714f403b94d313d122261f796de819b0cd406648718ece4e9a433c03f008259aa410c3cd0c9119f601d803f04e20f849d4464987ee26021f3c3e1055901de03a807b0cfa1bf443880410076129428884af007e430c01e85370af201dc03c83e70ed6169433d85410c92427c84690fd2b02424a324c03f218621c433e807700ea01e403d882112da4f7c8ff43e7808200ec25284df10e219f435a803d1296555c32497d90c720f9a324c67d12124294bbc8a310b5a28b21f3c041007a21c44a5955700ea19f437e853d00f200ec03d84a50a22122c25586d1061a1a4c01f90c310ce01dc00c895b1112192431d864b131218bc87e84c11d9a40747b58f150362039c02283e7028e3eb24adc67d0dfa01d4444863b0bf6262431790fd12b5262653085ad1499256e020908a911329742d68a4690e319f437e803d007600c400e803f008201e403d8871131214dc93c90c3094a19ec26f84f30bae6114227909f206e3ba47ca908b02a6424412080e52b4d21c63b587790eb219f401e803b007e010429b876f0af221c4c3883c71112281cbc190c127522732444c76b27be26ea438c67d125a4294bbe867d0dae45d451f467d92b61ef4444867d24ee270a33ec67d24ee21c41fb89d5142121c629e887093ab00ec01f89188cfb275433e86b9145600ec29e803f129227743f4893f2176288c48c8a1293ab275493b8a1e93ab00ec01f876313aa289449f88030faa0f1cb7093d693ab00ec0209721007a1df43c2878313aa555c00e807b089e28e4374970491131ef44ad8a05139600fc8618a750d7217a444449c584e2336a4e1c9c30b5a27124c0c2651a51256e3de898090e321c44ad493b87a224ea4ead277104126064f98a210a7a27544f1898116de24b43be90a5273626ba4eaca2f24ee430449690a500760104b908821311a0f5c35e853d2eae2752517c6bd0a7a01dc03a807900f6)))) (q (q (ReplayFast.packedGroup 6 0x16b452989d714921f7c52b495993d629f454b8aa30fbf0fec8f0401f9186122c026805312b612a4036801f0ee225643ef495d8a3a163406a491994da246452d495b8d261a6426b495987de43ba4a8c7390e7e15ca4a7c053009e16343c68572929b056c0ac87a4929707040df8efe929326ac2d689b4924f173c80749198b5e2672461c06f00da079c2e388c300a60134c4789a69187013402788b59e8a48247e148a184c20f44c3787d485530a5c154888989a2132c357435f8ef20d7a441c1632ac65082433d1ed09a258d23dec31b0f79198633091408ff34a7406b80d30a220284377963c8fcb005c65247bd8f364c223b7d1a10b491d9e0db813a8e6f037c63646cf9db63bac3cf8ee6887f209445080c9001e10fa213c41508b6109a1a2c2530eae0d14a1186070cf656943748d0c8d8f00cc06e88008d83127429b4653aeba171230fc51d0f1a491a307c7cf063a52fa2dac43d27ed14f6040807f0cf10f9e30e88b5096904be1b9938506ed03563b58538819f039409740c38f0215f4a7840a98f1a1dacc49407b8d6e097c172828c80f33e140d18edc80ef09e406780a880eb04641be40418dde00fe13b82d6807b1b3c15682b303e2084a01dc017020643848f887b88063005c0278d72803b197c38b401b8072118c98640178f7a005a00cc5bd089d005e01887e529a614f401e803f0032451403b801b0076005c4f489df0d6a00744f3877f1f2e249c81c401b807e0104308967d0c1d005e03b801b00f214f40189145046201d400b407780624514363801b008201e403d86750cf2187c3b74075a1120b04822403b8062451400c86c70ca60074543863b14ed007600e8030802f005c03a853d07ce0354799801b00f214f401891450462005c03a83e701aa1f9401e803f1e363c5c77982bb06760ce47908f2b07fe3c9a00cc6c700321fe453a8031228a01dc5b7801d80760104be5886880331b1ca698a930ff229d42f4801b002e00641f3801d144e14f44f1803100f201ec36085cd228a114433a8a850ece2dbc061987d1479030e3bf87e50ec61f0c00b80750a7a0f9c06a803d007600fc879843d11f63b847c68f3920660ccc06180bf0e6e14542da47678d8e00c41f386c1228a2a1403c87f900f619d400e84510036005c00c8a270a7a278c03a80d50ece28f44d7843d018a3ce2360c6c707ce01d403d86c08ff31b1c018807900f645143fc476f8f126054b84461f807e010403c807b0c3e1b2c33c860e80630f9c363807500f600c4360c51100760104252467d8d5a129a018c0310d8e2a6c3f2867d1266239ca698031154e1d8c018803d008249e43b78537154a29142bc895d0f021e8233ec0310d8e2a6ca698aa70fca1d8cade899887cf00c429e884113da0f9c50d826529a62a9c3f283cd06221b1c54d86b513321b04a4d43e780621b1c4208a9b0fca0f9c433867d13a1219ea698031154e1ad429e89ed0db64304b3d893514fe23bc382863910cd0f9e018853d13da0b8417289d1007600fc1f348778d6a59da438c6f710d31e243f74841a96a20a62de85bf2eb9203e3c492908fcb1f944078031141a531c4d180170a7a01d406889f90d8e28144e9807b0a22584c4f847e5901e00c450698b10fc9203e018879514191f964fa853d13a600c45068075002e007403d929101aa27c48a2844f13464aac50047678f1262c2384c79524951b1ea6980311022253a360c92d21ba0ed40bc8a588517413476c828b2041194e03b894c84ff0c8c1be40cd8ef2531203bc6470c7a2a12035c6c10e3900c603580cd10e201dc3de8a0707de1b3c66d8271142e00c41e5898a8063252c03580cd10e201dc1f786cf19b609c450b83f70d8e29dc0188b6f0d661a8c12e96df05c21ef450386e507d224a43bd8783111e4d7454340cd80ee1ef4035803112961c243f280cd1396273413f865307c626fc1fb89488ca71d9c3ed427f8ca601dc06689cd129600c43de87090fca0cd413f4653819a00f401d803f1ede3b3c3299029035e2562329c06b019a24644ac40cd929600c43de87090fca01ac066825f0d7607f432988688fcb281417289bc8e1300c43de80750a7a01e4186803d00761c247bb8ed903622582384c075006214f403c830d00ee00f401f8709139a40847bb833907324122384c94b006201ac3de80cd00ea14f403c830d007e41ba066c0750a7a01e418686c7007a00ec01f8a75138e27ec17290211eee3b644078339209a4124200897903463fea03bc06b019a0f8c03b86cf138901de03b806b019a0f8c03c803100f61b1c3ce867b0efa1ef44a586e50a7a01d401f830d0e121f944e389fb1052406c1ea897890530334035894b0dca1ef43be8079006201ec363879d0cf60f8c03b80750a7a0c3438487e513f6271c826880f807a00ec145833b1d511f9601d803f0eba1acc323901f29a23b5c825833510811c26018806b07c61ef4384407780d603341f180310f7a0b8444480770e1328144e5806b0d8e00c453a81fd007a00ec01f898707aa3d9c0d88eca80ef01ac1708889019a0f8c03c803100f61b1c3ce867b0f7a252c03b82e512e626f438483fb133d1c26323875d0efa00fc020968b11060cd481740cd80f200c403d806b0d8e1e7433d877d0f7a252c03b803d007e1c2406682e105ca22244b989bf137a1d7432383f707d2) (q (ReplayFast.packedGroup 6 0xf4413086bd30ea0eba69ac17b11ae43749a490a69a671904a754d2f943a45aa694c5e30bbe34760b681010fc9345e1368d0d8be21b2c357493b84c224ea683c6bd30fd341628e858b0a7533ce08993c899df053c08483370255339623180e909d222fc45e889b242e56da66dc299198307c41074cb78e821d5429a4cb58d3e1aa426b4cb180460342052c09f014a0b6a652c0f32aba133cb5a40cb81965a4a64fc15b243929c60f782cf00a2182488d8a1d2f490b7ea41852480eb473c19182770f2a1be41ba837d05ae0b7c03a816301ea29c496348ad837222b2647c0832f11320e89f93b0941b28345664c7ba68642f46744c779eaa3f240d18eb898e705e45d44badadce2eb2636c19703223d7a633c4690b0d317607a808890e3171443885c2974b317455b97931749317662e8b1302ee323a62ec17502f62d0a613c59f0f56051a60fc6930c6d306e60d8eaf03363aea60dc19f03623d5a60cc0f301ea103a608c48b0de6135a5fec04f00a20dca5d3c051049e022210ac1f304292d5e07a840c89ff13fc27c80889653516484b4b278102021c18641898f1a0622575cb7d17fa05dc5644ad39fb23fbc3808ff4954f30ac1fd8b90954b141c2f34aa387960fa2550d02720ba0ce47bf466d95a6534c3364a9fa872446c5444a3387f2222a390d43922361db218fc31f042119b660885b1183116860f281e3146619b42d085dd0e4128ce0f281e3146619b428691d49537446c1af4a9784ca0fdc1d94a938eae14d4547c42300012a2ea6588dc95130c6c1c9835e950f18ec9cf45438f02456447389390c3a150c3d04a858eba229447385ff0f4607dc1bf835a91bf1b6c46f49838dea09dc11791cf13065adc04f82de9507095412d835e8667256c38e433186620ccc7c04a818c72086445c4a7faf8214e253ec79b0f32472a53dc0f32ab129de2e8815b2bb129d607495d692b30f344ac4a718ee6051a537d4572ba529b608681c3030127be2f887690ead01961ef89ee801b0c6c1ad400b846e513441180c7001600340324a6b8aae5a4a09fc1bf027d29a6204825106b5299e3c586570ed21ee24dbc5530b81198e3c58663136d29960ae956e802f147400b4a6184925be2527ca210e39005e9d19193049e08b422687990de65bf4527856d2f5a05140b28491002e137252ec2e52d91296e09a8029041d108650d842094b353ec51890be90f71d8c43d4a57840a246429a4a558ed61664525c7890f7528ae879917b255d0e8e1d283a31456290c2f349ff8f6a10424bfc59926ed21ee01b8035079a5dc23b2c97f151245cc4bf8a8913fe25fc544887b0eca4af4537487b878e25fc5448037006a21ec1a0831107c62c5a43dc87b248a292c537897f257a2a22525c97f1512292c35994cf1505292e01b80390eca180a4ffc3ed13fd25fe52585b112fd294e0e2814f13ea55548804017802e47ca336c0170cd9294600b90ce949f005c9954a4d802e5732390c0170e41292600b97bc948f005c8c64a45802e5b0a192c0170649290e00b90e88a1f005c2874a3f802e481251ec0172c8128e600b91f0946b005c8704a33802e4622518c017266528be00b93e4945b005c95042fb802e0bea515c01725e1289e00b9138860b005c1824a25802e48e2489c0171225288e00b91e29443005c8f74a1f802e455a248c0170921287600b91829437005c8cd4a19802e45e250bc0172209285600b90fa805f005c0174089802e0222509c01721c528463e78186941b2b2c56a8acf13a22aa2505cedd050a40a2503c7cd2e6928168aa917b3001280637c86f1046127ee9c6987293f3005c23e917093ef4a140e481c11f5527d60a7813893e705442a284b310e913aec8780cb8a3a51ea058c08d01ba206441188bf0162032c17284ea93e31aecbc74979822625e2450c6bd11411dbe0b7876e93df0c7495149ed8f86453a4f5c785273927a61fa926083970fd40e549e78eba53524f1c7c72e01269e37689a693bf1f3c99c49dd87fe309a4edc16103cd275e350986c93ab1d8cade472d8dca1cb24e9c2352829274636f98268013052c00440b388b602ca03bc49300ed0c0e16683028a3308d4afb44878a32121a4e7c7952c35148e2919786939b0374c0849cb8ef24d024e4c7792669271e3bc94dc86b71de41ad43618ef20d824a7c51d129d27163bc942293871de4a7749bf8ef24bea446c3f5111926f639492ec93771accb4d49af8d425e324d6c2f52f41269e245971493471b64bea499f8eba535a4cec75d295926663be968880070544001499388fe52224c5c47f2c9d262601c95a6930f09b46334981802e120412c9210824f0d54c0640098212049a002c009103202bc002800f003525e60b3910326b6060a4b9c7792ae525b614f965292d3405c84381c11e8925861ed83d71615256640190bb0622526c34283ae92931be49be4919802e10d4290919b230602dc25548c98a2a15349b988b71191230e1be8375023a5a6200fc04d00a6230c26a801f0b891f7e89182008dc316cc4c24691aefa1a44979401f9186014c026848b09ae1bcc4ad84a3084659848e28919003e26b453389db14c60fec3708943248a01bc036807100e614748d3894f23fe4bcc449401f9186014c026848b09ae1bccb3091c51232007c4a48a4f0f0614748d3894f00de01b4038807312b2) (ReplayFast.packedGroup 6 0x3afc2bc92c113cd3b86b4986fd228a3afc430914525823b5e5ec8ff5032a406275fc4810cf20954aff4e2b836638f40cd8fc690a73afcbae85bd0bb2175c7159407228a15e41d48e5b0a5a10d442988611a72279a75fc5992eb934e675f8d39032a3d62715d75d0bae16f42ec84a5263611e437e8599086a38acb24989d16c20eda76ac6d105361aba767c14b02aa3eca5c8cb9f16f60f445c84e9f9d3e416a766d8ff1d9714bc2524ec5b1ca634a6edcdfb032a376a760c28b15513afe0d38d399a723f32091c04d2902025c0914eb9832e066476e4e5bad9a396a75bd1451cdd3ad6b6693ae9d5f068c75e43b79dd63e5c80c83b71fe93aa60a681591f653a9e7e28fb11d4b1c047df4e9fa076185c8294bb78e024222363cbb70d8d3a5e08080f9288d352e19c8d4a801703840054e939f1e066c7f74e8787420d6a742c1c31fc13a0e79f8fef03863efa446c515111939fe71f819515a538867108d3b200139f67348fcd1f5607148044e7b8a62387a73cced91dd61c047724e6fa71a2862736c7452eb539a67348fe9037e3e8a734c1bb26293996039806f0b4939367268f769cc3132cc424e5d8ee21f5c34993ae9cb7218c3f749f793ee38fa727c5d9288539367cb87011f1d386e0dc8f3493ef2b4c4fb8e1b03761c048414e458ef20d3c3dc4e4184aa4c7a71fd0f91ff538161d48e049c7b069c0d681951ea538ee3238abe9c732adc55a85ad158138ce09a95a9004643bc1ae4e3193921ea270dce1b1fce06dc7dc4e2f8c762b52005c14f001519f616d80590cf938b68618e2d234d38860d68e208327061c0c94e2da9fe275a715d31b086a4c62714c6950d4a128a18fc31f223134f650e8d3d08410c7e18f83589c1f53fc98f837482471d4c3a881229b0b28f488c4d47808e3612500c1ef1401215642a84a490a7059470741938326214c6a38eb51ea1389604394529c4705644c44e218356065475b4e1f84020d243d44e1d84b231726f3caff16b20f345894b0796ea2c6c1e68b069b77379c0d08dba9c3706ec0df8fa09c33122cb464e17804a084a709cdd506e538466888d030b662d82152c295054a1aba1a5c16b22560d2c1004e0f8f9a051c3ca948293cf2aec55c8ab31562279c55f4e0d8d324d5a705c6932eb137067058dc1036606d47524e0b835a01e26e0cec103623d725b0c6fd16c136366c68dc096c354ac5b04e0788e6115214bc297267d3816a1684a49a47063c69147a982d64b823d3c6d109511c8e3d387230f51380618d835e9bff1acc3ae94a729e137ce3ba946e9be30aacafd4def8d325bea5becb7d079a2e0a210c421005d348e6c3912f28c1346635a85751bd5344668c8d231a2137ae3b198709bc705344c44db1890246e25efcdb117bd36160258d849bc3154c16e90fc9b8337047a4814f1eb527de4fb8fd7037e3e626d5c4810cf659240418daa9b6303ac6d84bdf9b6203bc0738ec4806f00d401b80331d4d215623e885497b32f7c5ec864117ad36ae23992a8934b174c90944e789ce138c4d291be90c321846d54bdf8c8e2f7a440c7411101376634d985694331e540974123824628626d2d4ff2a220d8a6d0c0ed08d6484a5e7c0471bb12ede0758da08d8f1b1c6d0499f91262edc3c08893133e2f3a6c6c1531b491b1e0778d8c815b01140468033101a1b1c40c82e5015917ee01b85fb08ce3d0a6efc339279d1b1e363921f2811376602580491f5d3756028824b011137466e88f7b04823d926e8c23f048e3db26e7cf231fb2070c7d84dc7a76a3f620decffb1e4606f47d849f7836e3ec2325c9f71e6a40240de8fba800b574c00288190c96226c2144dc581d203b47644d039a06224a6e1d0e70fe21fbc349886694df118c5374dc182aa054c0a58fa49b7f20c440d95d698bb013462e4d4580a20222430c8611a8a07040df8ef69b6f36dc84c8461211d36de235845d212536ce128825706b136c66d880e501da3b526d8cebf01d23fe26d7cdaf1b6203a40718e969b633b1406e8f0e9b5f039407680df1d3d36ae7e68f1303863eaa659cfa31f7e3c046598fbc931b1e3c4c64da99e7e06f47df4da582b205347a54da38ba6420a6d0d3ef1e163c7a681c6411a050e6e0a9839a9b3f12042d24d998ba641526cac6b50eb645ba6c9c6970d5212a26c8d2890ec24fca6c7c14f1e9d36360708f0e9b17014c23780889b13174c84c4d8782a6075a6c2c0451df904f6084813c9b073f140de8f469b033e5c6b88fc49aff17dc34a875326d60d7a6bec2bb057e3bb2529c10d14a535ee3ca831b06e935de2d685b3169d35d636198049ae706dc6374d718b4a15046b7c9231adb4f34a134d6b88e6156c0b285a49acf00e49864d658e9e1d0c1bb4d63906e31c2534c39d14d1358602380ef25a5357e3e685c49abb118c20a8a6e9ab312ccaf8947d0165355650880ca9aa740f411b90489a9f0cdc19d90229a9b51142134d4b829655b4638419390a606a40c94d498f2e15ca6a3c199033a3a92429d26510a535167cd8fc9037a3c12430c861038e06ec0e28ef890c321840dc81b71df5002e15e800a9a8706440c78eb0915b350c45681b71dfd350e7e588ad1e21350679184b320a5282e11f824320410a2e1458287850e282a3bbc7771db1237e13288de9a7f0e84c0e4d3d885600ba69dc1b51d9134e60cd8f629a6f))) (q (ReplayFast.packedGroup 6 0x2f7c6c492b31e5235546f04d89b1563554c4e4bdf8356155c2c78bdf25663ce25efc1ab0aae3ce42c681ab0aae2f7c37e8f5127464b045b0909e97bf06ac2ab89691f1506ae0d595eb01e62f7c200858f0b1616346c48e831e523d1ec2c91029d0716342c5858f035610045ef95eb01e636245088f391d4e15042aa8e7b1d8e39326c4cde11d963a0a5efc1ab0b1e4aca50bcebd1d66071476f41ab942e3ce450b8e7917be154c2aa8e3f035600cc6db8ea7029a36045088e7b1c9a51a4a13882d109607842e99099048a36626c0ce3f1d4e05346db89f71b123d1a6b8cf951ae23f0a50bc58f0b1616347cc8f5f030e0eec1ef840f220662749608d8112d203dc97c8a172d793d7e7cc94d30b1a3e9c297858d25823d7c73d87971f5b384484f4fa78b1e162c69c8e4f258236027ccc58d0dfa15547d28f99142239ecc4e858f0b164b043258d809f4b13147a84f99a9a615542c68f991f3714bc7af8e7a9f33154c96083b71c224e8cb8e85c6983f1b24b6c47d78f964af43b887d72906540c60f86709be74b346f94f5d82324f227a3ce7f1f322ada741cf5d1e8e3a0a763d4271c7720ac09ec837027937ce9d08f9b0ce121566f98ba72325137624587730a5e1bf42bc88552f963d7c3648e7b0aaa15647278ec709b9360655c8e3b1b013e8633893a1287e3e6e12791929f3327dc7cbc5571e713e4e19283769f1b14bc70f87971be53e2e55a8ab70b5a534c56048c38eaa230a799c7411e653e0e3e3938a9b231ae46c8413f829a04fa52ec6b714b93e060b098f68ecf05343b3421f872a087a7bfc7872d493dee0a594769dc3047c770413d829604f27b7c1671ca13dae37697f494030924500403b88fa00ea7b3c26d2ea53d3e3ae93f493871dfc4e143e78dbe0f9a00dc0e900351ec63b187b080bb1d7c02e41ff847e07fa522c7971489397e72f81bb1bad0ec61fc83b0976f2edc8414f3f9e9e061a48dd59d1e7d0ec648d83b09ec34034ac0900a93cf39346b8855713ce3ec26c4c5d31b32362484780eb048a3d822bbc69f0c5d130604b8497289e131c2608f430aed3d96298852f1df5279e7268f391ae2155c4f34f61809646fa7afc6970d5212aa7aece4d1e8e35c47df4f5b85b618bc0974f53820214426a5cf8f206a419c6a58fbe9e933e547a4906a9ea303dcc5a4f4f8f9e4dc26f7c6d11bde12aa536c09514d93b4615e8ed09e971dac3dc48598ba621627a4c339206d3d1e7268ad31cf23b3c6dfd41b01d236fa7a1c7450e863cfe76a90ee9e7b122cb034f39a12e510482c4f37a24649345d393fc9e671d3c3a98e1e9e573e240cd8fe89e5339340d88e789e4f3e540d88ee89e431dd4a474633a64218cc88d94b89d8f3b1c5618abf27be2ae278fd1691dfb45b445d4ec79bea3b1c77e94809e376224a994f198d261a6c16b4f1782a604a2763cec7032a06ac75d4ec79f96067c7634f0f81da037c79e4e3d9c7a06840d68fca9c7b3ffc0ca8fde9c573c3c7158e3d03423d42787ce2b1c7a3d72786cf0b1f96066c7b04f0b832a069c7ab4df5aa2637d277ecdf7032a375a77dce291c3e1a5c35484a29df3436499783c49b9306b40ca8dc89def094418f4eebaca63702766ca3122ed3afe24996089d5f52643834ea5a2460dda717ce2f0cd90c7e18f82169cdb00940fa90f08783436499783c09c9f393c80b4e5b81ee4be2727cff3036e3f0a712c113031537ce24096af0ce1378673c819f15a50de63a083789ba3374477d8f629ba3069c77c4613840a184a6e2cc9d079631aa6d5c0e301de3c8a6c1ce4d03362b4a00cc019286d350e07380e920a901e603c9000979f3c2c71f49c1a4e2350c7578f58915b054c0a68f4e90a722b47f9401990a6006408993c900323bdc29789c11d99267e23e84a4869b27240c341a3b0ca400200cc7cd03460064a0385bd1cda520200cc6fd10a63bdc1a681a307523afc3c8801927911b1e66086ae803312043e6802b28561dd46d5801913490d361a6899f0bae17642e6885303460264acd94f90d8e38fc72681bd2a9e3a9a4f3cea51f89267e1a691450bb2173442981a31dee566c4cf864b17b23d1c80c8fc51f2e037caa7499f9be60a9c14f840c869b068c42986fd07524d441a6847d289e1bdc3d3d6bf0da2442c0c3434d9dee4b04429959b0af2451472d842308f2393c3258bd9133e362480c41a39dee1bf44f3885303460d342de8d82869b214c0d196631dee1294960954b2e3a11e4727959b1c4a4d442d294d30f4e05240b8967f278e37441088107179e00dc6db989d1c22426480c8dc5069937469c6823083473bdc37e81a313cf451475f41a3834616f442991812b823bdc77e959b25825c742bc864b313a279a0d1cef70dfa068c8a2945483473bdc42993510b8646046e8847d25821bf46f0931929a63bf4acd864b1c722f64775901903463e5a6e8c6f709ae4514c0c49a5890259221a6c9a51ba204a42e9834c9e1739e40d18e4c9dfb17643b74da99f6206fc8274d83a71a4b8a0dece3f1b0606f43808da89df706b47c24ef98366400270bc6cb1c2d3bb6776840a9def494c42987b51ded3a6e07480ef01c63a6a77bd59b1de74514c308e6e86530ca40174eedb01e103a770c0990772060a6d4cda92021214ebae88530bae17642de85991dc2501c7654ee1a28a5a4c4308ee10dfa) (q (ReplayFast.packedGroup 6 0x1b2c3094203871a080c0064f63a1fe102a7b0cb592c3e2b427afc49b302d3d461a0887d90fa1f527a3caff07ae2b4279fcc1716b20f546354f1d8f1e583a787cf1d1e1e0f5c9184f1d98d6314c1e88bf29e1f305c1e48c9c900f1d8c18888069def0a7c77b4f0b81fa4cbca1844f189e235c2781d417217d062e08980992d7e062c50f938e89e33c0c59485c1081a13dc278978b08153c0e6b885c1165214dc21784f71be6102a780d65308193bbe3a385349dc30fdc9074ed7963a2c241e48ada9da32c645b883d115ad3b2627b84f1142534ee0d68d3a9d531ce4b0c4e9daf7230041ea8c549d331ad435b8ada9d2b2de44b08adc99170f2c6454c5b995e316c1e98c849d074d4c5828b71079a2c6273fc0812ffd39be60083d718a938463c7812e8a5b08bc1b941ab8a5a06aa049ce110b9e174480140918126024447f4e5f8ef2509271cc3fb216a0eaa6b1cd63109138d6aa38e1f87f20fec5704e1da6c61d248654e13995e2c2a2acc6bd0ab1384684085d3200937de38a84109be70e5c1ca808897e30f6c5f84ddf87a20f5c57b4daf9b5e2eac1fd8c349b5f0fe4c274d8d8efa431c3d14c2f8eba1e8a579caf3185e30d26c0c6d72ef616aa6bec6b9251935e685d88031a6d14162858505011109be137802e9653625480a85cf2021249e59489272025236624288d92f5135c680b85d1213533b667685b116b535a655c8abf0c7a2aea6a5cf8720c20ce48164d479e2207247d44d038d321a8438e49a58dda13d44d289d8997f4454b0a8f0c953b02dc69e48ada28a39bc54e83728a5b22b41fc852c857b0af465f82bb057e3a6265fced11d390af665f8197057a0aec15f8f02857b3c1415e8fd2997f35f47b882bd1ddd32e636496a2996b30ccc184ca987f2530c85e93bc8ff303dc3fc46eb8dd65a72625c6bd04c2201a619c48108fa1c7a4cfc479133d2f961128372934b58dc26b42ff97ee589a17cc2f905fe0222456cba907ee2e323ebc7c50f064bf48e946358d865cba2acc6b90cd914b61fd8c32835732a45f283f5189504fe0d5813f0be217cc37e83ff18465dcc6b48e10827f534c09f44dda52e55f21dbd5fd28222732168c2d123d904fe0d5813f0b1a163c2c5840307fe14b40268c191c3a0c1417d93a3258254cc97c83b7197213721dbc3b71a062f645b081cf24e114b609f848b0356147420186350ab2155c2aa85530c9632d426b8f8b1cf614b469c4559827e18d424581ab0806135426c89690ab21a7ca238f8b1cf6603c69c413f8b1606ac09f804d23da163c17d47679e1649c22a7c1bb210d139e84b85d3202d04fe0d5840307fe18d437e813f0a9e155c2aa8553197e1f3487387ef0a5a511c07d82a3061a094473d85411a72139a296d80f1e7e14b425644e790c21bf46a38d8d0ece03ec186823304b226946a58db701da22b427388508ecf36bc3eb8766997f171c09f48ada626138c27288ad2ec504fe0d5840307fe18d465f85410c96405c84b90871f863c3c754813f106e21242e981de997f06ac2ad84030c6a25a4c478cbf156118d62c781ab08fa18d41ff81031c2518d6a6981ab02ca013c4fc855d0ab618d451a85570aa232e42c68f211f5935563a08374997315742988e1f0b1a4b046aa4cb3a1920aec15f8f1c98233e2476f81971fd11dde3bb8f7697bf2f7c60881c5038e3c02608cf0903923e8a5efcf351f76070c7f44b25889a3042456c8ad243e20dc659813b124604347ac49f7882a116c22147d783ae21244258837242e27dcafe87d71e0127de75889231d65279e24592968ecf3d8c7648fcd0ece3eaa4d2cf631ffa3eac6ef8ff692a7065c569485bafce2f9a42ac923087e20f23ebc849109620dc90b95ab02751d9e49192032bad0ad6086876683a3397c6fb41ab83560004211858d03a20ad41ae47a78002108ca27835c83a300042f885f30dfa38d46fd9773048a018c1a98bd903a23a3c4c485531ce906f677281b11f1d06ae37e858d035606f4c8589530dfa06ac2c681bd269e4e8428e8f20837b06ac37e89a50b1a06ac3d388550b1e14740de86fd10b615746b587d71be6254ca038d39311e2c9465c8b2e90b716340d587a710aa163c24086fd10b6254e298852f1df61d0c3cb8f8d0d9219c242dce4f1a7235c242ac1bd035612042c686fd01fa1274a27849f1f4212042c7877510a91e9e37e81ab090206f43d385550b1a254a3d3c5570a8203f4a27849f1f4a12bc24584c30f4e246c6ee8dfd1b724fec6bc41bd83561bf40de84a50a5e1474790885b081d269628e89a5081e1e5ca1e49a59e7e103c3ba885a92a73d942a9854f0dfa3c846f989a50b8d06f60d5858d0dfa3e8428e81bd1e42032ca82852f0d2e0d54a2d41bd8dfa16340d581bd0b1e14747d092bd1e423d1cc558e4f1c71130655b85ad156906f637e858d03563e842a785551f363c820d5c1ab056a16340de81ab1f2e35ac2ab858b0dfa1504a69849d289e12bc9d192c11ec23d745ef8e912902384495341bd837a3ce40de81ab0a3a162c2c686fd01fa513c26093a32582254cb5f8ee1271e061a4a9c8531dae3e2a0dec1ab0b1e162c2c685550aa63a0c71f89531dc22844a408201037a39340d389e692a739fc4fb89531b013a0e37e80fd289e127ca69848b2746130c960891b1aab384474a4bdf97b2427a0d5c1ab0b1e) (ReplayFast.packedGroup 6 0x171c2e280f1269e3dbc07c978513b63d94aea932f13b2122c012820f205a1f2c36691091a0a1abc37d812ea05b0fcc80d4f6581e203e40f3806f13b65e142e285c7016e148c7be4f43830e406a078c0f12059132e0c38d3881e3061c69c840d07de17142e395050a3a103c9748023207203c4ac384c5099e132c7a18f650ae540e60c3903790c2187a70bd25f055a19a40688e170145085e6609165042d3c2e7858a18a06b051c014811b29b53c2e0418ea49a9311346a44def89863c2a5e0c2131bdd187e5e081898b5e16cc5e54031831202a430f8475006140ce3be94c90f4940468089094a05f533c1f9502d881a409ea6983f2a04b10044e04ecfa03e3ff25f8c24517e100f6872803c9b1f3b3c6c74f93847e091c81c4f7d8f363e4a76dcf7d03623b6a811d807203b407480fc1b503663ac280dd01b034206cc7ac427184e24cba80ecedd03623e1280dcfe103363e1280cc6e92c8a5b34aed871e9a0b5dcca9e862a8adb147423884770ada1ce46825015886a1dd429d50138a2204d2808c7012139305660a82e5187d069e7bb81a71ff5403e37282c49ef332cc827903b05823c8a7b4c67d1ff9358634d926283eb07d4b8b45fb8c526342120c2410bf5353e2aa87a88887105422d957f0885343e2b89346944754140c444a9a8ce12a451183c498c31e7cae5412f8f3604ba022c04518c1322e3e7972498c30afc96f4c4f989e322c6304a2f8ade014c5174cb9894a5b3478d96d08ae31ce439f8570980b03bc8024bf188d63582312c6250a79278e68786290a7919f64f18c0517e112b6256867c842b353c7b483351ef107ce10a81f3197139b60f78e6ca0170954107500588d2016a801d49303b931866278c609ffb3ff47f04fff82ce4b82363d49104aa1b243634ffd9d723e12148c1fd0d760a427fcc5af19793fde3cc86392c093f261fb82ff2fc53dd627184b69c33381c7e44bf187a62fc262cd047203a0ce47ba4c2ba58253cc9664c29886a430c1538e1895e72bcc1ec83d31855278e60289e318b130161ea83cb07b230125fdd04320d63d140058fc292c330a44b083d917f53f9e3b4866b25fd360628a8d80883f107c22b4fd7a8920dda7e9c0251f49114e016845299a716c46694fc9a3ca115a7e3c6bd23cd187621e861c9f8b1e648e44fbf8a0e1b0c2544fbd8dde5fe252bc76b0b32430c21a8a569e63108ca514c858ed63cc2614cc8507aa30a27c1d89d26ce62aa147c6b705ca097c1474dff8c8e37fa3ebc5eb0fad344676f81b11f112fe668896ce93c70f2c1e78bf893471d6c3d046ff843250e2321d6cb0b36288230ed15509c30b049b94455a1864c9410288fc88731df49e2426b811228843304269a21e115210ec5eb0f861ad43ad86410efe61c46ca8935126623ec47788e72dee187438196f50f4208dc21c84e50962057440588ff10ca0994134821c818f10f436f87870bd614542428f8711ba236c45b88fb118e12e425a89a321e615242a686ff09c2190cb3389e31f06208c13580c69f730b84b694d3f8f1e4ee43ef92d484571bd41158636992b1e2c69f49198b62325247ec6d112310cbe473875f0d66191c19788fc9f6f16c467d4c4f87b20f4c6274fb387a631427d7c77521a53eb61728d949f4b1b247d24a0194020d7a253c6d11be2129a7d5c6f32d8d3ea69608b50952f0fdc54b4fa78a3e4d127d2c4350eea5a8a7d0c0e3215a4fb27cdd6c106f93e66323939e9f2f07dcc3343e7887a0f9a7c7c1f7218527ae18889ea9f1b2504bbe4f8782f25b52549c74515253dc63cc8f63845e5d9a7b0c6411b293d362118d909e8f4c0c4a04ec38d3645da756c36905a938c63e78e3085eb1bbc17a969c9c7b5d1c63bd0bd1dc131b663b8c6d1d86063c7564a97a78a42f454b4df59c7a3c346fa8e7a9e7f3f840ca90009a7b34f43538d3d0ea60f12798ca1b29f53b4e3ad98a49cf31d243dc4421892210825dbcbb7209d254e72689531cf10af615e8ed29e27534c6854ecd97fa3e4a755c0dd27d5389611c8243207507c60f889c49bcf0c1cbc84d3d8ed63b34a7d4d0f88ea55dc5d34d0184a60dca5c8c03500663aaa549c73d0ea61d445494b4384a6083a288c08500fa1442547c6d126f62a3c25349fd968621140e28efe8cd3345c13689fc8ccf19a433380888a9f153c80b4b7d811e02547504b43838e211234cc6990d421c6a536c331172121167988fe503863eda3ddd31b222e55421bcc78f06f21eea23dc47b174d1ece0a881571e990aee15d823705d91eb63d681bb30f51eb67f281c11e0d1b2e3d987ad0ead13c67e68f13038e4022215ca6d108a564a1e4d087037e3f0a198cb7d07920f5c5d5418b85e245cc68790ab1a1e620468785c509e23404365818b1ec614dc8d18dc1084610d49738b59166a2d0c1d58aff16a21e1428a87630d720cc49cd8ab6866317a44a18941248a245c19886028317343ca4980990856044c881818b143a34f4017807d0836581a215c0991a1e524c27885c50a6e10ac01781190f9e520445a8ab717832f4c2d88bc097e73cfc5f98f469a1f610c2e284f11a1d371604c8e249a1f314c83d4ced9282239c4a192450c8e26fc3aa97c4993b191c4df4bf39e7e0f641ed8bf297ff3d8464e83db07a62ffa64ecc17079e3272629cde71b8a379c1e983d918a51b2e6768d0e8c27)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36763a2873d243135fe1a99843003d297e6e48dbd034237a2529d125001a0dcc3cc972a93bb061ca0b912887c70e34006435f9126297c31e8a6286a7007c1f185f70be617c434e835306be276c0b091a1269e4acc07c80ff07d62c941088a5286bf0f8c3a2801f13ba0d7a529c5f10be619c4000842307d6100c72a98b90cd90d7e1f185f10be60d7c3388353003e4d3c000842307d610046bf435f87c6007c1a9835f0e8a27761a7912486bf100c34e87530d2a10041af98f30e3113b634e869509da1c62039c07300e250021f6c3ed1bca053c6ce43ed829a05646d3435393ba007c1f683e30be217ccbb983530b662fe24eec3e313ba1a7434a8719081e13b6276871c87c7007c19683e31bde1a7c35487cd080610045088ddd1cce38dc7248a531b72276c6af85c701e604042b384d695270c6c8928a9306e537be1f1801f080237bc6fec79b1cbe15848924def87c617148a28401003e4d3c9c689cf0f2a30426bdca0b2add0a1676f9031050a413a6a9cff11f8242148348a5320ad1c46b3994452ce906467f4900903223b7a315c5690ac22722254c0810ced0f8e254806d07c61c44a9984a9003e18ac1f680cb206d1c4625498aa8e1b1c34388462bb13a18ac69c4a9b86362a6c6bd4a938f325be41af462b803e0e3477644a9b0b2007a1f1c3eb003d0eee50d853880db37740ca8dfc803f0eec00f87530d4e01b41f183c315265afc34e86952ca617cc2f8961500fe020433b871b0e7a1f6c2f885f31cae5dcc31583d917f10f8e00f83e307761a9c3a9806d078a54cc3a2869d0ea617cc2fb923f301e458453c43e387c201b200fc06d095242ac00f83e300d92f4e7128d5287ab0f545cf44f189e207040dd8f08803f007c25490ab00d9007e036801f09524eb25e8c7491e65007e03684a91d8601b43e783bb07c212a4a4085c71bde007c5e8848b078e128c5e98f6f23424d3c07c95df23463be25e9cd392a0a14bc5948bd297a31b0c376986913b112a603683bb0952537cb0b4a93a9be01b2254c3bb00da12a41f194df1e0112a625483bb1dda451404c8795271a0e5474e44a9952612a41dd806d29be594cb0a96bf081a0f1c75f8bd111253afe03e80811652169409f85b317c53a768888184952701b41dd80990f9e52048ce864a89530eec03694df1022594c4ec85c687770eec03690ab15260eec0368401269e468413d84a8861b03fc1864d3b9c160ab4706915f042512a68e7917717fa130c34d8a3f09512a4e1dd98aa94f33e6c1bb40a7814e06121ddc3bb00da1f3c53c9807075129e653c8a9297ab040487e495b87b20f6c5bd44c386e652a411843bb8776408c1dd84119a76625a1ddcbd500da0eec07995eb1f021004c0383b91fad0eee2088bd50802601c1dd895b09865124a2387ee898710044ad91a1300e130ca2487ee92b7468403683b91d390eee2088bd508024684c03806d07720eec3e78ebf1d8a171cc038fd7321e159c4ad96d89d8b3d4c2458f5f0a6d3afe8d08e9dab36510c2aa8376882301b41dd87cf2c7e10425ead89d02264f1c03683e32a0a192c30f4bd39126192c5e8cbd117a6627c5ea4e4b9312392a62dd0790b9e41da0c7d0091f12063c7f44a8f98b62a3c5794c1182c240d25e0c04b008e3e72592c71f28ba1c72575d3312a05130e2618f52954f00941074a8f87ee36bc1ec8aa6944f1c744e0c71f0dd219da4a9c82d19dd132e2ab812e80db061c03684cb080a0ffc710806d09960ffc20289c112a6061c7154953aa0a4ba4014811512a5270603680fb09960ffc2028187138243bc01192e91c5527062e285c700da132c1ff8405030e38aca8292e902d2147401083050f36162c22285728997132c036840313823d0a503c13f0031270603684cb134b03fcc8444cb881601b4265897b8546409a208c5c32c76171a078d7210916472c4d2406d830e03c40368411204a1044078901c92a70e54329879b13f60df2208c06d082210044e0441180da1044bc280f322e654140c38bdf0c3d104607881871c4101b6078806d140e289c4bd9027030e104408089531cfe43947b4495392a63a747fe4a2780da409c4bd8a0700da03c4208810100fa01fc52d90c329a639fc33e904d030e41f414590771fc21c04bd78aea92f701b48178a0708222044080871f1a0603cc03f80810b8e171447897df0d7e25ea503cec501e201b4a69818707e63da24e0c0f10995148e0428a5a80db01b407886d1140e148c08089c0940f01b429187cba69e1f2a4e0d6d9288e502c2e1452381e2148c0c389c0915b286c80a452380da03c4291807f00fa289c09a8f650052148408a85c3140e14cc3ba8bc08a4754140369909115901b603685c50b8e03c40c397750a4613dc4e080f3164a14f44a98c11256206aa291c5c72eea01b407881871382276caf581e700de061c60889c123424d3c2e3848b0b8a14742918d490cf240b454784c51d7e3df2547c95303563594547502d8df6130c4a981aa80db1714a828ec500da01f409a802b00463df27b2c6d109ee5b62762c0f13212132e0c398aa88a3443c22840f19d8a03c420084ca81e303c4265934f01f21f2e4ed8eb689971f2c2654ec588121034682c0f92f091f2ea8280f10f964ba48a28029022a4e34b60879506f925ae3c9896b140d1f2e7b7840e8d9b3b1430f40f1830e) (q (ReplayFast.packedGroup 6 0x5e40bd8aaa84df09cc137450b8ea23b5a24dc50b1cfd125624d84950d5d10fe07184b3087d16562c88595144132660c38ff30dc35b9c58f86e11931377eae090748a9f153c7f94ddbac2a3be26e2cdc51c9d37364e59162978b1f4433e875089232ebc5da90f3178911262488449005d29060728c9e85eb0bd4520929d23d517be2f787fa98e705dc6394dc9ae5a24226e2d2f911690f9e3c383e69b870c1c2034dbb81963c326dac0f7258d36b61ff83bc806302a4947825b006118ae0bb817917550006000862a9b4f00046fe470d80021c32078c00101e1085e000821695d700045754d9d80025c62363c0010d8d322e0008c8a9b2f000476a4d4f8002353a6c7c0011ffd32160008c848fbf00043ef4d89800238c2253c001094d34fe0008d3e8d97000436542a580020a92697c0011cbd344e0008e7a9237000448d4ce580025712662c0011b110d36000834c997300047304cad8002370a63dc0011be10a5e0008296869700041a547a980021ea263cc0011a5d0b7e00082de94e300045384c278002309a065c001019529660008a589107000444142a980020aa2433c00110cd1ef600087bc89d700042754889800222224efc00113bd308e000982098070004bd247f980021fe21a2c00106892ef60009420840300041004bad800256ea528c00114a12a36000919094e700048d44a638002590a52bc0012c692936000947e94830004b414a3b800258fa4e4c001139128e6000959c8977000425d4a37800255f2514c0012b51284e000942a93ff000498449fd8002540a4f9c0012189272e0009480931f00049e5498980024dea066c00101991eae00087aa930b0004883435780020d5a4bec00127a9028e00080a292cb0004895495b800244ca4a7c001223d1abe00086ae8eaf00043ab493b8d6a5f6246ac001310d234e1ce839f0a1d230e13292c2910f260c1d54807887a5e523ddc145145d1ee610c879b24951ed636b86dd1a3d1c5e34d86a30e2d1eb61e983db18050f564ad83d517051e9e1ef89ca8ea705dcb6e8c968ea3377c56483cd158d1d2e58783cd15f51d1665583cf184917de3bf85f68e7b2e8c1e9960a8e3b1be417980bd26f91c6608993c68dc305dc5d646a7800205a498886ca8d4b00043e789c925c11a5677e91d28c5b439c1d544dda3da000407a84dc8bef1b54bbf41f583ea08c22fac69b26d517ce3be98348be31df43c28bbc8adb15b43d68fcb038e3c422b6c7ad200d13b63798a60806300c4947445197fa3df21f6c4f319710f961e6880687531b4452b435f8dca3f22134d0a104d10d76b9187ba85e305cc4fe424d81723d920f9c74103e5080e23e856c83ab0dfc6c741418e8e230a05ac3eb040501ce9668e2c800b118c002407181c627ca031c6c9149901567758e2a80a71af449d402183623392008c3f918f500061788055000205bc1f292b28003008400084230be217cc2fb83e500c601c4028805300e600448a68df914c629cc6f68211274a1b84546401180c600842f885f3028200444be898f0c7a2612008c06300a20084039800108460f940a085f30be20d7c1ae824d009e004405a8053035a07541a98e4a8283018c0278011004201cc02980510002108c6da8e73029a0d74126898880c737ec00084231c520d7407e82f108fa0f9401086a50d2a17cc2fa8719075205acc7f862d011208cc35392a51aea114403185572a0a0e740a040638be61a5435285f50002108c010871907ca0d741d4862d05e238a423e816b01fa022411986a7254a35d4228846700c600e427683ed131236b4ad88dcc89db0084952806f09d91a9e35395128e33018c00084231c520d7407e82f108fa0f9401083a902d663fc04482330e323a2ca0f85571ce6378c6da471980c600042118e2905e2008435285f10d2a17cc2fa867118f235d4723845102b2262473a46a780420d4c46943e585e201542eb8e8e8283018c0008e711c46390a05ac02100e6014c02787450ea217c42f98a291cca221c5208a37147618f4745406f820611f451c403b962e2b541e88b6a804300ec906803b00de008405a83e508020e8446a8965026a050201dc055016a0bc40b787190d4e1d1439e803b08111c6605a805502021c6423e8a128e3302d40b6805502021f9494c46cd84862992353c0b50e7a1b340b7805508fa04043538f3707511b36c8080b48d4f100405ac399241a36742cf80b50e8a1cf41cc87b91b3a120461141419cae365c19d8e14816b344c05a89ff1b3902d66ce800108461d14352874b0d2a05041d4816b1c520d748ae80b505463914719469d8f0e33120a0cd9d00aa11f46d387450d3a1a5439e81410e321ee43d383a92b42008476441419b3a16343da83a90be617d4c0c81410d4e39d46fd80010072018cad381591c8d1a9e6e498c7047a380a1f2cda71b3a0f940b792b31b3a0f940b78da727121a7434a871d07ca36746d385f10be61cf49a78c7f24990f961f2841107ca0ea46dd862d129e0f946dd87530d9a1a9c4b68e868d4f0ea41f280551b7618b40388099247e03f434e86a721e24a54a9b8cac9b77234c6dd46cd9b3a0ea43a2874b2a4a1b346fa43e58002108c3528695095636741d48ddb26ce63841f28dc48d9b0ea402a8da70d2a602ca8285c3098a1b326f2c25506b53726c638e26984728846114da78b32) (ReplayFast.packedGroup 6 0x33ccb3f851f02a24f1c76c8f231b5601c48298061095e115c8a285ca80c3118c01c84e92d8a22fc45e82331136485c21497270bf207e41408211204100267fd86cb0cee175c004905720a2018430440098d963fec2b585cd0bae415c23281691e46037c00495671fb105a636585d720ae3fec2e68e372cc613147ec81691a623b642a08545267a414cb3484710dea13244c495328d97178c23685e48cef3fec24d8ffb0ad6415407685cd2acd076e1a6980680c316e42a085cd0bb63fec2b581db00c2034c7d8921b0935076e2ed8ffb0cee076c76c46778bb63fec2b5802f0b9a29020edc56b005e1734a0381da8c1317440048fd90aa2414c22f85451a61126e0048fd882d3056c01785d10ad603940ec884b02d241444168849106e59747bb849b1f62043490d957b0a82414c2a8c4bd2635126e01780d32d26150464f41d78ba215ac0178ab682d31194adc4009aebe00240eb856b02d111b62eb905882d300bc556846d2b3e3ddc0b49589279e3ec2236c1cd081905a63bc8e370a82209c7d885510aba0c6c3ab400988da3ec482b85d102b6075cbaf856b005e07344aa8ab70bc6179cb318f2301be0764425884f242e20b40048f7702d2567c47a90212786416c3f280fd1db20a2c66b446da0ae17440eb975f0ad600bc0e68e37155a1de455b88830bc5076e79180df193d075ebaf856b005e0cb487f8f7702a6075c82b85d103b6212c426882d2446509c7d8804f02c6620c2a0895d0a6e4d1c3ba858308da11a482d90550936215a0ebce3703ae175607280df18ce3b620ebc5d50a825d7c19690ff1eee054c2b5802f03ae212441b89231bf63ec22ead5891f625d7c19690ff1eee00bc6388f771ada15ae0e681a7035a06548268fd92b3e103a017c02f1b510d9e826832d067634ec5a1902084eb272c76c41c18aa64c6a017d0591c46415c7128fd9005e175482a966304e900be7119057005e15042b3905305a63ddc01a834508be012c67781c100b50d1607680e501be415476c95011e45070601785611c4a3f647138e37038241245e982471416416c4b9814313f9070601785690ac2159c0e68e3711060da41b38779209e40ec0e0823504763c8c810905b0d96181c1a2840d0e5e020415492c685a738dc065402f805e415413a84c52cca4e342e540d388ca117c828905308365062017ce27028e388c0178027005a034c13acf230382413a069d05708d21754076816320925a4c7bb803500fa020c0428cef1c6e558406880d30df612bc26790532146012c13a82d306e222242b582471416416c4b9860515ea19da2b5c0ed1eee00d4b624275a0a6012c85182b920ae11a404180851c6e40ec5e9880b22a6219437e82230a323a7c810856b0cf218243028d1727725c22017ce27028e01f4027904f037607047ec8f23013e4fe497c8275005d389e08c8fd91c4b06ec8274e23a09e06ec7ec8dfbab364162677ce3702b605640a6815320ae41247d88bad1eed319e4e58f228293052482a88ab8bb641620a4c0830b9a05847d8816f20ae059c0b6814901f23c8c455807120a522ae82b8f7708d236ac01a90491f62015c1bd902111562a9e7bd8cef065a413487a82a7154d22ae2349049106220d445591bd118a13bc5e9824718ce1bf482d879d13c50dee084837b0672592a0d9cf2319e63ddc01a80f91f6236ac02b81e70b9a176482b846900e2414c7018dfb0366412482692ad2042282c70ac33914c9380e0a58109140604a41198831106a28546c588a3118a416c82884290c9e48aa6fec185030e047c99b4dfb836610048264d3584b6285253bc41514ed16864a1894111de239c381983d0f410de60f281e301110a96361848b0dda276451c82a529f101462d085990732013c028837883d707240f595969a17342c2be8b6e8a1719f4285484782f612144234cf7a4024bdc5104af5a5063392578c7c31f8d2bbe8d592e705e6029467b4aed8d7a37c4b3c828c89c31e1c2704ae98f7a007a573c0df01da12da489c6f5045e18c49f4852d04b611d4489816d142a03cc16a4ae58daa3d82500c9cf0f2a4ebcbb3831b071a5a4c5004ae38eb61df4b944ae18efa32741b74adfb15a46bc94e8a72958b4e6406589ce9557007ca1b4a4f87f20f345048959125a24fc858490f8f1a1dac28e875691230fd41fd8b1e8cff143c52744e1887a17ac3e48515090a2454ad794cd1166138433f417982f2525a1d5cae702f22ba4a6994f682f32b9c1d58aab15de204457a8e3515562bbc4088af50756061c6fd8ae515c205e4a6c8891121e2b1418386c524de172c7f94aab95c237eca6c8aab078e0f441e68ac515be4e6405a96930f592aae6fd8ae515562b8469a83f915ea606c8a28ae315da27443208af09a6b53646fd8ae515562b849b08d35125a61c269ac5151a6937ee5708ae702f20eac0c38dfb15ea16ec7f94dfb95c22b9c555913d15c22b9c0bc83ab030e53641e68adf1bf337743de4df59dbe06747f447ad871a294a3a2c7ad0e8932ce659904e9be31af43ea4def8f0a45d428a91f49bdb2d245b98abd227a2c626f4c5f316821e045bb4de39b5603a466e8ed89b3743046cd8f988e771cec3a68538986b16244c74c31986230d42d88ae092eb1b5c4ba4af192fe2bc23a8c48b1f7e122c36186ed238a49bc8cc80fb2c22166c0f18aa482f3))) (q (ReplayFast.packedGroup 6 0x415c630905b006a0544023846901d246f45e981ef03ae3c8ca0d8fd90e1e0ae41fe81f9874e061a0ebc08d2b2a273482982b90bf50706412802f1ff600148d0934f00423ec40b1905702a2011c95981e72b06415406d80f31db211a479191bd011a56544e68bd320a60ae40f785fa82c700bc7fd816f000a07040b1802f08023fea0b1c02f1ff605bc00281630383413495981e720aa03cc07c8f231db241640da9413095e35040e084a482c700bc7fd80052342058c0178ffb02de00840028bfd0112577c07981011db23c8c82a90591d6e075ca0984af136e35020ebc02f1ff60084002819f03620d4c7ec8f77293a601a0b1c02f1ff600149a7402f893638dc2ea802f000a15ac55b816320ae075c0028d9903f663fc95a816320ae075c2b581f91e4600bc002905903f65a4c2e28fb1003208d421584af0b8508d62d685c313b22f8a0fdd05902c6415c0eb852f20a233bc01785410aae154c7d89053021a04ec20a845b25b620e20fcc1d703f241540b1905719de00bc2b58d992a463b64297940720a212bc231885083f3058c82b80051c6e11f40f8c08b20b1075e7bb802f1a45069e1568ec082c700140eb41498c461334a25412d905a212c6c340d388ea17ec3148452811713143fc4021800a008482a810113b5008600289db05a6413c0458fd902c2020407980f900423c8c76c8777038e504a045c2d31eee05840028e511db2276c0798f23011641241b4840121da40ec16a904d058206bc1d5408b82c200147288ed913b603cc9a780e9261e643c1698f7706fe015c01a8e3720b2566c04590572042282c2348e148117061c6d394df1c1d00862578d4120b2580c2b3988a800f0ab47058e0d0cd10016003800520ae055c0458f76800b001c0108ffb02b241240028fb102a63ddc71b8bac800f034c7fd849b000e415c23680d31ff600bc0039057000a3ec42e690550bca548c2ab8ed9025a12bc0b28147280e00acae08d40825b034c7fd856b005e415442c8849243e1734a918ed901da38dc9f68c6681a7001c0109056800f00147d8800705a63dda045c00505a63ec202fc47f174d001e2bc80051f621734092800702c6017c7fd85e30bce069c017834501a65534aba810b0115017e82c80051f62001c01a85cd1c6e176c441905508d204b47ec819b2cba042cab2882b105a05242a088131db2149401483692076012402f93ff071208d482d89c52041017e81d8e3700be378c6d582b91e32501caf685190446222481081f11d3d04b62ed9055000a3ec40039883025a16e40fd4007800a3ec40fc965d1fb2001cc8790590bb616e4096905503f758746d5412d800a3ec4c87854102c204642e685db2c0616e482a961d1a8221d2003c1f92092049401a8579000a3ec42e68ffb0bc6179c0d3802f1e2e0d14069812d000e07ecaf48241909a0e0446841f9824a15e42e6882d109607e47fd85e3034e0d140fd41f9a09207e476c85cd106a2314b2a905b106200147d8816101f2090413a847f147e2e9c119903b00923a8c24e905084eb09040028fb1209207e476c85cd106a2314b2a905b106200d471b905508d2160c2a0852504ea015c8de8bd3141625cc1b8895a84eb38dc4e54241a09207e476c8e37115641544e58daa83f3173441a88c52caa20b44258833110a05240fc80e511563fea0fcd05b036200147d885cd03f607e47fd41fb805e07620fcc47f147e0954af29020829320d44628831103615e40028fb10b9a41542f3846902c2160c53a808b8a82371a004c119278d00160028008801f358c0ec40059156415471b80051b56350c13a40058b9a22ac007802120ae177c0a48f77000a415423481511fb2043409b923b1b9e11a42c188cf242e21d425794072e763b6404581b3833e02ba002d05508d205447ec85410a8a414c0fc8ed91a86067c04780af102a207490f88af036613a42779051095e29bc00284132d02416a0fcc54520a63f6409b80f92bda3c8c6d58dcf0a8a414c2a3854108d205440b380471f4212bc98d905103b6285482d8241204207e4123823b209240ec1a88da483f3011c0a88241007211a4b33806923f622fc44c879f09de26742144027804e1074b0341db810e08cc22784131acd05260078fd90336052c08688ab20aa173409488311036008482b85df08d248cc2a2905314ea3b6407c95ed1b56052470141b3aa964c6c7918dab095e564a010c5d920b1003e4559055026e0084791800f1eee052c08481f8801f06cc0108f23001e414445590550b9a14bc29590570bbe01c4829931b0aca076a0d9c8ab20aa0084791800f20a217340d98f770a5e14ac82b81db00e229f482941b3915641540108f23001e414409b8e37029604240b48ed90292126425081b309b262442ef86a308de106c61a4021915641542e68e3713961c3cb0e809f1db212bc4bc8d431eee052c084802120a61174030c1b109d25c4c0944021ac3a133c82c400f80c23ddc084814b1156415409b85cd1c6e147c00789cb00423b62007c137115641540308f770296042428f84630072011c2e68dab09d25b1445f88bd046620bc44d8f7b0852109419685f903f6003c810946304263b6401493c88a3f12bcb0e8f2303f341640b48ed9029206ca0b4c1b1283a5802030c8ab20aa108c02385cd02ce044cc03877920b21764a289057262e) (q (ReplayFast.packedGroup 6 0x1304032811f158600c455e8ab512fe141cbd38abf07561df43a88ab1090a5d3c746894315e25e6c2ef8aa927a61624b4f988f26365b32018c0650bc22ae494483c7023e2b0c3f48abb0c7621d455f85990bc6177c0f284f30062196a3f4c66310ea2afa331c5990f16198c1d1981c8bc325fc08f8ac3157e178455d864125a24b3c32dcab314562ac22f0cabf00ca17849678ab08bc3047c561877d0eb61b5c35a974f1286250496088ef11ce18e432c865b06f21782032c06509824b4408f92cf0b95019603284c08fcb1e341fec889015101964bf8ab900ca2af494483c7023e2b0c55f877d0a0e5e9c1d587510dca2ac43f183fd15520c1c80c969e87fb250cbd383ab0a0e1b0c1e3811f15862afc3be8ab90d721f141eb83d130822ab4557831b09061f3c4df8fbf0c725fbc6b44065a5120f1c43a8abf0ed6019455683cd0fca2aba032c11f15864a241e38875157e1b5c44789430fd2474cbbc87e315762acc3bd8065192a38d411783fc911f1d8494483c710ea2afc1d0876b248a130464a85992c662aec798853490eb047c56186b90efa0174bbe8aad10531de4676411fa86e20a408f88111579047e43a8ab3023e18e4558888f121a456487991451575223e5588e5d1582047c31c86b50db21c0c26f86fd111e4ebc8a286a12595223e43a943712fe170a43ad4371cba21d456048898a3a1dac94786a712b9047ea1b8e5d1582047c55988758b76130208fd4370a82047c55f93750b85047e72e8ac125822ae435c87610f862ad428a91450f021e742a08ab90bd22ac455d8d69087a617484988f711f638644748915124a1de44de8aac809b013408f4345809a0d12046c04d011921960268cf68c8701343214455809a11521bcc04d06f12166026891280cb0134032426f809a09ba224c04d0891215e02688d28b2b01342ca467f809a19fa037c04d00dd213e0268d1c909b013445643bb809a0eea1d4c04d075121260268c8484d701341354421809a108241fc04d1a79199e0268666906f013454e418b809a062a282c04d0a0920ce0268df285f3013417c482f809a5a9a415c04d1b09209e0268c789017013469444ff809a13fa3f2c04d14b11dde0268856874701341d1476d809a23f2397c04d13f11c4e02695de8e1701344c046cb809a1c4a33bc04d14a1157e026855e80c701340314669809a292230fc04d148d182602697f68bab0134521450f809a143a2e7c04d2b050ade02682b68aeb013451a4571809a28c22b7c04d238115ae0268a2c85f7013417d4305809a0c122b2c04d1449158e0268a208a8f013450f451f809a287228cc04d1435022602680888a03284c4ee427184e2519a078c2a501e113a6542890c89c3368c80444d98f9e1ef2026d4d3009908762ba92b6809f1b6410e404d809a013c4da44cd83923e7a24dc6dd2ea9013e02785b11355126636b8eae88db1df4b3844539906250a225d083096641fa215c6b9261510762a28f4087fb171c8c985c4809f2554026c04d009e283c5ef43298dd24fa20bcc6bd0c9205e20c1c6d92fb9047e08f832903050e263be94e506dd0d9ec0f8be2868b1de451e875686670c6c4ff43258dca33a2169c26509c10ab68a48c81173a315a13cc5b3112509d6447894327e108d62b785710a3a5ed498b41fb81e603fc28086ed00fe0204592844d066507c637d916083d7090c123870483af402470d8fe880ef28e403b41a981e664220d2cfcb1fbe06940d48f571d76032c4e588528383147406641af8b1a00620d3d6b31f4906763b68a8926c6481c6894163956e534c30f408d8f36476411790a30dea52f413c844b148a0c940a293b680c31e6433c402f8e723bba010cd4d025100160178ffb00423ec404680051fb207148274005a0b200bc7fd80211f6238dc0d39053000a058c791804d01e6272cb0e9663013e1c3c76c84af20aa350c4bc845d1eee052c0d8806128e2280c2e790510466415c0b795c882c702340178ffb0042058c7d84005811a00bc7fd80211f6200140848f77321203cc0ce41a7811a00bc7fd80211f6229ec0cecf2302c70724827408d805e3fec0108fb102c6415c0a88047000a02347bb81671ede64249598ed901b603cc82a80331e4611a40ce904d080241240d39807026a3f6401581071d5627d463084af1a8220f482d965f17a60bba0d3c32d06aa35ea0cec005005e3fec0468f771ede3b640d3819d0ac63f620d3c005005e3fec0468f7702c6415c0b392b320aa173c55b408d805e3fec002934f02c6415c0108fb1038241340eb8ed9035e2adc0d381f1065a0cdc824978521da036c0798f23011a07ac81d81ef29fe0d9c705962b275e551a0f8c125155a209c70e857d157d075e0e0904d005e3fec00280211f623414824810913ea254c41c41c1805e3fec0108fb1021200d4002934f02c6415c200904918c227d45fe905b107e20e441e8885105a579481081c100fa2a9c01a802f1ff60014200802117fa058c82b8fb102124124630905b13ea20f441f88852bca40840e091a1269e38dc76c81d720aa07ec0f88f2283f700bc7fd80211f620424824904f13ea20f44128125000a023406e81eb2b8e273481d84af057207bc2888a610e16189cbb08a93293d075e0178ffb080200848248fb10212413c4fa883f110a5794810883d104a20e4416889702c6) (ReplayFast.packedGroup 6 0x3c8421a87750f5214d2352c075174919d63b587cf0f1a1474487858d12ba4c5c19589c90d4a54149748435085e020c6a486752e051f463c8973e80eb00345aa94d30f62537c568807507561b6c17281471126620457f8bf32cf6365431c8fa88d0318e43404075a9be2b443d8800d16aa1ad413b807516b61b5c9ad8aff218224d449688ef214a4764395d1d316a501d685a83c729be2b440068b550f624b1403a8fc504322d4c87588930eb65bdc24dd4951be10036006881116b5003655b94d30f620034589872b11261f441fd83ab29be62044c18ad117e6126c5a947d19126003458987d115fe4ef43d8893f10064304b1047d1801a6204589472b801a051c589400d956e0fe43958893277a1cac55b83f90f62224c3ad877d0fa20c6c4a1893f248a42ec4018d3715a20c1c1f589c7041a00349cc81f716a204ccb4789c30c722d4c37485052cad1f461d394d30f622bfc62996848e57481c3ce8ab707f21ec43958b350f0a1f9c49f90bb1006256469b8aff15a20fac9bb859f1a7d1cae9c088928cbb1e2c32e8f4a87cf1b643e883e712e23a54585872b1a3125c61f38add090a1b643ad86b50fa21cac381890b230e200cc388e0926b60eac4f6950b0e626092395c6390c8e1caa1f3c97110ea0f9a4b7c63912dd0f9e1f386470c7216b47d443e7890a1b643ad86b50fa21c0c4858909100622c4c3885ad12ea2ffcb9f87910f260f9a4bac7d100f64d541d5935b2d2245142f989d1007525c636c875b0d6a25c4381890b1212200c4589871078e2f1403d934d26aa0eaa4b8d1450c721e744b7d2c116c11d5647388a50ef25f143aa8a848ed31da4648480b94aa202c9ba43e7966a0f9c5a94955965e45545b548e98d9223a23d8d4d316b115762ae878f31f91d2e1d08599303a325470e87bf297200bc0998d2504aa15ba395d2c116c917ce2f98b3b07de20445a045f38e960eac2f98b3507de2d04395981b16411d2e1f7938d168117ce4aa899d07df0fbc59d94cf0be625fc4d545f38f620fbc59d8b3f161e2cf42f9874b07560fdc21c8941127e256457d820d07d60c6c59b86b913862a1459c8639307e26d23d8cacd161e2cfc1e8817907de2cec3a5d7a7136913a61e8960a87df1ccc27483ef07562c3c35a874b0c910fbe1f7896f16790fbe36b877d12ea2c3c4b8897915f61d7c03d83f90f625d944cc8b3f159a0dfc1f7962492f325d4274cb0f0dae53042748b3f159a25e403d497592ea537c5664975a6b62bec8bf8b3f0d6a25d24dad4d313572ccc59a85ad167d267672e8b408e571cac399d4d3167d1cae587807b0d6a2ccc346c3f5090a05ec9c187310e4a1cac399868c92e318e4320943516711b363598c9c89d325bc59e87e11bd20fac18d820d166e1acc366864709d125be4c0897f16691b36a608b3f0d6a0cb436b87e112de25c459e8de90c8e271c49d870503ee03bc6ff899d08d21b324c0d4d312a925e61fc805292ab2cfc2d68b3292a7141c4bf89c12ff124960a382ac9247191c6ca491387c22bba195c52106561d5a47ed30f06e923a624589de8ae342fc3cc857113e50bfebb683f905fd234e24591130d5d23462718783291922f631e8641194122b621186909157534c61848978b620eaa3ebc5150fad130663b84c0911f09cc24986ae90430fe4c15467f849234021b6c31b0ef25a4c1b68ce48bef349c6f3400d871e0824006426b871a5d9c1b9879b2d25086e3c183f7278a250c47788fb0d6a20843ad86410bee5bdcb6983891332086c174845f14c9007600e86e904d601fc33f401d8dd2143400e488987a209845764875b0fa28023f4cd61109e62ca308c3db1be11836a7092568bc31e54bb345278d461a6c07b80a2850f0f141df84031ac1051e1cc878f1e960a1c78e87cf26ee16343d58146850f0e643c7920080f7047c56194d3158200c449690a50c1a2af443a86570fd22aeca698ac1023e2b0c03283ab0f3217845548d07155e1f3c191820100f6588c556407ba9a62b04018811f1586183455e8065075617845548d07155e0c8c3e787e915761e6414386390cae24d443583d72cf601ec55c81f70ed227bc293861080cb0a1c31c8064850f1fa455d860d157a534c56085e1155200c449a88ef14ba0eaca1a811f1586534c5608031126a23bc3068abd0bc22aa435e88bb05c229741d586d70fd22aec3cc822f13060b54bb394bd2a660fcc80582868caf1fa455d860d157a534c56085e1155200c449a88ef248a22243c5888f0c72195c52e8ab907564e7c7b18aac911f2224a698ac10c1a2af42f08aa900ca0eaca598aad2cf644dc55c40658fd20192444d4d31582047c561860d157a00c449690a510eb5df455f460d823e2b0c30688751575183644483ab29a62b042f08aa90d7a00c449690a5126a491408f8ac30c1a18e432e8655157e2ae43ad8439273e17fcaa38f97155918369288799023e2b0c44483ab0bc22aa4a698ac11a0e2abc447973f0d7e53fc306488f823e2b0c2f08aa911120eaca698ac11a0e2abc92886e904be00c449a886b1572446cc338aad07ae4a4c17097fc91135e9c7c54875a9a62b04a7180308fd3534c5608031125a429408f91d31585196e17e91af0e3e2a0478c45e1a9a62b04018892d214a047c56191d31576537c55784c12e7a0eaa260c6e527a10196a1a8aba8063)))) (q (q (ReplayFast.packedGroup 6 0x4c2e88162823711a424e907681cb033c0108e591396068a067d0010026104408d9173002641ec80080211cb214bc83981210ba641dc23e80cf0116068a067d0010ba641dc23e8edd082200847da80e51fc2043404780cf1032205441d889b10860ad4afa81810a8241d42d684bd136e0d7400c8b7081cb400407280211f6a0534b318f2d225a57f2090c411001a004e83d80211f6a40040a685cd01be004c76e8411024214bc2eb907320ee118cadc95be8243400406f85cd00423ed40a685e70242598c7f081b72a45054e2a89072824300847da9001029a3cb40d181d91096485cafe4013a002037c2e680211f6a053400990770bce14bc2c4907308c633cc7f08f3f036e214409084af082610546ef412188c6109442e884b03bd004e80085cd20f600847da814d1cb2175c83c81211396068c24e90732bb21194009923a824341ec2eb90792002037c0108fb5029a011c2a0854520ea154425e847120e6113c232802d082647943bc876b0eea04847f090ff2206141c82f80831ace19ec1098f928243400406f85cd00423ed40ca9566823741e42e8800c81bf03b406f907681d7039414a8edc81bf13cc72c80eb01ca037c8268edd1e5a4cf424b849f146d0086010907a82233ae47f040219cb2054c0b095630376417c160828b0042176453595711f0a00ac083811b02aa50bc83a804b024241dc22e811103c23b7407c89da8223417c11c8243048e08fc120903f209a41f4814811120e5078607493fe8243155cc7e855d0f563d2a010c1530042048476e80dd01d2039c7969077209a131416885db2af1048601082c10516054c0b08e590642272c2ed8f2d01c641da010d0791cb2078476e80cb05823f847c2810b0376417c0ae828b024241d4025845f27fe090c11f8241209a40a48398ef70bf20082090c2c11fc2042c0a980f90376417c0ae828b02c257b4090805727fe08cc1238a1520f907860dd905f20f205741608fe102a605840f090750ace580cb49802b1f0a50646df907683c306ec82f907902ba117c019804b03c246f441882c11fc23964a0d80cb1f0907861608fe1011e0a2c0dd905f02a6058412182470482413483e81e10aea41da190c00d059f4acc62d42c182323c0c0c341bb9cb2220c3a081bb051604640c3941707790a2e72c80cb203506ee0dd8f2d02a641c41b4903f05820eac20282d48377054c72c80f31396276c0658edd1722176c2ec8f85080a41dc83c846902ae06ec6df85b9321e3f820f0cd5d20e506ee0028edd01ce054c0798e5911061de406b973b000e00945a18369051640fa0a9d00102a606ec2e890788377566c7f084bb2002056e0dd807a82a7185c80084bb1cb2056c83a840b31063f8483882cf03c23cb41908153175a3e12190c73705820c82167d0010c2e102cc418fe1037612ec32b41e188e65574015957082b7056cacd8fe103c23e1408590010c0a12ec0dd954c83c3185cb49415b8c2e5a4c83c845f2002056c02586170c0a12ec7c281e131063f840dd81d9109620b4b2e41bb837641c20f0cf8503c241e2120d05f047e0b3a0f0d001006a056c909905f2002056c0f0824107350b3e16790288c2f12ec80086050a82155c2b39075009641e422f86171f0a00d4800907902b6174490a805a8c2f3964065460581da039406f90771dba540479644bb9cb2032c7158f5d1b8111863ce832d003d04862348121283241da213c1510a8a41cc83e84610066011c25d904d0c7e109ca84889d1132229c4fb80b30c2a185c32284af207e1814034463f808e41f4839854502a212ec826857908c200cc31f88a7119a1614b9b864f1002039420290008c7f12ec8268461006627dc05986150c2e18f431f84af207e4eec302d54901ba3cb225dc4610066039c122880910024eec42e88a7084e18f44fb42959cb203b407580df20ee413479695330da2125c14a84bb146e4cf2214c51f2e190b3e82f8e590472090c123903f209a0b3c83e432186d240fa167d7d314e20c84098911885770a84302986a8243117c2329075083641ca088c1110242101482f41118e1641e407f897304a239640b381110226045c47285751f6a3f84998907520ee0b342a28f2d17be3562090c70b20f205741bf8465004600ac0f782cf04a2396441594ff04260a0414f8c030bf23b7409090770852226c40c9727253a3cb2090cedd1f0a25cc72c8dbf1fc204840c390b526610a2e0248405000a0a2c15d907092f30e74bf8835a89ef11fc27b808892eb01f40998fd321dd25c63648775086a4eac960848b0956470c6ba80fd21de11fc54c80250cf2167cb8481330a6d1ec612c856e8e570b34b2843e5801a1f349c08ae929e90036352800d0f261f3419983e4801b1cac0068b550d4a00641f283eb139e0e34b4994b715351cae35287cd158a0f92352c6a516b60f9403a8b130e561ef403d818707f2372a395c6a516b601d45898ab70b8a061c1fc8fe487cb2adc03a8b1307ca25c41d543e595fe1ec40068b5500ea534c629872b1bd624d447788fb07ca1a244ba8ad104da1ad4875915111260864b7b91d916a51cae4ba8ad10f622bfc03a94d318a600345aa8b5b1bd624b4b9e90a50e550f9603a8b1315fe1ec40068b550d6a0f924bac07516262bfc3d8800d16aa1ad413083e58d4a0f924b8caff0f62003443b8b54921f) (q (ReplayFast.packedGroup 6 0x68c6e88d6e808b006c010800f20f23ed402290750a8a12bc79680131f0a019c42a81a3020241ec00585cd0212052c0238079007241cc05988a9114e20b44668129025611842c24079806a4eec3ce811a80cf003c83c845f20ea011625e907a8037006c83d403988ee019a00dc00b001e011483a801b20ee4a7c01c809f0e1e061c8c0804d25cd00e601080131cb23f8409180391db9019e119824102da022200dc00f20f200847da85cd1cb21314a03808b1dba11dc00d40458016173472c804508e2022a022c00b001e316a01cc0211f6a004c7c2814b1b7d002e0079079002600847da8e590072034c83d854520ea0114005807900263e14af68a7b02210116007907900423ed42a2907520f61504234846500cd002e01c80d30a82003c010907b025a3cb483c8fb50a8a41d40098f85029600d40238e59008a417c1bd90290016070c7f0901d2c2e25b43688299000a24f48848243263647ec83997371ace104cb40400b80263e140108fb50296034c79680390a82003c83d812d008a417c1bd902920f2151483a8035008e39640b185db2036407407c961712da1b4414c8005127a4424121800b263647ec81f80272d9a2614b9b4045801e41e40108fb501a6151483a907b0072004c7c2814b006a05b406f81630bb6407483b80f91a6a41c4202907d000a1c04122804481bf00847da81c920e1034e01c808f001e41e40108fb500263e140a58583019f04f4466408f801e41e4009846908ca41dc839849d203900e6067800f20f200847da80131f0a04240a580470a8241ec2a29075025220c401c95911d46019e0a99076807300847da80131f0a04240a58129106a231400790790a8a41d483d85411cb2019c2c3879d00724004047905f2e6e090c11c8475209a40fc26480d313c60b24386408f84660196032907d048a1014826406582da00847da80131f0a04240a58475194a173c072403980423ed40098f850212023caa6400f80423ed40098f85029600e42e680652002037c090800f00ca04b60098dd082430194800808f804205347da40658072176483d4039a0f600847da80131f0a04240a58065011e00e40b7870f1ca2039679681691db900e60108fb5200205340098dd10071023e0108fb500263e147f0808f02424002047cfe100263e140b7808f0072394475c408f804206047da406580423ed4096816f00ca023c7f081c30275023e096816f0026394476e901d00423ed40098f850212052c09488311146023c83b80e902de011c0b4815a80cb0394032415b9e5a03cc53d907508ba136c9ff9073046611e4044413bb1ee3cb2072c013203604b40b7808f20ee079c079815b01ca3cb2096c08f20ee00847da80131f0a04240a5900101da04ec0d18dd10259056e0c3934d0b8904ee0108fb500263e1480080ed0212052c09d812d029b06fc838413b8026396403cc9cb00f104b60968128824338ac6b9411b806a4ffc8de801f10625782072c0211f6a004c7c28109029615042a9813b20ea20f422e843e811f023cc859000811f023c7f0815b0026406a067c0211f6a004c7638f84811f004c047990b1ba1023e83d9663004264340d1803980263e140108c6f1f69006e23f84268027004c00d9077044241ea00dc01300423ed401c8fe1011e036c07f80f301f200147968edd0386006c83c815108d2033c41c883d242e2094177958b05c624aa067c0391fc2023c00980f31e5a006c83c80211f6a0544067401b80723f84009808f01e603e45be8edd1e5a006c0108fb50a5e41cca42819f095e12cc537907508265702047c08f0026059c83d85d903cd033e08681c30271023e83c846900423ed40a880391fc2137c0098167008e316c0478edd0066067c07495d110322074911880d115e08cc27780890b06161c2a2865120ea11d483e408f89be004c7b785df02ce023c39c87790a6604d4011960709161a8400d87ef0b95023e00d80131ede00e426f8c5b20f211a47f080211f6a39644e58f2d038621cc2a2907509be177c7d084af0b96451470c40398226004c4ee98068037004c067801b0072601c3bc9316807341ec7f080cf20e6006c83c846500423ed40a88541002603942e685830072233c76e9217011d03967f080211f6a04340679073003641e423285410026059c07282cf2475006e067907320f6154c83a84150a6239644a785550b1200847da8d4f06960d1c814905f029e08fc00980211f6a011c1108f6f20ee006c76e40cf8a5e41ec0108fb520f205442a08013008e033c76e8033023617342ed907708d203a480285830482233c2029217000a023c11e8fe111ea40a208dc0cf1dba150400981210236058a090d07900423ed4090814d1fc206060e29070829b00cc0108fb502a2004c0239807044241dc4d280e9200a0014120823d06a240a2090c0130237088462d40e5802600847da81c3321203cc796408f811e176c83b80e90365033e83c811b019e00e601c854100423ed4439923b1fc2041c9e440cf893a316a01cc0211f6a39644e58f2d19e63a12009c0cf20f64004090907902d614bc83980130ba641dc07e803908ce116c83e899320e900e6090907902d6033c80080130ba641dc07e847d011208cc2979073007241ec30280211f6a05340238069113257d42129075082656b2009c0e50026058a090c0e52002) (ReplayFast.packedGroup 6 0x51c0d1415b833a1de4a73815a833b481ca3a814707321e3ca69819d02360fcc9dc812d153d01961cc80650cba06ca032c5cd013a1b14935839900ca103a0d9c14702b6068ea6980e987e603a20adc31b02b629844dc40658d8a02741cc818100c9067690382f48333035c37680a280a30e6404e82b90d8a49ac0c0819900a2019670881610f1e40d40f3806501f207d406f4199813a49520cbcf0d1c9e01ea0c0c3990f1e19bc7a541698732046a0adc78f0339054e3a08e78829b1f2446f414992c23a5201ec3f1007902ce0598ed081ff134407f40e58eea039209ec75d232d01de531807682771e6442c412d82d61f7a095c5291b1104a6355852682471f3c1954121864e5d0a08dc409001e102a08bce0d1c2d04463ca8f0a8217229419740ad81c202b207fc0f5197103ae3e68cac816b163461340a18b3a167c044409d87321e3c432401d93de1a5c305400f801e007407f84050f95003e201800f003a03fc20282e1016a044410f8ea91aca0dcc08595eb321201ec648939702362f7c16680d72ab6034404e83ab0de6124c050850b1122300c6868307022e03aa08dc405080602d410f810b030d045e83183352061044605a8403080a3aa43ed801d01fe101405a840332124e5c9a7810b001e19f41798187019d042ea4990b509850396219866721a50376bf48b7681a70fe41fd88aa816b03fc00e89da813b100c9d387d90619008683190850f3e422200ec021022e100c8b980d3003a02d404e81870016033e54780e48043045c201917301a625fc00e80b5013a101403d83ab1122042c12880cf06f2383c22c8307053e0a8406e8e670e1e4f4c52b84ed0041042e069801d013a0eac03d8891022e100c202810b0221045e05a809d03c61014a828135043e3aa46b28373022e4cc2088c0d3003a02741d5807b1122100c8b9897f016a0b844af82ad1612258c57b8b0b087209943728943001e40c4029913f0a160b0c18389d304362c12085c215154103ae58282ad1616528458040d3813a078c20287cd30fa1e54069824b043e037c16f40e98a16002a072cfe903323e22069c79501a5037e39c8d54803b02740f18403080a461419183bf003a0c34b9c88fd043d007620190bf0d360c8c1df9493013a078c2028309003a037cba2837481bf4c3c3cc96ac81bb01ec1d58891001e418c76f8f891e6a015c5838e831c2600cc19b815501ba0dbc36d8b092ade250c35a88ef03d5034ec3e9145206a3ada067c0b5013a078c20184050f361e643ca8a6106e64c3c29290ab005259b414f8ecf004301ec1d58891001e418c8208fe91dbe3e2411c8337004102d62028403016a033c3bc809d03c603fc1f1826b04a235140f785970f5a4c5cb4940cf9102446205ac403080a4e5c07f81e30f621014067830508de0c04201809d0a561de405a826b14a608c457583710aed033e07f81e3019e034c6ea826a81a7033c201843307c6446c13540cf880610141ac8db3063e10cc1bc409d85e6039420180df2d2a0bf4067809d01d6003c76898df03c60bec2cb877905ee03fc20280d3262e14dc01796932c35034e74c82e10f62362c219863300762d8434a40cf90ea037a04ec1e305f6165c072840301be5a5417982fd080a03ac0698745036a027406796170d9d02762cb80ff013a03a2075c1e305f6165c07f8405303a1efc3d8802e81d31ec43388cb7005e1bd4c11835a813b140c36484310946129404e95d481cb100c8b940df880645cc179840301a642d428540d38806002a067c0b30cfa0f1c960874b0e8a033c32381a11fe9033e33683cf07b6328a059c0b307a60f3c61040b398020f6c653408f83422b4a045c435234e1b249d585d4804f106c01340398ea600e203cc5890469019e63997c7192501963c6928a808b12045d340398c562f2a010c10b032e51ca00dc23903d20cd416c853e8017002c00780eb2001003e005800f0026006c79680e301ba01e483b401b9cb2272c0058edd01d241dc72c907b098a176c8d087f88017002c2e680211f6a004c7c281090296006c094812b065a41ec00f80390a8221c200dc00f20f200847da80390a8a41d42a0801b20ee41ec23480131f0a052c01a80471cb220c48de804520be0dec11c8243048e40a481f904d20fa07bc31485fb02920aec88682c90d5d01160108fb5008e004c7c280350296003c83c801b20ee11a441891bd046600e42a290750a82002c83d8065253d00e60108fb500263e1471d80211f6a004c7c2814b0212003c83c800b0b9a006c83b846920f604a4095832d003e1e740678584803741ec00d80211f6a004c7c2803903463744637403980161734022803920ea11c4007907900423ed40098f850212052c0238e5902022f5436180670a8215ec98d844f2cd2132483984130dd2076c6b384250d5e022444c816d106a417c0958243048e0cb493d904d20fa0a4c363406780363cb400780211f6a004c7c281090296019c0948831103657f403cc6c11db9019e00585cd007241d45ea8101001e41e40108fb500263e14084814b008e023c03c978520be090c123904d0e2a41f201cc01b00161734007907900423ed40098f850212052c023845f0a8a41ec03c8067020200e4839808b2cea1c4442e832d119e007c3ce8584811700847da80131f0a04240a5947080cf004c7c280211f6a))) (q (ReplayFast.packedGroup 6 0x1b8c56c875d01521aa4247848d035e0034c098941118e239c2d68adb0ee20944566851d0ced09469fb85b524ae10dc7fb8ad4835f1ab40d786e30152121456c875d0efa17e42f487c7299e2b6c2ac960b311a0f1c4a18941127e23fc8c38251159a145496b8917075a0c3c1e18ac884a30f1c24786ad0d5216241288547078509463de850a835f1b8c0548485095e2b642fc8173035e1aa4247848d04a20034a678adb0ab2582cc4683c7128624fc922918725ae16ac56685130b12098c801851e84c717e42ac8119022614dc29c8423085e2544985984d2535094637180a9090a604c2d6893f15b6461c3b892d70b562b342898676835f02a40d78245801a07ce2d681dfa9a62b6a0d7c5f90d86141c7df84a32ca65854217807f12a5055658d83d116e904ae0aa92de815302a45a6812b1cba2d3a078d4ff030102a60958b4f0f9a03c45a580a916922b3c0d78b330a3a1e4c0ef8935248a0ccc0dd8f9903e62d120efd0c1066606ea0d7c1af03be09441d541df959e02a45a480f1169604ac5a781df07a20f5c1228b1083bf0b9412f875b15da248c0ef425182564e345a741af81522d240788b4b0eb604ac5a78acf0db61b5436c83ab168e2c8c96285bd001a094448f8803218237c40dd83d10fa22c42095c0a916922b3c0788b4b0dae1adca698b4d02561d6c36b877d0d6e1f8c946894313e20f5c4778b4503764b049ad863914ba0eaa095cb4d04c62b3a078c0a916922b3c0d78b4f025607d4078814727025de41f741afa9a62d343b580a916922b3c3c481af21721edc31c81af0f121f348759365074a0eac0dd8a2907ae14dc9338435168904ae591812b04cf25fc006412ba9a62d343b586b704ce2d14bf68269168e0f441eb878b162206ec9b1812b2c4509a6a698b4d0ec21b643b5928930c624d459988ef0b1a5294bf54267a57e4b045a3863911a103c65a28acf29a62d343b086d7128624fc40190c1251206ec1e389bb06363a1c31c863b22363eac5a340a981525c8c0788b4f04ce2d2c90382a481e303c40544267815213d424591a7168a269c21b8267089a2d1c8e9917b30a1099e05487510fc2171494040a98152533c5a640a9959e1af45918811169e1b8c13381bb07ae430449690a5255e2ccc054960b169502a628e876b12ba1e34054928f240e1a9a133c81116461b0c1338b4b013a25fc1d0926b251e2d1c1348b330b8224ba133cb2310222d3c3718acf0d7a582c1e898811621098e2748b1081e31f343b9914501e1094692b80c30c724b045a24247b14e2d920f9c775086a430c0f9896a848b5d040dd42418c721d7492b422190222b5a0efc1f721862d120ecc7791f4e1b443bc932d03b209cc137813107750766368932d055e0acc10480b70172146433441bb83b6077ca698b0904362c1435a81e103762c2c0ec8af90dc6257c4b1877d311a1d6cb0589431282142c92288ef11ce115458086470d224f7cb478d8d12764dfc231815d047a087e272956e8437076c0f08af703762c2c57e81d915f225fcbd382ad0756623449f918721760856423807a83b7076c00641e183c208541568afd12fe07a210ac21507562bf48bf8b0904362c14bd381e88437076457c81bb16161df48bf8b090eb65d3c49f8803042a0eac7b99870842b086c8bf8b0915fa08540ec8af9090a06ec58587c52e9e250c49f880321b22b1c57886bd30821c943ea8b01078e524c7d2421ba2fe2c2457e85ad001a06ec58581d915f212140b9897f055a62344a1893f230e16ac398821b15e20f84563421b95fa076457c848503762c2c0b9917f161216b400683a7042a087c582897f055a623449f91870b56146c39884871282239c4a1875b0d86141cb5c86e30f8a257c4b194930a32002c3e993251602610410d88fe843f06ec5858afd03b22be424286e30f8a257c4b191b11b02250c49f8afb230e200c96885ab090e2c0428d92892d62610410dc3dd04ce098c44a41f5a57e25c20ecc1f515ee07640f0d17f161107660ec800d03ea2bdc0f08b0503762c2c36b8afd0f8a1ad410d84f3259e2c042f4821f15f61e1428a9779251a250c4a083c7122e0c3c1108423311237642528ac7078627c44768cf30f820ab2110c1bb16160784582821f15f65de44a192450436076400692cf16024bcca5182ad0cc62c0a10fc1d9001a4b3c58081f515ee078458281bb161616e433a83ed115a0ab210dc1d9001a1d849678b00842b06ec585877d124907660fa8af715fa45fc0ec41f583ea534c58441f595fa16b4006807b03762c2c4bf82ad0efa0e9c0f08b0515fa44f4bbe83c7128625048b9924511ce2c24285875b3112115421192f3160107a62d6800c83c3076c3a8800c83bf25fc15641db95fa534c0ecc5ad161106ee3ca8811160a397458486b5108201ec57c87e121ce0eac57e868d15ee051c0dd40f18d8603c20e1c48b2582430c61486c70de625c20ddc2ad161606ec3209145160506ee58582ad0f2a4ebcb43862d0da60f1c8bf94df16123eb456341b78ad615ca0d9cd030eea022a0cec1e303ca003c333871e830318dcb40863082b71b1493786eb0b9501961b5835725d1014659485e702c500469bb815b033a019404e8811028e0e643c781b30d8a014493588ab075606042c680110b4640d4708401182c631146168c4118721b7400841b382b6) (q (ReplayFast.packedGroup 6 0xfe41b7c17b13d50c961fd845306490daeb3485e686c70e3408d436189e65eea1aec3f5087a031479742318ebe0c4444641218f2a451419193ad10de0484b3f970b04610d6ec878a7886b360bc86d8ce886af0f2480b434b88fe0404044434786221d7c48b433d93a218e496088bc86771ae45af4339986e311c242843d15164b5a10ec6b504390cce9da808327650bc61788845099a3c1a197d69327310cae5a485ad064f534c5b84249a9fe3d22108c211057e3162108cf251de20ce478a41ef83de0924530976104210c8634f9796863b098c27b91a685cf008caea426d801e0012129c5890b95082e3c887cd214608bca1a96a106e6037cb75895b2c05039610580e501110666043807f150602243658de481d31f3c94e80f714e60662067c0e909b2033c08d88570316003c3f4912881d3136418e91dd023629a48c5839f10ae022427d85c2819f033c96a847d063a033c88c817106c2094c28787cf0f7a1692067c7cf02d6033c074850f0f7a63fa08bc25b1bc903a618e948712f1033e3c7831d0f9e0802056c38f07220222035c9cb10c1001e035838d037601ec0f28401001e002c733826d01d245ccbf980ad01964ba4c038bdf0046272c00380d0815b0e3420081bb04da002c1cc800f03ca0e540749173160e399c002883308b201ec1bf8f89067a0c8400380cf1dbe382c1d58e83022e3de437282e71e6a0da481980c50f6602b2190c07b001e272c0c3832081d345cc074426d80160e541c694df217e0abc660816d9f120cec818406b871a01ec200800f02da002c03594df216a45fc70f814880d7002c1c681bb072a0e6403d837f11220eac03591730a163a0cbf98b0705665cf413683f90ebe0b64b748b1680d7143c4d686ef00d603a2190cbdf06d20c7e16a8f790755075e27881d6861b01ec200901a8603139c2f2816285ef032c69c42efa9a616c45f342e38b5e058a168c51d12f90b3e2d8807a856f16cc03d403d82da00f2155c35300f509a6bdf895280ef1bec03b844883a3067c0cd8eb080cb1e6c9f08376807b100401e8065011f585c04c8dfc80cb00f4c038401203900f601e80f9011e213c3bb8065012e279cb034065807a03e40478777109e3ad4007806505aa00f407c82d108020f0415b82ce80cb019401e80f9011e34d41ca884f05a210041e0800f1cda27ec167850b2c8a50cc9be84d7151e09a46274065807a023c1ca85cf0802003c66d81d129fe0d8c0f78973055619648c782db0d3e019480d41d1807a03e416884010782003c0e8800b05aa0ade5478cb315e5074601e80f9011e1ddc42783950b9e0744434866b0d42084c012960683a300f4682987d228a03e4047877703a20e5415b86710282181c29a408f85a200f40e883951a0a003c2ea840101f20f0404742d985aa561c16b408f8016023c74141d1807a3414007979f007a003c07c884f0eee340c0e842d1880245ca0e8c0f903a100f6200803d0015033e2008e0b2f22213cb4f403d880242ac06782d9072a003c1688e0b007a4ebc5478df485a3100485582d085b3003c15980590fba142a067c4012156003c16780cf05660b468b9850a819f03cc0f382d1059e10040688023026a42ac8b980ce85a34e343ca929127a50b3e200800a856709b41598697000d0b268e68f3916dd0b0659d8cd10b62337a15dcb612a1e2dba157d0ff25d204541df41d1ad9a182202ac00f03a20154c4e816b133e158a0e8c30b060e43bc24786c3061201540e89653013a003c78686431afd07460b5872f1a35015604e800f00aa2a946bf4055801e178c6b882fd060e0c2c02a82af07be32fc0b181871b8a074406542af9ae2178c0b18dc52a0a32fa02ac00f0bc61fb46b8818b0a3a0c1c02a83090616046c334950521fe393c0b142a58b1e162c2b142a1813a103a149c2a1054a14dc2ec8293055e0ad67f9819b1f290abe0c383e12c2d0a4e15285370bb2306c0c383e105250a9629b85d92c510a4e15085370bb20a4a150c53702de4d3c8d092b30e26129214acf910362066c77396171fe10a4e7ca8f270336585c7f9428b883a3bfa137c00f0e3d09a62258f34844316642f341af804600a43cd87ba81cf03bc0738ee4830306bc56e81810441098e96084350d92469c255847f289d06060c08245848a02a20c0c6fd035e2b740c08acb101e16f49678ad904c619b20c0d4d315b612bc134826f258218e45068775035e2b7400c84350a6a14840178fa7218612bc05486f1257e060456c81ef07ce147cbed426f84d206bc56e84af228a38bc50642698dfa06bc56e85bb25a21624336880b15b2098e3239326835f06bc56b80a929a62b6c74c8263258218e41338ad903ea4afc5658ad50b5a28ac00692d11599099e9608639218610d436b877d2efa1d6c4a1894111de239c38187a1264a137c2bc8521234e129429b851f12ea081c09a4263835e2b5ca698adb1d321b5c336826315b21df4bbe86910c8e4f7c02e960b084615e40dd83c7196e26fa131c1f304cd09462d680a8835f077c0d7866d086a35d4565947515b21df4bfd8ad5258218e43ad988d1456250456688e70a3a4c920d7c0a9035e217c4bf81e915b506be0d78acb03be02a43a881e8835f2b642fc86c3035e07cc0068507299e128c56d84230ab262344a19245261618e431e983f15a907ce0f980a8835f) (ReplayFast.packedGroup 6 0x58346c889330846239c4d18c2f0af20dfc3cc8537196e54141bb4145af36094c55240718056008c0a28ecc804f009c07c81011d95009ec8485dd0a5e1294038990900f65a4c29785dd0bb233cc013833f280e0bc2013c473004e0fb4227433f9e3613520a7cd77081101c6038809782360e3401e407180e2059caf585d92d26003c19f8bd1069e0f1c04b8bdf0a6214bc2cb84a507da3becb6680891df21dec3f997f904663f0c7f98c9920d604340a7838b0072019cbcc8ed2812f0cfc29789e7094a025cb03434f869e00f22aec1b105ee032a29dcea906e611ec29d41a59bae0692043c03d000d020604380810aca11fc40f455984ee03622a8c2510019151e0b5872e8a7f12040b880888583534c1604155a9a605521ead4d307a914cea6998de8a57534c6034529a9a6255201cd4d300710d9ea6983668a4f534c685451ba9a61d12285d4d30a1500eea69803a8a07534c3da4149a9a6052227dd4d32fe50626a69818889e3534c5fc44eda9a629b2275d4d31b5d13a6a698e828167534c05944dba9a63a6226bd4d31e1d1336a69885a8993534c5834331a9a60cc2262d4d318a512f6a698cae8977534c91644b3a9a660da251d4d32db9124ea69934a891f534c4d9448da9a626c223ed4d3132111dea698a9088eb534c5df4471a9a62eca237d4d3171d11a6a698b7488cf534c6124463a9a6333a230d4d319c5116ea698be688a7534c6554451a9a633aa224d4d3169910fea698b1c8867534c5b54431a9a62cba217d4d31329109ea698cfc884b534c5e5441da9a6325a20dd4d318f91056a698c6a8827534c5f44409a9a62de2203d4d317551016a698be08807534c62643fda9a634b21f9d4d317c50fc6a698cde87df534c68a43e7a9a6332a1eed4d318910f6ea698d2a879f534c65343c9a9a633e21c9d4d31a3d0e46a698a9486a3534c5cf42efa9a631a214ad4d317dd0826a698c0c83ab534c5c141d1a9a6305a0ded4d3184106d6a698bda8367534c5b1409987d64e6404c86a307d60d446e181671ede4e24ba5409987d608249cc809902ce5a7c1a58de681330c1c1c68406811f044c0c24071b0b2601a02dc3930079014695d93d30bcd011e1918376806f42ec9a1403588f6037a000c5b90b9a011c508805100b6176c2ec8001006a3d74275901c806b000402d800b2c3a061c0da808f203e3a847598ee51dce601c0b380710a3a183ca2891311dc5000602d9181000202647ae840108a100060c383b900b6587402b8a110a8200d42b0856909d600043ab803d001e037c76d83e1000a53fc14a80e7048600dc0ae9005037900d6b0e8057030e15040d981bd07be00f476d81d5001e0f840028e9b052a090c802803500663ac20d9ca110f7a601a02dc05b198a627438c864a80b7501c7ae864a80a3534c0288bcb008e28442c487e503660f1c02d8dd119e61042023d4d30b76011c0e898bf17d10746a6980470b124b442dc81d131562a942f39799093a4c5c3ac87790ed60f242d882ef17662f6c5f1877d311a1acc1c843c9a9a62f2c5e18bc7172a01745e441d1a9a6011c2c480511796016c00581b308024a3a02dd4d317960f1c1ed83d917022e5400781d880a316c4028404b8aaa344a023c04b0b7215042e681d13156176c2ec83c900b63af4019804680b7067c50b4047b15606c40b3800f000a039c7f88fa31fde3af47848469008e05440da973b0016008c09a840106aa3f6c505805a879302f45ef41d1a80e2f7a025c5b90b9a159c03685db0096074406587cf1d02377473b82f702ee05d4a039237190d0746036800f000a155c2a08e932036100479581b1280e07440cd81c71de9074602b80ef1fe23d647ed803502ae090c80241b183a23d640d88ebc85ef37740cf8d508097155c2b0804b0b260356a8280d4809701b42ed8051001e00142b385570ad215842a085cd0096541480d83c7036716ec2dc85b117922f345d792d10efa1d6c3718d7d1785012e1c68d2f1c923a247408e770486057422f85b101de012c4d4805a80a3534c3cd83cf17ce2f2c2dc8bb3090a16ec5f486e3079201445f1977d128622dc2c485e709be12d421b98a3198a3d74036c06d05ed01461e483cf00aa06cc02883978dd25fe20d9c055081d01461cb83950a1e01440d98cb4879f25743c683c90b2660741fe90ff00d90f26a6985bb17d2176400783c917c60f3c2c9878d007a42e21e7d4d317ce5df40028943128223bc47383cf0c8e4b445ed43cfa9a61df44d989b10a8217349688bdb0d6653c461797d902ba090c60243c9a9a6078c0f2800f0b762fa42dc8bb30dc617642ed897f033a1c7c5f38bdb0c721d746c6837f07922e7c3bc931708f61e6cbb343c9a9a61d7c371877d000a5d3c4a18941248a239c1e48d8d20ce18e4380979f17c50f26a6980050ebe1df42a085cd25a22f6c1e493df0f425e8c5f143c9a9a60e041c189b313621e7c9cf8b8329be00e40c38c051fdd0ede7748f4512d20eda078c77501e10f0600f8672877f59fc0c28119145d0e860b283a0816b1f341cc878f26ee3d2c05a8ef2877b007c84343ada3261a049d140f1a18610b407843a5a1721efca74802e87431e3c672439f8dae3724381439b910e2d9a1c8c6470b4100b638f84750c52093cb2f8b25005a57721c7c3d900f50dee03d82ef17910486c3e812086e3))))) (q (q (q (ReplayFast.packedGroup 6 0x5360a685a7089105761e6815d00a207b2088ca1902220dcc33f824f1ed905763af84bd02ba0f1c1bf811a82bb1904a5740ef8d6a1dfc32086d50faa087449a893301de23ec43c88e72dee5bcc4d196f5009208dc22e815d05da21ec4b34069886619043be823300d210fc11d84312e9e28ac4a18733295e23ec1bf87b92ded08ee034823b087d09ae47d88ef2dee5b4c10c803f85c200fa11dc6410efa1b5c3f1894311f623bcb7b821904760eac52e94df03bd08ee37d8913007e136c7dc42338ebe06ec03d988104660fe421f42338efa45a449f90bb08661904c3c82190eba06cc3af81bb0e520834c4081df087e09841d783c704d64e62034c6410bd610bc23e877d0dae1f14119807b07f23c7c8b493e313320e7c1c482431286250449f845f01de057485d8a6500d25db4188889f05da24e42a197c9083212c4ae742338efa1a1435984db036608340dd807b07f245a449f90bb09464b0a01dc77d0dfa1ad43ad8233047600ec0ee972880770e9c3ce83c7079a00ec0dd820d06360aec5428b5c84771ad43ad89332c1a1f540d6c1ad037508ce7c686410d6a1b5c3be875b114a456447396f72de618844d196f50472117c0ae837f046607745718053073e0f1c1e6801b01de06ecb478a650636255c96e89768467190435a877d1e3e07761fc807a83371df41d582e50d6e1b6c0cd863914ba3c7c48583f7100610fc8608d9515ee06b61e3836283370eac3be82e50d6e1b6c0cd843f25822c54b3d89230c8e2bdc1e38a5d0eaa24320cdc2e51a0e0fdca5092c10365065617282810db614cc2048b1f12461d6c4448f8f16c9060e4ac893f079a05569f891db216102aea6f803115b2119c2d88c1480630a0437e80ab05ca0554018837b03060004002800f191e065432596511cf906569da806c83070dec05582e502af0014007854f024359444b4403182aa00c4090827907f904860aa80ab05021adc090851b02ae19241bd913d084d055e0aa81211232114a090c155015662041bd83fb077a02ac0aa988106f60fec0ab81210002421a0abc6fd06f60fec156825f05ca1adc192878522b60ef478f913b08c618e410c9429259e13c20aac0ab00622ddc1bd84691a0e456c1569881163500c601880ab88060eac2d88c3e80631e54140803101565cfc28d815481570ab41eb8194806345140ab86db05ca00c444986b7055a06546f5893510d623bc1478a5d03061c1c05584df0f2a00c40cd91f9003e307c5b0419b95562cb20cac031155611a20abc7950f9a0e34b0d976714c2032c7004121967a334c2304107856e058a071c07b05c61092028d38d006100d617d840e8063204401a8031178e00c401a914530fa606c0288cd1187a33d421e80c5275e50dc07193d306b6041a071c0e31c0e0daa071cf3b201a24149718e6880a300c401a981b197900c601a914530fa606c018879500a2048407183e70b622caa071c0e3072616c45b34121912e0f72071c2c1018a1e1c21e8f7f1192086409b827e80a300d41f985b1023d00c601a914530fa606c3e6812100a22e345ee8bb117762ea43738485012e10f45cd8031116623dc25c84b50c3a137c225841f0f2a34ba018c8030b6200c2028d81b228a00d40718cc9186e32241fa817b02ae3fa405e81dd032a4224c688f79001e014432541958c724b049ba8cc681c7606cc3e9145006a048424281951156311c4f08c3b13ca05ec36f89d10f0e145419c843d1efe60bc235823b11ba236c4708805116e231c5fb8937097215242a688a1017a038c0a8813705da09b43254195b03661f48a28035018a055c58b8c8d13a218e419e937516dd055e1fa817b1e6a4b8c7f4412187e60f9c1f883dd07260f3c2428807257260ba083c693127a324c6688bc7187a32f41ae8cf4818f324c1888c64812f0f343b1831105a50146090818730fa5a4c09082e1303628042748051313a25ec7154051823e2cac1d58b4913d22c6201ac10730fa006408f815700a2178c01a98aa80a34eb4083800f000a047c04b981b30fa00640289145018e0ba4c54819b1fd20afc78440c791562e1c5c58b891342031c5c24097820e025c08f4157835a055a01ad87d003206542f38035035b0d6c0c34035b0fa00640ca85e701f2041c0d6800f06ce08cc174830d1b0661f43e681e30f2a4ebc77996cd006a0b7a174d14530fa5a4c1a781108467046c0ec803c835b041c03d4195820e61f400c85db02ae06b4c3e91452cd203f424e85db0f9a047c24f849712361a8c0368cb7078a08cc01c81950b624c045da42339fe23e8c7e68fed1fd6151453b41ad8bb6041c005811f034206b47e64157b0fa00640838157030e179c08f8dd1313a0ee49c796be82af61f408391452d2633cc0c387952d66047c20883b914f1041ec3e80193036014408381d70c96061cc3e98830f2a45141998708820f61f400c835b286e176c3ca981b00a2015c8a287cd030e003c5ef800501960b7c2928741005600a40838457089e10041ba8c1131a208cc6c18e4d1b6e40441d5815705d24ffa227d01b02365b0418f435b8f2a4514c3e96b306460d6c9d64367b03661f48a28121089e0d9c08f800505ca16c45c0444f91562e1c5c58b8913422e14063807a86cf0d9c00243ed8b6615421c5d0c103010cfe2ac92e3078901d61a9807484a706ec2048b1f09f6) (q (ReplayFast.packedGroup 6 0x1cf20d6c5b1030104465f682950b5a2faa077c94d1b41025e04b85f281bb62ac036953310c102a604b86650be5026604b85f30dc2061c6fc4097815207740d6809701322dcc5bb80dd07d6044400540dd81ba025e0d68099081202a4021830701de5f34598821507561b9c5a7821d16da025c0bf81ba843b02a4183839701dd0856bd380ef813206b40be40dd813206b45b981dd037603bc06e81ad01321024021960d1266239c0ee8b770eb615046f48455015103be0d680990812010c0dd960d1266239c18881dd16ee1d6c2a08de901521f2407786db0a862db4129845516c903be04c81ad09f606ec20481dd16ee1d6c054828107565cf45b680ef15c9077604c81ad12fe05f60a7800c8133010c0ee85410132010c10a8183037605f40544215808608540dd807b07f20dbc224421582fe02a20bec3eb065e527204cc0a902fe02643c2804302fa0eac1fb86e522ce24fc85d80a9035a06ec1f49395078e132400c8327060e066e08d80070819065602181bb07d213a400c84c882ff0fac1b14099801a01ec04c817f046e11a20bfc785008605f41d583f70dca459c4a088e7015205fc0dd8a4f07d20064193417f841a0cac06181b30b5a2d1204cc785008605f41d583f70dca459c49f80a902fe25640dd8099138d05fe03d8785008605f41d583f70dca459c49f90bb0152128c03d826530664b0c1e381bb01320f8a0bec0a905e605f40bf973d01ca10ccbdb8219140a61e421886390c6905fe02180a902fa0bcc0c1982d037505f60ee804281cb0c9c034c06908d102a602180e5032a02a40be81811a0e5e9c1d5417d808603940ca80a90ea20852054c19501ca1734021818104c2066c23e842f064e136c054821d086212142db8d811202238c0be817f0bda17ba10ed77912861b5c96781b300f644f44f8897f08d1066e0c0819b00860f440d68dec8337065402187850dae1af41e882610f921f8c9468943127e1c9439490bb11fe0ed42d480a8832b06b4072819516e6150464c87510b950656072897f035a2b7429980e50b9a2ddc0ca83ab03365bfc2048b770eb637c449988e70a8237a44d187a30af20dfc7b896970a5a54148d1419b88122ddc3ad8df11266239c49a88fb0a8237a437e899b132e62bc5b689a30f4643cc36a8ae52dee16042bf8239043a0bacb6240e5835a08cc006825101ca08ec0d1824508d20c9c0348f71033508ee0d68279081203941939779128623ec89f9245085e11f43ce8245008608ec0d9913504fe06ec21994391ee208641d583f7120d08ee021824504f206b420480e5064e08ec14783f7075658b421982b3061e1f5c22442b3ac5a10cc3c78399035a1024bbc894311f626e410c88b90c723d2a147d779127e42ec4a188fb227e530c0dd94390432241c1d5962d12e214a213cc23b008609140d68279046509fe3c38a8722fa1bfc0dd427987a237c44968a0900f508ee00683ed008609141308729047606b420480e5064e1b5c23e879d2ef210bc0d99135037624fc85d827909b61f24392894311fe16a42244279876a0f1c390423b81ca154419384db00861f24392824504c206b420486d72ef2250c47f8449090a07d421840e58aa2112402180e5035a1544204913d00f508de2d68b4a81cb003402180e507a207ca072c0e50a2a1122072c50b078e06b429580e5008504f63ae863d0c19039603d800d002211a42be9399026604c41f185411bd20fe43f38941118e239c2a48437027a1afc072820705ba062c07c92b3105d04f60d9911b027a0ca42194233801a09442044215af4e0eac1fb8431300224fc8c390bb042a02a20d6c1ad0b9a1504bae41ed87d606020afc6b5067502062cc981d01020e8a021c15f001a004c2cc80130086324205dd28925ea04f2009c43f16361d6c0f68b1904662c340889871126a24b447d90a5002617cc95797b101762c7a009c43f03da2c6458d875b02be0034119811130e224b48528b0d00861624c46851d163e4d1c4b587930b76636c1a48012846708cc2f9815f06c20032119c1ed163208cc58f86d716361df421f86b50eb6057c0069779251a0f1c00c81bb063632749678b148467057cc0d800c83db057c006823303da2c7a119c1ad02bf057c21f41ed92fe2c6c3be8751161a5d3c4a1894111ce49145888485087e25fc58d875b0a0e5e9c1d581ed15925a7c18384552d9a1c7c58a84230c7210aa0f6c43f0f861af412f98412de22c54bfd8b16835b0144006415d81720222088c0190359017601d8b6c80330cb42858019079a044458b9145097a1b4402e8b0d162216b435284f3259e470c4568b1480bb0cb42858019079a044458b9145097a1df43af815f0d4a05742f992af1282017447384551629057602e92d11629006621f8311022210cc196850b00321024b9e83ab2ede24fc85d8ee1094601ea00cd73d087e1124028800d075600643b9807b030e10c425183f5018a3c1427192bb1fc500663e4873300321e042be85151e9e06cc0a6c775086a184c3b6853482230cb428583c70c2a19040ae8069097a05341bf8335066e04443e682f30566272c4a441118c2a0cb41d581112a0a10fc03d818707ea128c7aa414d865a18540ae8069097a10fc18887c90efe17ac285875f260a5bd410c891f123a454448a83ab087e17ac3ca85130f9a0534359890f0365) (ReplayFast.packedGroup 6 0x2dbc50393af00b300b43e6800f0d261bdc43381d7301e2ca408189ae80af192cacd81d6809745141ff889302c621a43c486f701d6012c2c68a071c0e33546218d09198610f40628f2f028e0fd464d404b8f1242e201ac35308d100b6a1b802d009600d400780572b1235c202bd693001e153c02c404b801e0ffc01a80570096065a02ccf0d00f5012e1b9824b1ae205ac025405787fe0dcc1258ea9001e0d5c01a8057024e01644938c9106f6262c8e640598a8e0c0202bc00f06ae01ec007980f2229012e6b8872f09cd00d600781630a9e012c1ab402d801e00d4016854f02c500d61ff800f05c2015c02c813f1d22421c038858b006a0c140d583df2d66055c5cd966d0f3604b47a440718b1e01660078d7080af003c1528d70805b003c0168163009700244b4402d801e0d5c0b14027804e092400780ad02de163495981e7269e03cc07c828f009607ec40b805704da00b41a9800d00f60c7c1d5812f0dd25a7c0f981ef04660fec142402d902e00b48438f451f8607245fd402d8e3e04bc01686272b09015e01385570ab605bc12492b303ce03cc05680f901b604fc13680571d223ba48359087212e42447a280cb0066090c22e82bf02563e52025c249004e05bc0f380f3256604fc02580590ab61354c478b2b1ff2330a02cc04b049202b40078027269e05bc0f380f3051e1634136813f01f24acc1b9810900b20c8407c879b008e449409d822900e25614813853d00ee44c46d28f6682130dcc2a0812f0f2e561431494a91d4a06ac8418fbb1dbe3e24844814b021200cc5f8404b849202b40078027269e05bc0f380f30b1a56cc07c92b30aae15542a9835300f62f7c508804b1d2e3c84a338e7f1eb50a3ebc094f5228a132a144d0af232a0f6a013c027012e1f3c147876b05110a3e124876e804f092432982490ede009c3b587cf05130e8478e4027830e009a140d0871e8a07247e14027849205bc0f380f9004e306a124c2490bb2061c2c48027056a025a124c589001e537c0f285d9015a009c3d3828104920dccc878525239e32c418f4249849206ea140d4df03ca0c8c6ed80270bb23c9a056c28103ca10040288087000e0e74056853f0b2211e40138f4329be4ca4a4985f505110a06c8583990ede05bc9c483950f360e3401e91a11066173c079807b063e0da41b28bdf26ce2844702427f81a612ea137c2af0a1509a60c4841284b32ddc67f83fc845f01b473e40fb80220b3c07d417f87a2312a07dc42500a21d4407d8bc9179a1df4283875b043a05fc2f385790b2a5e7c7a3988c82ff141c0bf800f2d9a5fe20bfc17f001e5fe20bfc21d0a0e1bbc37493d32262087cc4740fb8a0e1b0c5e4817f01f608742e5931b1d221794c4784dd1f7a4f4a07dc5070d862764bd582592db203ec2b7822f0b36179a117c00f13b105fe6ba8bb5179a1df4283821d0b964abc2f2894111ce05fc31c826e82ff268c2bc85de82db4e441ef80cf0339047668191a704d1011608d8087081900ae0b6800a803b051c20393770312104c1cc811b078e163423a8785003a1d043a7830f02a60e8431c83730056500c237402b84324ddc2c6847500220fcc0c48413045e101445c915912825de200ed377073216343c793fd260e0594b5d811d2d2600ac0148023003a0d443bc898d068a05fc54f8481008a1a5c34f86ab14ce463c17d8c1905b500760c4841326ee0e6408d858d260e5aec08e816527fa11d43c283c70f1e00441f4846f045e089413f81b5003a27bc01a82fb011203cc190427f8bf231fc7a54189831201440b14189831201ea13cc03900f5099e21e840484a71e34c0e423b859e2f0a10fc00100f5042e10a841308ea1e14246848f043a1b64085832d04760decc468943128223bc4738253258206d43598647043d094e10a823b06f611d410e8413311a250c49f91871282239c477810b065a1e14246848f0db218e412981b50d66087e9ef8c2f2fb216042bf81eb043d094e03d820d084a07547c38a5d096508ee10a841308ea08dc11d821c821708dc10a841308ea0874085823ba55e250c47d8663080a28acc14863904574b040da410b86a211d43c287c5091e0dec3af988d1286250492288fb11de239cbd88405045606d435986470d224f7c08597d9117617fc23285810a2e139411e8d6684570d443af87752582430c36484352756115499286390cb233040ea96a3085a1d343a3898f14ba08ac2374215846e087436c98c104f208ec12997790f0a250c4a0893f11ce200c331837b04ce085435a960b078e23bc9228b970c8e1a444f8968f127622ec2118b7b03ee137c170983884cf1d6c35a845504cd094e35a8b9304a6198c2f842538ec60e3c946423b84f2630411b821d04fe08ec49690a5192a5df41bd423b80f61ad411d8785255e16c45e19289078e20a4129423b84762ee213fc27931821ad495f820d04ce0dea11dc07b0ec24a2430883d3047509e613c82cf176909e6c60821d255e250c47d8279258218e4167849084f3630410e92af127e200c4a188fb046e09e45eb8a2b0c722f642cc807b13aa52cc5cb4279b0524a2403d83d313aa2c5cc408b9884a732541bd423b9742537c5bf423782c60adc071421d80f611c42d88bae83bb164c0ee421593aa01ea0eec4d90f7a077403d818700ce37720eec37b09b21b5c35a807b059e))) (q (ReplayFast.packedGroup 6 0x1c61b18f71078e140c972405f807e162401f83f3083625fc5b7879b07920c9c00085e302ee06bcc6d803d001e07940f191cd1fe6061cb3f83bf27920c8ca6f900b013e0dd46a5821100be11ec25683dc80df162401fc3f1007e0f74037821900fa0f6c3c286e507e60fec8b38943227e020c03883e7018a42dc16383cf04ba45da038c327007e0f7403e83db0dca0fc41f9878507f6459c49f90bb128649140388f130126106cc4083cf219a05d47708091037a1ca41f1820d03ee0fbc1e483590d06180c21198888127020c193803f07ba01f41ed83f107e61e141fd806f065a2a8c1e794df04f653fc0de832d064e0f240bb8fa51f9e07f41f74083864e00fc1ee807d07b61b941f883f30f0a0fec8b3893f230e250c89f886b248a25040388f130f8a01bc10c8477072205cc0fc83cf29be051cc4081bd29fe124c5b7841b04be1d7c89d82c7018a03041f383c92d66145496b84871f4a1a2c1f784f3122e07f49cf8291062a0c4c815864d0ff602c203ec0511e2601c603883c880df01bc1ed805107e202d42938b6f0bc2106c01f83dd07921d7c1f8878100a23c4c3ca807d06460f3c11883f280fb14543c0837d06ea04dc1bf854b119623e2037c3f10f0a00fc1ee80930c2a0c9c04e841b07e62a8c9cd83fb079e250ca6f891100de49140de8b6f0e725d241f783bd007e0f7419380a329be24440a0807d06e60e5436496b32d5501f6b4993b5010601f430f40a392220c8ca6f87cf04f645dc34d86a32d5601fc1ca8ef901460dccb498c6d001e0af204ec3270126185401f83dd0dca0fc43c283f331024e6c1e7894302ea437c71e924511f606f439489c7041a50e40fb83ef09e22dbc2ff813d30ba18043588f1307ce108ca5d409387261e64bb383930f3201bc1e7803f07ba0fc43c2841b15460c9a037c03f07ba0fcc1fd832310de0dd41be90ab08025a4c0c78326807f0fc41f9806f07b6024c20d83c906e20f3c4c190b529be473c1c983c7037a05ccb3f814716de3e941f784f103fa1aecba489d111d623cc1f388d7118221b437d92d72e9a1a3c10c803f051901be04992c521d60144037409381260f6c4e792c521d601441978353064d024e1f88f7107261e1cc4083cf071a0fcc1fc850322ce24fc85d811b01230c9c1f590cd037901d62d783c880e316bc193406f803e0c9a02ac00f00aa004c3218aa480ab003c03782a500aa01d4038963b06c60c1c17e90ab0016135c27681d70a9e09fcb32809280eb14342f3405580aa158c0a1806e80ab01c402a800f1cfa01ea038c06f2c76003c2058363060e015417e81bb075643fc00581a30292524cb36802b07f601ea037c30b001e2044037818b0bce046c286883280df015404b800f08160c24185853f00de1c5c85f4059a76a075a025c11b0026103a01ac51f184500b638f87bf05910086079973101a1004e01083e10026012c016814706a608ca010c013009600b40108353006a2c7a01bc64b259239f201ac02d00420d4c01a801301d500d6009805900960bcc1f5830716e610241d5887703b50086025802d07fe4a3c2e2401380b2003c01080350086004c81382f30546034c0c381908027004c02580710059004e01a8021005a0d4c009403580b20ffc00782e1078e0f7c1f0803500aa027417e821b07561b941fd9393128624fc435913f10060e2c23481df0efa097c89d9293058a4d6410c81b3017a10c41b986bf03ae1bb408c80a7191500d61f083df00b200b400782e1078e051c1a9807503c200d41fd83ab006e1b5c26d804913060392024c7632c164a343c1898316d100de5b7832715ae1df43af89830d7a5f0c9464035806a2dbc1938ad72ea24ef201ad82b0dae136c4a188ef0e0e137c2704021805a00d43ce83530efa01641fc83a700960ffc00782e1078e418c8048275277a23bc49f90bb012200dc37e86d7015a008402b81d7210a05cc3cf83b30d0a22ea010c6fd20c6056473382e1060603d482086b1009208e438387052da603b4235863904460084409813f10021724a148764806f0f1c170800f07f2402404893bd127e200c73380370e5202bc44587d502e61ac40eb80f581fe1372057c32705fa5362048c3f904ea44fc13290d70372403a01bd3bd127e42ec3be83c706be59bc1d7868904c2582c193830705fa0a5201ac02d01f200d402c83f907fe418c007900902b203e401682a1012200dc0e78327015e0c4418b81ff20620a740ef40af878e0fe413a88ef05c2208436b83b1127e05cc85d8e7d03ae0ebc07a86850e0e1c1426f86390126054cab893fd059a32c201bc091001e0ffc15080f900b20fe478981d130560fac49f800d006e1052048c00f07fe0a841e3805907f209d4731900920c644f407c804b05c209840578451039e074c04840af84c20fe413a886b2eda0bfc9498bf70dae251c081409190d61f141e3838710fe485c19386d70d6e5aa404880ae82070a2453383ee81f303e402c83f9078e060c4458175020607b4156410380b20f1c1fc888b02ea060c1d380a903b503e602c83f9078e35e449f815481d7012c11940ad85e60fac0ca83aa80ef0f6c7db8b7280b301641bd8107003901c633285c480b300b43ce82aa809700b4025879d06a6047c408938d108247b49d7800f005a012c3ce835300ae0164006404ba71a204402580b506f6) (q (ReplayFast.packedGroup 6 0x14f2076c6fd060503ae3d7802481cb5fe401240d3af4e0092067d7b7004903364088024818f269c01240c5ae460092060d281004902ee287802481735a7c01240b794760092059c6fd287902c64788024815f195401240ad8cbe0092053c6ef0049028e376802481431ba4012409d8d8a009204dc6c30049024e35f80248123141c012408b89ea0092044c6fd0cf5021627e802481071c6c012407d8e3e009203bc75b0ec60ab203ac81100e74e340a3805100e60eac03a950b078101d69c680730756051c02887950fe21f3c1a9801f0ef21402039c0b529be5d0402880250f2a1fc400f807300265a1a039c00505ca060200dc283003501c63f08e3480df0f7c067406780aa5e7a01fc25b0a7d00be1e88178804b009403b802f007e0144030c5ad0b620032012c02f007e16c40128061005e00fc037807107564e4c4a1893f116e200c2d6800d00ce01ccc4094df278101ce1e3809709d202cc2c487bd07c6076414f8d9280e30f1c030802f216a010c0c3809709d20fe40bd8dcb0f7901be01f8b5f0ec2057c03087e11bda1f54c4094df125a06ec56b90a522b6474c1cd406780c200bc26f84f326aa2caa030c02f059e00fa017c02f0a3a00fc0308cfb00ce324c46a98a709b225f4a6f8b6f19e231943ac8c130efa0f5c6f88935125a4914852939f2e925d3c31c979c80cf00fc03387bd169216cc67380011d21019e67d803f00e23192030cb49007e0144037402f807e33440178b493102324c1e98067016a033402889cf16de144c67381370f0215f40308933118e152a033c02f169200fcc408c9307a633ec5e38067146501be2d98ce6805f00fc632802f29be304c1eb806f19f6018449690a5178e4e4c8e98c3d130633d2037c06f00a22aac5a4402f80de3194668803f19260f340398061125a43740178c3d12520fd45e3402f80a2339c01f8c650ec62dbc1e680611266239c92b86390afa50d467a80bb005d01ce01f8c6519260f340638cd100de2dbc3c0876319f659c41fc8bc680df319401f80b519f601bc6498071949e2f1a037c03f12fe339ca6f83ec80c300fc944802f99e200960178025218608143b68f20804b00bc03a806f21864b0412a8435004a218c29b85990b3636c42ea8072804b4b04037807500c2430c12a820f004a00bc21a8537090201c4aea807d2cfe170c786407d8aa200fa038c03f094a3d4cc4e855080c3122c03a90c32582095403089710de601c2030c06f00c24b3c245802f00ea430c96082550d921dd41028083010a19e43798a8d09d2025c0c3807d00ce018c63d888f052e2134a21819280c71d343a780628107430c10292cf2582095421a86c91b3e13dc42680b72e3d0186245802f21864b0412a84350d924afc7f381f5040a01842cf9015109a1d342908273016e234c214808329be061a030c08909ee02e4b8f402fa1864b0412a802f00c207d412680a10299020e25f84c72c121082030c02f2582430c12a80610cf21bcc2458075010601c203ec743052e002a038c03f042e1f3c03e8070810700bc96090c304aa0184126808902d60532031cddd0ead01860178075086a4b0486186c9010a11fc32c971f12e20a9c14c813522060454031402fa58200bc03084810299018e1e184e900150186861802f040a4b0412a84350eea01843b6853502d605740314061a582430c12a80830cf200bc102806f00ea10d43ba80610122147c0458623026a209c28884e9012e10a4253801f054e394a030d2c121860954030402f80de020c03a90c325820954a7f802f012619e43cc89d704c5024e86192c104aa01d4291402fa1864b0412a8075010601bc29190c32582095421a8679012600bc0b58a5a8127430c9608255041e009421a80f100e65f2c28490ee810701bc96092bf289601d43ba80830752022c3c780918226259409187cd012e17040338dd68117430c1028435106e404c214408380ea00fc041808b092606041eb81e0811700fc04581ad1825022e0418075007e022c63285b103c1022e01f86bd0106430c960825500ea083c01494ff1c824afc092806f03ee1dd43b1808b01220dfc43e83428123512c31c80930b8242bc01f87630d7a43048219091126a24b430d861911f64294946809119c1024e3e787950402292a045c03f0ec64afc03a806f258218e404588f7127e4ba452a809119c2474c66c4091807e0244666869d1991024687992af1a41022e3b194fc81074afc03a806f258218e401f807d01062c5c62a8c8d1802322487987630935020e95f812500ea01bc9608639218607dc01f87c301061af4130808b18c6319463a8c5f0bd61b7c87984852365022e35e8125218607dc3b183111ea1020e01f8bf5183a302c607876306220d048fe90f280fb39bc1e683d117e901d686182072582095421a86c900ea3c8429b874d0a421464240851f234e12ac07e809b014202246d8859b2212144203ad0c3040e4b0412a8775026204cc28f808b063901c6813800a80df01bc2a090c3258210d4038858d1b62185473584431ab639da038c4350eea4c5a037c79b0f7a147421a87751e421ea498b405f80ae25a201fc327007e01d4789403f807e017c26c805f063625fc5b783c9007e0f3cc3e838d07b60fcc3be83f902f601c41ee86e50e5a4b9446c83c707ce16e403785e3239a177c0f181990695) (ReplayFast.packedGroup 6 0x560c4807b003a62fc00a401d846e005400e805b042a01ec000807912ba164c5114079802a007402d807b0b6208dc10a800100f216241bd80830c8e06745ca950507b23d3429b4083802a007402d8215046e4b4411d405b810601ec00a8237259e2f0c3b0805b0c224a241e9809480b724d492280150ec208dc279801d0d6a25141bd85990442016c1d2401d803a08da04acba329be2e02041c2cf002900960a3801e803b009400ac269003a116c3be80950fc6020c20381b9018602fc02a8015015b18e403e4015815a075404184071286491400a939f015d030e05f8091046d02fe04184071286491400a801d08b6537cc4081d506a23e64057d8a7036902b609c8083927e42ec4a188ef04d2007422d877d074e03ec2128083015a11bc2758ee1152e230c39a830f078e0d4446c86cd043a06d4057820d03a902be00a801d14ba0eb408f40ad81c6020c4a088e7128623bc47d8095002a1e6c134801d08b61df43e280ad080a047c2f596f704325d9c1a8875f068e144c10f94ea815b025400a973d011a1adc0ea408381f60e9c49f90bb002a1e6c13480af010611bc2758ee125860c3c1a8851d13fe0d346ee4083815e015407d83a7127e42ec4a188fb002a1e6c00e845b04d2029c05681af06a23dc41c691252ece10140a18219044a5d3445c81b50c72024c0968082815b250c47d80ad04d102be4a188fb04d20994130846f03aa02b6b9e80cf080a086445c863901d5025600a82690dca1b8c36e846f043a467c2024015802a05cc13480950dca11bc8e78278812b030c10e8475021a099c061821d08ea043421d84370312007422d80e1021615fc2c08579084a121413492af0a2a172c06485cd1282239c4a188b7002a05cc3be87c5091e12343cc80fd2146065c0a0846f043202bc05681b50bd21d74c208c2f122e0754087813d017e200440688bf09de12dc04a87f7062e0c4c20396d706a102fe06d80bf15ce035c5d3901702c20a2a09ec269003a116c3be8243307604e6a6f8406821b0624061847501c215e4134821d255e109424285cb0192250c45b914281fb062408580a10f3211d428a8269043a4abc4a088c7128622dc00a801d08b61df4247848d0c7250d4317846f086e4c6c9b9854d02aa02fc0868139036a20f432791bc81c309a4061821d08ea4abc212894111ce06246f78437087a1014085879904d2007422d877d028218e405787a10eba06d2064c26908ea030c10e92af1282239c463801d08b606240b1857d084a37bc2da8437080a042c3cc813d028209040da40c3895e11d4134801d08b61df4247848d019206d43ae87e31286250447788c711ce0384a78864701861acc2c0857f0f465f6445d81eb30b503862128475003a116c0c480a302c617149fb843701f9032600a847504d2007422d877d03124b3c9608435084a1f8c0b185c50c7225042be88c711ce37bc8da8723021a27d441c885d2bea422a00ac475003a116c0d58943128224fc89f88fb11de461c0d6842525ae121c34786830d0e1a2c2428489043a00543ae81b5185610d408a401584d21f1400e845b0efa101c2128515068e087447388c7091e123448b8319062e1ffc3fd87fd002a2214411883d113e06f430a8799039218e4a1a95a308de13ac10c82c3058e038406441c98f461e844fa8440837b109428a8269003a116c3be8405037a1e8c96c91e9070906f6202801d0392116a0d7c31106620ed20d6d4df035606b4202894311f611d400e845b03aa06bc0de81c98c7218f411541bd84d243cc490821d086e031a0dcd88106a106be20288ef11f6007422d97b1023e1adc10e8a5d08de1bec13541adb10206ac00e845b08ea25041a8875f04d2260c23786e511ce1df403d81af06fe1e946c6858129be5acc0d641af80f6007422d847512820d443af8269130611bc37287990646239c3be8375045a06bc3d28d8d0b02537c0d6c35104d21b9400e845b0f8a123c0ea83d51f4a06d432781ac835f0d44134898308de1b9400e845b0f8a123c1c0838329be07541ea81ad1f4a06d20d6c25f128621ac922893f0bd21aec0fe939f2166240cc23864d082e359a0d5c269003a116c3be81ab080e474c3f184050dca260c23741ab835e06ac134801d08b61df4ba3846f074e474c0d684052e7a13b20d7c31106a206b6134801d08b61df4ba3846f23a63dc420241ab84d2007422d877d035623845fb83b50d121f8a0d5c26908ea007422d877d0fc61a1c96b842481f70e9c13c40a380aa028c07240738dfa01ca012c0fb004905b60b68024833b1bf40ee411d823a009201ac0350049066617a8024828b05140124197865200920caca270049064e3f4802480df01bc01241918dfa0b22074c0e90049063e37e820a83175f3c0124011802200920adc15b004905e60ce802482df17dc012416b850e0092033c0670049057e32d802482bb2b7c012415990ae009202ac0550049055ec25802482ab3ebc01241538dfa18920a5c6fd1ea50506b028024827b5fec012413b8dfa278a09bc699004904cec5680248263340c012412f9bee0092096c505004904aebc88024824f0be4012412598660092091c6350049047e37e84cc822b35d40124109954a0092083d7770049040e37e8c8e81ff1bf459340fd9ed6009207cc661004903d661180248083010401240f18dfa)))) (q (q (ReplayFast.packedGroup 6 0x2c6b3185db00465afc057d89d0153284400a80cb0c9501de03b87d4812b0a0400a406d80e6061c00c8095015201442e1406b80da01acc5540a980a20f9204ac073030e00642e681c10b85020e0e080028043061c00c401b878a1a6c35182771b39006604a8e910196006400d89cb1835006e7f9801b00290066843801900a202047f980150106008400d40838106005204acff3002a421c0e28fc28107010c1fc96e68043473c01040818a9e0052025d881012d00660408e910032012c6dd408181023a4404b87bd0005020602580150ada012c00c8e910196272c3b3800d22ee473c41f8081025235ac493404b810642ac0418019269e468451f800f004e100402588d505a21d043ba816b011200b2041c01902c23a44001877901061d1c28e8ce48107000c3bc80191d222ef43de804a80333a440418019002a0bc408d80f32f09020e00c8083002a009c17881a91396306c687809681071f3c00a9177239e1a6c35180191b3a0bc2025c04b01063e040254083802a006cc878ff280ff059497c93b525c6046472d96510ab602040c68165276a156c00b807f217e16342c4813f314e055ca8a813681031a8c35680d90252134a03dd0ff300e103a03cc379081d012636b86b50091008e1f5802280bb252c6a340398152000a011c3e1000500667278014800f027c97180b101a1000e0c380030032008c003801500ba272c01c405d80323a4201cc8532a0a3c3200cc0230006001c01c8051009e13cc00c8f1b0bce14bc69c4019800e000c00a80191a7100e601180390006001c00a805d2a0a01e43e6806a80f300540358353002a1d0c3a68d5f009e16342b984cf1aad017600380031a71008e00198ab000d006e84381c71e89000e00d80f3000e000caf581a90e76272c0d840038036000c12485df09e6501cb9d80230006001c0f181351835006e00d805d004e002a02ec07b00f2000c02e85df000e1b042ae407b97be005203cc0152a0a2f7a02ec07b00ba000c003800f269e01e4c848f6f02ce04d40808029094a10d4a3382130562068a03cc53905261dd403c91a1269e003c040809b032901ee02e8003000e1cfc3a687471b1e01ec007934f23420a4c21a8c1b093a12840ca80818112360a03dc7470e9a1cfc6c78003000e177c1498079893a306a02ec007007a046c013801517be001c01e963301a9000e003805d000200e48138079002a003c2ed800317be149401180292a0a360c028804f03c607942ec803d1e7a11ec06f83ba8007001c02e803900a2013c813807903c6079400785db0bb200f400a956109a2000ca82855d1b060a6c66e8f1b08f60b5a001c4d104da000c6cb8ddd1cce07146dc4003899e12bc17b8a1701ce0aa40cf8fa31fda3f447ed8ff1047e000a02ec039000e007c0088007007a007c01387bf23424d3c02e876919750176013878b217100e6005801b800e142c00d803900ba01ec03cc0550bb600040ad40398a16001c00d8079031600e403dc011003d00e61e380070072005203cc007078e005403c80398072069203cc00700360334027c5c70002172a00dc007002a006c1e38e211c56297c4e580188037006c26280070b5e013a00dc0510036017600380391fe5013e0278fb305dd013e1ec83cb083900e600a817502ee00e41ec8c508037001c01e83c70bb600040f181e50492003c002901b2a0a04d4014802303422b4c7d18fdb1fe205442e58f3d08f657e47ea801b1fa10066a828860800f005402181bb0622001c008804f00ba1d8c1e6801900f207a200ccb4b00322d3a03cc043037601741e6804f000e025c00a858900f20eac89e80a302122cc40e681ca80f3001c069405d809e061c0038011008606ec1888015094611a4204805507f21df471e83ab1fca372c02e800d03360664813405d88121df400a84a3062238f41d585cd1952171c52681de809f001c066401987f211b2003c0810376010c04b8015030e001c02784a3089211a400c913d0812014400691a1012a01ec2df84310296138c7ee404f8376010c04b801510ee0eac027800d149e16b4bc08b4e809f06ec0038043002a025c0288a4f0f360f346f5893310f221ec49690dd11ce24d447788fb10ee0eac35a8763062209645a7899b26f20974344851d23b20174699804f0b722cc2003c097008606ec0408083000e0f3400a800d10ee0eac8758078810702d404b804303760204003800d012a01e42e3850b12ba0934c84400780a2001c12940818106025c057878d010102be041804303760c4404b8015015e16ec2dc80bf0756030c20484fb04b2265c4cd96e716621d8c027817f16da5cf456e40c380860c441fc8183094611a400c83b0817f0c4443b84a309821022057c0832f66025a041c00d0376010c04b8015010602545278877075616b48d68b4e812b0054021818709463fca041c187001a010c0dd8311012e005403d800b0a160f3400c84a308d202d42e384fb09820eac526858d1ba617446de407b801a010c0dd8311012e00541e39027027e01e42df807b094610c42248083116622c48c390bb1212211c1da83ab0d0a43ac0a697eb031e2d82041c48509c61b649aa8f750e3a0eaa03dc7cd1bd621dc49a83ab116e261c37c85ad017a2c8c36c898909063dd203cc015029e0c4452784a30761016e1b982cd0c9500761d582e503bd) (q (ReplayFast.packedGroup 6 0xde3a38ea914fd00d60048eac80630d5c00a402f801654cc7ae8010805700ac005400d801a002c8e78cf30226061404f80ae801b002c8e794df001a00aeb29989c801b051c13b800b1306473c006804105aa0b64b5e80f701e22f3a006c00b001a004400587cf13966272008c01500ea07c4027805c801b0da4207400b801a002c01584688017003401b8409089200443e2802f03be002c3be803908621b8c242803b0b8e604c00c8943128224fc0b9967f11ce461c2d580310a261c9c04d9325036661041d580f5006a046411a85790b16163c3d08127026618e407481368077003422480390862121401b84090efa1e7400a87c5005e077c005803b2f52250c49f88b7230e00c402183ab26aa610426f81b30b1205e42f34031801a11242188485006e1ccc2e5803125ad010e0068449007210c43ce803b006e0034204877d090a5ea44a192450022003401b8409005e077c005805526b604cc0ae81bb017a024c3f581b309be02b49cf403b8022005400680370812002c1fd83ab00aa04cc0ae80a704ee0b5c8e787f5258e36d403e8093044a12a201cc79d00221f3c017800b007201540638115011602dc1388123088a113421a9710807300dc017800b014617140604011802a003401b8409005e077c00580030022010c04b818708d20984251844900321df401c84310b7244f41e380c5018e1ef49cc95331ede355a01cc3f92f52236449f8735126100de00580cc805f537c011836300050036017800d012e537c2a8403182e60062017c00d005e1f8400580310492028c2e580368063002c01787e101460512006c031001a00540c3802f00860fe40bd8fe8806f002c04885de8063537c006802f002a002c02a8061002206042c480310756456c0dd877906360f7c037860f02da4c5c03e811731a900c600580d2801b00bc0058015006e00344bf8b4b0072000c021808d07f22c8c9de86e30636014c5678023006208345a389c3168900e601b800d001625fca6f8acf005e2d2c3be801509b206ec8608935125a23ec852939b2e9e0eac5918983010a057c5a34037806e537c12840378016004401780150b9a01543f0800300860fe40c38b4b00324ef42e38943127e49146bc8acf138e083409181f72fc22d12017c00b019a00ba018c0a100aa027401194df017204ac0b780f9000605641bc812e805f002c0178b6d01422d3c02a80e500c100be0158b770eb62d3c005805500c2034c0518067012203941d58b310c7204c4b6691a708462d9435c85fd11d65bbc132825f316d00ae0058010803b015c2f3400b805e025c005800d00562604bbc893f1006537c00e8245218262040dd401d805e025c01c94df0056002c006898100d211a42be93df0366260c00e80050eea004c2b8402b805e025c039817d001700ac005802f012e537c01b803b020603fc018811b04ae005427f8c5d00be179a018c02b005e025ca6f83df03760eac00580730f9e00c42048add2cf6070c5b24031805e025c0398015007200aca6f803107be06ec3af803b07fe0f1c170803709b637a41d586db0b9a1f8c1fd849915c6250480490631e3e10bc23e88e7070203ba01dc039005600bc04b94df0062136c1d58073000a066c172801d078e016a01bc039005600bc04b8073001e00140cd83c7006d00ae0178097028e00bc04b90b5078e002c017809729be136c9ad81bb00e600ac2048b7715ba366c4748b64805700bc04b80731bd24d6c36b87e3127e200c03b898300d1002e017809700e600e46f494df09b600ec00583c70056001401b827700921b5c3f1893f100601dca3c8068809300bc04b807329be02d42044037805e025ca6f84db00e60eac01880a9003900ae00a802f012e537c0078323006e00ac19f810300b100ae15c800f00160ffc0178097239e4b24776804d076d002e01d81bb005e025c039801529be002c0a4811b292609bc5a18e39005500ee017804a807300bc0a38096805f00bc01c8147005f018c35a802f29be005401d8049075600c41fd84392eae250c1e3818111de456c52e81bb0abe25ba024c03b005e018c85a83c7009213640dd403b805e00eca6f807315ba018c0dd8b771b36091a01dc4d9005f018c35a80030086020c04c806d169600ec18d8f71075601c40178649159e0f1c05f408d8b720082036c003008600540c3817b1bf1018e031877300e601b4001406380c602343328002811b051c031c40900c6023400a4063881201a43cb800300861de418d8015030e27fc2518062811b11a4bbe894311de01a43be86d729be136c0ef80b1011a0eaa018c03115b102fe1068ae1168902d6001807303762b745bb8d9b034e2d92058d39b07f6250c1d6913f276210c2054c2e500b75d5c56e404d80a2179c2c48097015200140268749002a566c02b9651059636b402d404da30201442f385890152001400a959b00ae027c395804d06f902a617080510152179c092811d081d02a604b801529be01442f382e12b36103c0c082e5075609dca3c80b31c7e3a9c0df8bb680a302a400a805105c2598c2ed840f063e0da4325405180a2175c9bb405180a202a40c380152cc6176c26f967f0122192c08c9417265202c41e390be816306eca6f818101622ddc2048d9b1f4a2d92058d4df09b612643be8469009200c2054c5db016237442ed96630151) (ReplayFast.packedGroup 5 0x2600490bf0d36471c00687cf14ae004420640098022001c005814706a600c40058007028e0d4c00a801112d20024005800707be004413d9177010209f4424801e8023001c0088017080205a4c40803a802f0044003811b07be00940054011b102004401e800a8023003400c80150e1e0a0400794df02360064b0b83b9001a1c3c003934f02c2643c08c91271c1e0dd4c50801500164ecc00b802b236e0442003c00d002200b4003801d03c6092400c96b3005e0ee420080350232449c0a3837531a209b48e680aa806b0074008800d00321c3c04a402f801e01d4c408044803b00442f180110032001c016800d005e02cc00e402f802a25a400a8e5b00fe594471f81bf1d4d001e0168011001a015400c803500460f7c03d8037081e178c003807d2d7e00ba003c1710032005412d803f28be02ec00388b51eba041201bc0110032005400681e30e1e00dc9da8280806f01d401a83df010e078c008801907725acc016800d006e0464893837531a2019a01bc075006a0f7c04380110492019201ac05500ea046c206804503264ca2016c035005a0044006803726be07945ab4037806e005403a87cf03c6021c2af836d050100de4b48014806b00b40088401002a00644b48015080200241ab402fa22a002a016c01100320054006801d0e1e0a0408d80110032003400e824903c60ee4c87930f06ea089c1bc851d088d00ae10485b11811007600a8121081d0046008800d0f9e4e44005801500d601442f3801d19ba3e0a008c00b0002176cb5994df002a002c0f2800f001a01d43e783233102021c0088ef90036004e2ae8bde8023601cb0b990f09860dcc1278f2900f9003603a935b0646473c005801300220004006800f010e601cc878be506ee00dc03c40118026473ca6f935b005a1e6cc6d802f00560042017c02d0f36004c13b935b31b6473c00781e52d7a08941bc8203002609242ef402d8026473c00a935b00ea00bc00781e3049207940439807321e2f94140804706f24b1c3a384f90a7600b2017d1cf29be00540089653008225a2008c00b239e537c3e7802f0082445406580108027473c00981330092041cb0e4013a39e42d400596b30072004c00a814700861e6c09f83bf013e029416a809512d205844ed80352566054c0c84043a6b6473c85a8013028e01ec0248027321e010a024d35b239e42d4009807b00165acc01c94df005e445201cd35b00ea007c02780390b89010e29b935b001600f48d0934f04ee1f3c00f80950032587437d804311d2022424a802c8087026c0ae4041813e002c04791148077007c00540398df61e34009858d03e2029400484cf036d))) (q (ReplayFast.packedGroup 3 0xcc0cf8fd108b22f047ed823d14c9006629282e70ab9005e00a80070006004401380010bb607940f18401001e008c03e8179002e5a4c2928e01005261aa00bc77906e6449423d8eee8027005400381868023008c00a8007030e0372006c00300130054003c00722ee09f4005832329be08bc00587cf00365754009400780123c74c40800700160ef4004988100ea003404390ff0016001c3e78dcd0c95003600494df06e60034008864b01da103a008c055081d00360059881300e537cb0b80071a210026c4094df000e0024b0b98071a22002a004cf5d0f9e032c0059163000f00540a38009002225a4c4080070075) (q (ReplayFast.packedGroup 1 0x4ddc1a94001802600442008027001e008c0f181e50bb600049bb8015000e000c1968017000a00641b98bdf1aa654cc0d88de1142e039c1aa813b174e) (ReplayFast.packedGroup 0 0x5800d06c6000c1ef80010041000e0118009204d000600880270002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39255 : (runProg 6 (evenMask 217) (s39255,get4 s39255 0) p39255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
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
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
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
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h64 h78 h79 h91 h95 h96 h102 h106 h109 h128
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39255 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3327,(R (R Z7452 u64 64) u128 128),(R u1 Z5 1)⟩,⟨Z888,Z4294,Z888,Z888⟩,⟨(R u96 Z1644 96),Z5111,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2584,Z6354,Z2584,Z2584⟩⟩,⟨⟨(R u68 Z170 68),Z3583,(R Z7782 u95 95),(R u68 Z170 68)⟩,⟨Z1076,Z4692,Z1076,Z1076⟩,⟨(R u68 Z1864 68),Z5415,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2723 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3801,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1219 96),(R Z4793 u78 78),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2066,(R Z5837 u109 109),Z2066,Z2066⟩,⟨Z2878,(R (R Z6916 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z621,(R Z4030 u78 78),Z621,Z621⟩,⟨Z1409,(R (R Z4913 u79 79) u109 109),Z1409,Z1409⟩,⟨Z2252,Z6114,Z2252,Z2252⟩,⟨(R u57 Z3002 57),(R Z7134 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3384,(R (R Z7511 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R Z941 u27 27),Z4526,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1706,Z5188,Z1706,Z1706⟩,⟨Z2639,Z6430,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z213 65),Z3635,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1115,Z4722,Z1115,Z1115⟩,⟨(R u102 Z1969 102),Z5573,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u117 Z2744 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3860,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1271 121),(R Z4850 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5865,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z2911 u128 128),Z6980,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u46 Z662 46),(R Z4053 u79 79),(R u46 Z662 46),(R u46 Z662 46)⟩,⟨(R u96 Z1433 96),(R Z4970 u79 79),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2285,Z6178,Z2285,Z2285⟩,⟨(R Z3073 u64 64),Z7186,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3430,(R (R (R Z7604 u64 64) u95 95) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),Z4612,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1788,Z5293,Z1788,Z1788⟩,⟨Z2671,Z6514,Z2671,Z2671⟩⟩,⟨⟨Z295,Z3692,Z295,Z295⟩,⟨Z1146,(R (R Z4749 u78 78) u79 79),Z1146,Z1146⟩,⟨Z2010,(R Z5730 u109 109),Z2010,Z2010⟩,⟨(R u117 Z2781 117),Z6783,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z523,Z3883,Z523,Z523⟩,⟨Z1313,(R Z4875 u78 78),Z1313,Z1313⟩,⟨Z2189,Z5990,Z2189,Z2189⟩,⟨(R u121 Z2934 121),(R Z7028 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z713,Z4154,Z713,Z713⟩,⟨(R Z1497 u95 95),(R (R Z5029 u79 79) u109 109),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2448 u109 109),Z6242,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨(R Z3104 u128 128),(R (R Z7286 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3501,(R (R Z7702 u47 47) u95 95),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),Z4654,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),Z5371,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2699,(R Z6594 u95 95),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z340 4),Z3741,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1182,(R Z4770 u78 78),Z1182,Z1182⟩,⟨Z2036,Z5813,Z2036,Z2036⟩,⟨(R u53 Z2819 53),Z6867,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z3986 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1339,(R Z4891 u78 78),Z1339,Z1339⟩,⟨Z2228,Z6046,Z2228,Z2228⟩,⟨(R u57 Z2951 57),(R Z7079 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z784 u32 32),Z4237,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u96 Z1528 96),(R Z5049 u79 79),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2502 u110 110),Z6298,(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3211,(R (R Z7361 u64 64) u128 128),Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R (R (R Z7460 u64 64) u95 95) u128 128),(R u1 Z11 1)⟩,⟨Z901,Z4303,Z901,Z901⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R Z5140 u109 109),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2602,Z6370,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z174 68),Z3589,(R (R (R Z7796 u64 64) u95 95) u128 128),(R u68 Z174 68)⟩,⟨Z1092,Z4701,Z1092,Z1092⟩,⟨(R u53 Z1891 53),Z5538,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2729 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3826,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1226 96),(R Z4797 u78 78),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u102 Z2071 102),Z5843,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2884 u64 64),(R (R Z6931 u64 64) u128 128),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4035 u78 78),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R Z1418 u27 27),(R (R Z4929 u79 79) u109 109),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u106 Z2269 106),Z6130,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3026 121),(R (R (R Z7144 u64 64) u95 95) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3390,(R (R Z7530 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u91 Z954 91),Z4540,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R Z1738 u38 38) u42 42),Z5192,(R (R Z1738 u38 38) u42 42),(R (R Z1738 u38 38) u42 42)⟩,⟨Z2649,(R Z6458 u95 95),Z2649,Z2649⟩⟩,⟨⟨Z225,Z3644,Z225,Z225⟩,⟨Z1120,(R (R Z4733 u78 78) u79 79),Z1120,Z1120⟩,⟨(R (R u102 Z1974 102) u110 110),Z5583,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u117 Z2749 117),Z6736,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z462 u42 42),Z3866,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u121 Z1279 121),(R Z4854 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2166 106),Z5869,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z2918 57),(R (R Z6991 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z666,(R (R Z4089 u79 79) u109 109),Z666,Z666⟩,⟨Z1450,(R Z4975 u79 79),Z1450,Z1450⟩,⟨(R u46 Z2304 46),Z6194,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R Z3078 u64 64),(R Z7199 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3469,(R (R Z7642 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R Z4628 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1802,Z5308,Z1802,Z1802⟩,⟨Z2678,(R (R Z6532 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z303,Z3721,Z303,Z303⟩,⟨Z1156,(R Z4754 u78 78),Z1156,Z1156⟩,⟨Z2014,Z5743,Z2014,Z2014⟩,⟨(R u117 (R u102 Z2785 102) 117),(R (R Z6792 u64 64) u128 128),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨Z546,Z3930,Z546,Z546⟩,⟨Z1320,(R (R Z4879 u78 78) u109 109),Z1320,Z1320⟩,⟨(R Z2210 u47 47),Z6010,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2938 121),Z7038,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z722,Z4170,Z722,Z722⟩,⟨Z1505,(R (R Z5033 u79 79) u109 109),Z1505,Z1505⟩,⟨(R Z2452 u79 79),Z6256,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7298 u95 95),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3530,(R (R Z7726 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),Z4666,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1836 4),(R Z5395 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2705,(R (R Z6626 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z347 4),Z3763,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1192,(R Z4777 u78 78),Z1192,Z1192⟩,⟨(R Z2052 u38 38),(R Z5820 u109 109),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u117 Z2833 117),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z586 68),(R Z3994 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1375 91),(R Z4895 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2234,Z6062,Z2234,Z2234⟩,⟨(R u121 Z2974 121),(R Z7086 u95 95),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4246,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1535,(R Z5056 u79 79),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6312,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R (R Z7369 u64 64) u95 95) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3357,(R (R Z7478 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z913,Z4394,Z913,Z913⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5166 u109 109),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2610,(R Z6390 u47 47),Z2610,Z2610⟩⟩,⟨⟨(R u1 Z181 1),Z3595,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u1 Z181 1)⟩,⟨Z1101,Z4713,Z1101,Z1101⟩,⟨(R u117 Z1909 117),(R Z5561 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2736 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3830,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R Z4818 u78 78) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2081,Z5855,Z2081,Z2081⟩,⟨Z2898,(R Z6943 u47 47),Z2898,Z2898⟩⟩,⟨⟨Z654,(R Z4041 u78 78),Z654,Z654⟩,⟨(R u91 Z1423 91),(R Z4938 u79 79),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2273,Z6150,Z2273,Z2273⟩,⟨(R u121 Z3036 121),(R (R Z7166 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨Z35,Z3417,(R (R (R Z7538 u64 64) u95 95) u128 128),Z35⟩,⟨Z966,Z4594,Z966,Z966⟩,⟨(R u102 Z1750 102),(R Z5227 u109 109),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2661,(R Z6482 u47 47),Z2661,Z2661⟩⟩,⟨⟨(R Z251 u38 38),Z3680,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨Z1125,(R (R Z4740 u78 78) u79 79),Z1125,Z1125⟩,⟨Z1978,Z5719,Z1978,Z1978⟩,⟨Z2753,(R (R Z6747 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u106 Z476 106),Z3875,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1293,(R Z4858 u78 78),Z1293,Z1293⟩,⟨(R u106 Z2178 106),Z5958,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2926 57),(R (R Z7006 u47 47) u95 95),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u46 Z670 46),(R Z4113 u79 79),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1470,(R Z5008 u79 79),Z1470,Z1470⟩,⟨(R u46 Z2358 46),Z6214,(R u46 Z2358 46),(R u46 Z2358 46)⟩,⟨Z3092,(R (R Z7237 u64 64) u128 128),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3475,(R (R Z7666 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4634 u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1814,(R Z5332 u109 109),Z1814,Z1814⟩,⟨Z2684,(R Z6558 u47 47),Z2684,Z2684⟩⟩,⟨⟨(R Z328 u79 79),Z3727,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1165,(R Z4761 u78 78),Z1165,Z1165⟩,⟨Z2023,(R Z5792 u109 109),Z2023,Z2023⟩,⟨(R u117 (R u102 Z2789 102) 117),(R Z6809 u95 95),(R u117 (R u102 Z2789 102) 117),(R u117 (R u102 Z2789 102) 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3967,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1328,(R Z4883 u78 78),Z1328,Z1328⟩,⟨Z2219,(R (R Z6028 u64 64) u128 128),Z2219,Z2219⟩,⟨(R u121 Z2942 121),Z7053,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z765,Z4186,Z765,Z765⟩,⟨Z1509,(R Z5038 u79 79),Z1509,Z1509⟩,⟨(R u46 Z2467 46),Z6274,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3158,(R (R Z7319 u64 64) u128 128),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3540,(R (R (R Z7740 u64 64) u95 95) u128 128),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),Z4674,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1851 68),Z5405,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2713,(R Z6642 u47 47),Z2713,Z2713⟩⟩,⟨⟨(R u68 Z361 68),Z3780,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1208 u32 32),(R Z4781 u78 78),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u102 Z2057 102),(R Z5824 u109 109),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u117 Z2843 117),(R Z6898 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4015 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1387 91),(R Z4899 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2238,(R Z6090 u47 47),Z2238,Z2238⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z7098 u95 95),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4270,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1544,Z5074,Z1544,Z1544⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6326,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7391 u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R (R Z7488 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z917,Z4414,Z917,Z917⟩,⟨(R u1 Z1674 1),Z5181,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2632,Z6410,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z206 65),Z3613,(R (R Z7842 u64 64) u128 128),(R u65 Z206 65)⟩,⟨Z1108,Z4717,Z1108,Z1108⟩,⟨(R u102 Z1957 102),(R Z5565 u109 109),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u117 Z2740 117),Z6718,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3839,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1254 57),(R Z4822 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2100 57),Z5860,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2907 u128 128),(R (R Z6958 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z658,(R Z4046 u78 78),Z658,Z658⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z4947 u79 79),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u106 Z2280 106),Z6170,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7176,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3424,(R (R Z7566 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),Z4602,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1771,Z5278,Z1771,Z1771⟩,⟨Z2666,Z6494,Z2666,Z2666⟩⟩,⟨⟨(R u102 Z270 102),Z3686,(R u102 Z270 102),(R u102 Z270 102)⟩,⟨Z1129,(R (R Z4745 u78 78) u79 79),Z1129,Z1129⟩,⟨(R Z2003 u47 47),(R Z5726 u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2758 53),(R Z6770 u95 95),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z514 u27 27),Z3879,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1302,(R Z4871 u78 78),Z1302,Z1302⟩,⟨(R (R u106 Z2185 106) u110 110),Z5974,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u121 Z2930 121),Z7020,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z707,Z4122,Z707,Z707⟩,⟨Z1479,(R Z5023 u79 79),Z1479,Z1479⟩,⟨Z2432,(R (R Z6232 u64 64) u128 128),Z2432,Z2432⟩,⟨(R Z3100 u128 128),(R Z7263 u95 95),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3493,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u4 Z146 4)⟩,⟨(R u68 Z1015 68),(R Z4646 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1818,Z5338,Z1818,Z1818⟩,⟨Z2695,(R (R Z6568 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨(R Z333 u79 79),Z3735,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1178,(R Z4765 u78 78),Z1178,Z1178⟩,⟨Z2027,Z5807,Z2027,Z2027⟩,⟨(R u53 Z2809 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z3978 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1335,(R Z4887 u78 78),Z1335,Z1335⟩,⟨Z2223,Z6038,Z2223,Z2223⟩,⟨Z2946,(R (R Z7067 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z780,Z4226,Z780,Z780⟩,⟨Z1519,(R Z5044 u79 79),Z1519,Z1519⟩,⟨Z2487,Z6286,Z2487,Z2487⟩,⟨(R Z3206 u128 128),(R (R Z7342 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3566,(R (R Z7762 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),Z4683,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1859 68),Z5411,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2717,Z6654,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z371 68),Z3787,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1215,(R Z4788 u78 78),Z1215,Z1215⟩,⟨Z2061,(R Z5833 u109 109),Z2061,Z2061⟩,⟨(R u117 Z2847 117),Z6902,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z609,(R Z4026 u78 78),Z609,Z609⟩,⟨(R u91 Z1391 91),(R Z4903 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2242,(R (R Z6100 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z7119 u95 95),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z877,Z4286,Z877,Z877⟩,⟨Z1569,Z5086,Z1569,Z1569⟩,⟨Z2560,Z6342,Z2560,Z2560⟩,⟨Z3319,Z7428,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3331,(R Z7455 u95 95),(R u1 Z7 1)⟩,⟨Z895,Z4296,Z895,Z895⟩,⟨(R u96 Z1646 96),Z5112,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2585,Z6358,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z171 68),Z3585,(R (R (R Z7786 u64 64) u95 95) u128 128),(R u68 Z171 68)⟩,⟨Z1087,Z4693,Z1087,Z1087⟩,⟨Z1871,Z5416,Z1871,Z1871⟩,⟨(R u53 Z2724 53),(R Z6678 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3803,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1221,(R Z4794 u78 78),Z1221,Z1221⟩,⟨(R u102 Z2067 102),Z5838,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2880 u64 64),Z6919,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R Z4031 u78 78),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1410,(R Z4919 u79 79),Z1410,Z1410⟩,⟨(R Z2264 u42 42),Z6118,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u57 Z3010 57),Z7135,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3385,(R Z7513 u95 95),(R u65 Z28 65)⟩,⟨(R Z942 u27 27),Z4528,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1712,Z5189,Z1712,Z1712⟩,⟨Z2645,(R Z6438 u47 47),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z214 65),Z3637,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1116,Z4724,Z1116,Z1116⟩,⟨(R (R u102 Z1971 102) u110 110),Z5575,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u117 Z2745 117),Z6732,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z436,Z3861,Z436,Z436⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4851 u78 78) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u121 Z2123 121),Z5866,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2914 57),(R (R Z6981 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z663,(R Z4058 u79 79),Z663,Z663⟩,⟨(R u96 Z1438 96),(R (R Z4971 u79 79) u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2287,Z6182,Z2287,Z2287⟩,⟨(R Z3074 u64 64),(R (R Z7187 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨Z88,Z3441,(R (R (R Z7631 u47 47) u64 64) u128 128),Z88⟩,⟨(R u4 Z987 4),Z4614,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1789,Z5294,Z1789,Z1789⟩,⟨Z2673,(R Z6522 u47 47),Z2673,Z2673⟩⟩,⟨⟨Z297,Z3694,Z297,Z297⟩,⟨Z1151,(R (R Z4750 u78 78) u79 79),Z1151,Z1151⟩,⟨Z2011,Z5734,Z2011,Z2011⟩,⟨(R u117 (R u102 Z2782 102) 117),(R Z6784 u95 95),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u91 Z529 91),Z3884,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1314,(R (R Z4876 u78 78) u109 109),Z1314,Z1314⟩,⟨Z2191,(R Z5994 u95 95),Z2191,Z2191⟩,⟨(R u121 Z2935 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z716,(R Z4158 u109 109),Z716,Z716⟩,⟨Z1498,(R (R Z5030 u79 79) u109 109),Z1498,Z1498⟩,⟨(R (R Z2449 u79 79) u109 109),Z6246,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3503,(R (R (R Z7704 u64 64) u95 95) u128 128),(R u4 Z155 4)⟩,⟨(R u53 Z1036 53),Z4656,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1831 4),Z5386,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2700,(R (R (R Z6597 u64 64) u95 95) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u4 Z341 4),Z3745,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1183,(R Z4773 u78 78),Z1183,Z1183⟩,⟨Z2038,Z5814,Z2038,Z2038⟩,⟨(R u53 Z2820 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3987 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1340,(R Z4892 u78 78),Z1340,Z1340⟩,⟨Z2230,Z6050,Z2230,Z2230⟩,⟨(R u57 Z2953 57),(R (R Z7081 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4238,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1530 96),(R Z5052 u79 79),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6302,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7364 u95 95),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R (R Z7467 u64 64) u128 128),(R u1 Z12 1)⟩,⟨Z905,Z4306,Z905,Z905⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z5144,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨Z2607,Z6374,Z2607,Z2607⟩⟩,⟨⟨Z175,Z3591,(R (R (R Z7816 u47 47) u64 64) u128 128),Z175⟩,⟨Z1093,Z4702,Z1093,Z1093⟩,⟨(R u117 (R u102 Z1900 102) 117),Z5540,(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,⟨(R u53 Z2731 53),(R Z6702 u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3827,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1228 96),(R Z4798 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u102 Z2072 102),Z5848,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2891,Z6934,Z2891,Z2891⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4038 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z4932 u79 79),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u106 Z2270 106),(R Z6134 u95 95),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3027 121),(R (R Z7151 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,(R Z7533 u95 95),(R u65 Z32 65)⟩,⟨Z956,Z4546,Z956,Z956⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5194,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2658,Z6466,Z2658,Z2658⟩⟩,⟨⟨Z228,Z3647,Z228,Z228⟩,⟨Z1121,(R (R Z4734 u78 78) u79 79),Z1121,Z1121⟩,⟨(R (R u102 Z1975 102) u110 110),Z5584,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u117 Z2750 117),Z6738,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3868,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u121 Z1280 121),(R Z4855 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2171 106),Z5871,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z2920 57),Z6999,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4092 u79 79) u109 109),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1453,(R Z4977 u79 79),Z1453,Z1453⟩,⟨(R Z2321 u47 47),(R Z6198 u95 95),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3086,(R (R Z7201 u64 64) u128 128),Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3470,Z7650,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4629 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1805,Z5309,Z1805,Z1805⟩,⟨Z2679,Z6542,Z2679,Z2679⟩⟩,⟨⟨Z304,Z3722,Z304,Z304⟩,⟨Z1158,(R Z4757 u78 78),Z1158,Z1158⟩,⟨Z2018,Z5748,Z2018,Z2018⟩,⟨(R u117 Z2786 117),Z6796,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3950,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1322,(R (R Z4880 u78 78) u109 109),Z1322,Z1322⟩,⟨(R Z2212 u47 47),(R Z6018 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2939 121),Z7042,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z729 u47 47),Z4174,(R Z729 u47 47),(R Z729 u47 47)⟩,⟨Z1506,(R (R Z5034 u79 79) u109 109),Z1506,Z1506⟩,⟨(R (R Z2453 u79 79) u109 109),(R Z6260 u95 95),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7304 u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3531,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u68 Z159 68)⟩,⟨(R u53 Z1043 53),Z4670,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1837 4),Z5401,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2706,(R (R Z6628 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z351 4),Z3775,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1198,(R Z4778 u78 78),Z1198,Z1198⟩,⟨(R Z2053 u38 38),(R Z5821 u109 109),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u117 Z2834 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4005 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1376 91),(R Z4896 u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2235,Z6074,Z2235,Z2235⟩,⟨(R u121 (R u106 Z2975 106) 121),(R Z7092 u47 47),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨(R u1 Z823 1),Z4248,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u96 Z1537 96),(R Z5065 u109 109),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6314 u95 95),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3237 u47 47),(R (R Z7376 u64 64) u128 128),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3359,(R Z7480 u47 47),(R u1 Z16 1)⟩,⟨Z914,Z4398,Z914,Z914⟩,⟨Z1659,(R Z5168 u109 109),Z1659,Z1659⟩,⟨Z2611,Z6394,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z182 1),Z3596,(R (R Z7832 u64 64) u128 128),(R u1 Z182 1)⟩,⟨Z1103,Z4714,Z1103,Z1103⟩,⟨(R u117 Z1913 117),(R Z5562 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2737 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3833,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),(R Z4819 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,Z5856,Z2083,Z2083⟩,⟨Z2901,(R (R Z6945 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨Z655,(R Z4042 u78 78),Z655,Z655⟩,⟨(R u91 Z1424 91),(R Z4943 u79 79),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2274,(R Z6158 u47 47),Z2274,Z2274⟩,⟨(R u121 Z3037 121),(R Z7170 u47 47),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3418,Z7550,(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,Z4596,Z970,Z970⟩,⟨(R u106 Z1752 106),Z5231,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2662,Z6486,Z2662,Z2662⟩⟩,⟨⟨(R Z254 u38 38),Z3682,(R Z254 u38 38),(R Z254 u38 38)⟩,⟨Z1126,(R (R Z4742 u78 78) u79 79),Z1126,Z1126⟩,⟨Z1984,Z5720,Z1984,Z1984⟩,⟨(R u53 Z2754 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u106 Z482 106),Z3876,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1296,(R (R Z4868 u78 78) u109 109),Z1296,Z1296⟩,⟨(R u106 Z2182 106),Z5962,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2927 57),(R Z7007 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u46 Z671 46),(R Z4115 u79 79),(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1471,(R Z5010 u79 79),Z1471,Z1471⟩,⟨(R u46 Z2364 46),(R Z6222 u47 47),(R u46 Z2364 46),(R u46 Z2364 46)⟩,⟨Z3093,(R (R Z7247 u64 64) u128 128),Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3488,(R (R Z7672 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4636 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1815,Z5333,Z1815,Z1815⟩,⟨Z2690,(R Z6560 u47 47),Z2690,Z2690⟩⟩,⟨⟨(R Z329 u79 79),Z3729,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1167,(R Z4762 u78 78),Z1167,Z1167⟩,⟨Z2024,(R Z5793 u109 109),Z2024,Z2024⟩,⟨Z2806,(R Z6820 u95 95),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z3973 u78 78) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1329,(R Z4884 u78 78),Z1329,Z1329⟩,⟨Z2220,Z6030,Z2220,Z2220⟩,⟨(R u121 Z2943 121),Z7058,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z767,Z4190,Z767,Z767⟩,⟨Z1510,(R Z5040 u79 79),Z1510,Z1510⟩,⟨(R u46 Z2469 46),Z6276,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u46 Z3178 46),(R Z7323 u95 95),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3546,(R (R Z7747 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),Z4676,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1853 68),Z5407,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2714,Z6646,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z365 68),Z3783,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 Z1210 96),(R Z4782 u78 78),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u102 Z2058 102),(R Z5826 u109 109),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u117 Z2844 117),Z6899,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z599,(R Z4016 u78 78),Z599,Z599⟩,⟨(R (R u91 Z1388 91) u95 95),(R Z4900 u78 78),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨Z2239,(R Z6092 u47 47),Z2239,Z2239⟩,⟨(R u121 Z2979 121),(R Z7109 u95 95),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4272,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1551 u78 78),Z5081,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6330,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R (R Z7396 u47 47) u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3376,Z7502,(R u65 Z22 65)⟩,⟨Z924,Z4418,Z924,Z924⟩,⟨(R u65 Z1689 65),Z5182,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2633,(R Z6414 u95 95),Z2633,Z2633⟩⟩,⟨⟨(R u65 Z207 65),Z3620,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1110,Z4718,Z1110,Z1110⟩,⟨(R u102 Z1962 102),Z5568,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u117 Z2741 117),Z6719,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3854,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z4823 u78 78),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u57 Z2102 57),Z5861,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2908,Z6969,Z2908,Z2908⟩⟩,⟨⟨(R u46 Z659 46),(R Z4047 u78 78),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u91 Z1430 91),(R Z4948 u79 79),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u106 Z2281 106),Z6172,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7179 u95 95),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3425,(R (R Z7577 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),Z4604,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1776,Z5281,Z1776,Z1776⟩,⟨Z2667,(R Z6498 u95 95),Z2667,Z2667⟩⟩,⟨⟨(R Z275 u78 78),Z3689,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1134,(R (R Z4746 u78 78) u79 79),Z1134,Z1134⟩,⟨Z2007,(R Z5727 u109 109),Z2007,Z2007⟩,⟨(R u53 Z2760 53),(R Z6776 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z515,Z3880,Z515,Z515⟩,⟨Z1305,(R Z4872 u78 78),Z1305,Z1305⟩,⟨(R u106 Z2186 106),Z5978,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 Z2931 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z708,Z4124,Z708,Z708⟩,⟨Z1481,(R Z5025 u79 79),Z1481,Z1481⟩,⟨Z2433,Z6234,Z2433,Z2433⟩,⟨(R Z3101 u128 128),(R (R (R Z7264 u64 64) u95 95) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3495,(R (R Z7687 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u68 Z1016 68),(R Z4648 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1822 4),Z5339,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2696,(R Z6578 u95 95),Z2696,Z2696⟩⟩,⟨⟨Z334,Z3737,Z334,Z334⟩,⟨(R Z1179 u95 95),(R Z4766 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2028,Z5808,Z2028,Z2028⟩,⟨(R u53 Z2810 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z3982 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1336,(R Z4888 u78 78),Z1336,Z1336⟩,⟨Z2224,Z6040,Z2224,Z2224⟩,⟨(R u57 Z2947 57),Z7071,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z781 u32 32),Z4228,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1520,(R Z5045 u79 79),Z1520,Z1520⟩,⟨Z2489,(R (R Z6290 u64 64) u128 128),Z2489,Z2489⟩,⟨(R (R Z3207 u110 110) u128 128),(R (R Z7352 u64 64) u128 128),(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3568,(R (R (R Z7767 u47 47) u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),Z4686,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1860 68),Z5412,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2718,(R Z6662 u47 47),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z372 68),Z3789,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 Z1216 96),(R Z4790 u78 78),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2062,(R Z5834 u109 109),Z2062,Z2062⟩,⟨(R u117 Z2848 117),(R Z6908 u95 95),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z615,(R Z4027 u78 78),Z615,Z615⟩,⟨(R (R u91 Z1392 91) u95 95),(R Z4905 u79 79),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨Z2247,Z6102,Z2247,Z2247⟩,⟨Z2999,Z7126,Z2999,Z2999⟩⟩,⟨⟨Z879,Z4290,Z879,Z879⟩,⟨Z1573,Z5087,Z1573,Z1573⟩,⟨Z2576,(R (R Z6346 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3321,(R (R Z7433 u64 64) u128 128),Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3337,(R Z7456 u95 95),(R u1 Z8 1)⟩,⟨Z897,Z4298,Z897,Z897⟩,⟨(R u96 Z1649 96),Z5113,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2599,Z6362,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z172 68),Z3586,(R (R (R Z7790 u64 64) u95 95) u128 128),(R u68 Z172 68)⟩,⟨Z1088,Z4694,Z1088,Z1088⟩,⟨(R u53 Z1885 53),Z5417,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2725 53),Z6682,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z384,Z3806,Z384,Z384⟩,⟨(R u96 Z1222 96),(R Z4795 u78 78),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u102 Z2068 102),Z5839,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R Z2881 u64 64),(R Z6923 u95 95),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R Z4032 u78 78),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z4926 u79 79),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R Z2266 u42 42),Z6122,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u57 Z3011 57),(R (R Z7136 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3386,(R (R Z7521 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u91 Z948 91),Z4534,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5190,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2646,Z6442,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z218 65),Z3641,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1118,Z4726,Z1118,Z1118⟩,⟨(R (R u102 Z1972 102) u110 110),Z5579,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u117 Z2747 117),Z6733,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z440,Z3862,Z440,Z440⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4852 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u121 Z2125 121),Z5867,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2916 57),(R Z6989 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z664,(R Z4077 u79 79),Z664,Z664⟩,⟨(R u96 Z1439 96),(R Z4972 u79 79),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2293,Z6186,Z2293,Z2293⟩,⟨(R Z3075 u64 64),Z7191,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3446,(R (R Z7632 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),Z4618,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1796,Z5297,Z1796,Z1796⟩,⟨Z2675,Z6526,Z2675,Z2675⟩⟩,⟨⟨Z301,Z3696,Z301,Z301⟩,⟨Z1153,(R Z4751 u78 78),Z1153,Z1153⟩,⟨Z2012,Z5736,Z2012,Z2012⟩,⟨(R u117 Z2783 117),Z6787,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u91 Z535 91),Z3885,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1316,(R (R Z4877 u78 78) u109 109),Z1316,Z1316⟩,⟨Z2198,Z6002,Z2198,Z2198⟩,⟨(R u121 Z2936 121),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z717,Z4162,Z717,Z717⟩,⟨(R Z1499 u95 95),(R (R Z5031 u79 79) u109 109),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2450 u79 79) u109 109),Z6250,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7292 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3505,(R (R Z7711 u64 64) u128 128),(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),Z4658,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1833 4),(R Z5393 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2703,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2703,Z2703⟩⟩,⟨⟨(R u4 Z345 4),Z3746,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1186,(R Z4775 u78 78),Z1186,Z1186⟩,⟨Z2040,(R Z5817 u109 109),Z2040,Z2040⟩,⟨(R u53 Z2821 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3988 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1369 91),(R Z4893 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2232,Z6054,Z2232,Z2232⟩,⟨(R u57 Z2955 57),Z7084,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u96 Z804 96),Z4239,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1531,(R Z5053 u79 79),Z1531,Z1531⟩,⟨(R (R Z2504 u110 110) u128 128),Z6306,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨(R Z3233 u64 64),(R (R Z7367 u47 47) u95 95),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3353,(R (R Z7473 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z908,Z4310,Z908,Z908⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z5146,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨Z2608,Z6378,Z2608,Z2608⟩⟩,⟨⟨(R u1 Z176 1),Z3593,(R (R Z7817 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1098,Z4704,Z1098,Z1098⟩,⟨(R u117 (R u102 Z1903 102) 117),Z5555,(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,⟨(R u53 Z2732 53),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3828,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1231,(R Z4815 u78 78),Z1231,Z1231⟩,⟨Z2073,Z5850,Z2073,Z2073⟩,⟨Z2892,(R Z6937 u95 95),Z2892,Z2892⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4039 u78 78),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z4933 u79 79),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u106 Z2271 106),Z6142,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 Z3028 121),Z7156,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3413,(R (R Z7536 u47 47) u95 95),(R u65 Z33 65)⟩,⟨(R u91 Z958 91),(R Z4590 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u102 Z1744 102),Z5201,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2659,Z6470,Z2659,Z2659⟩⟩,⟨⟨Z249,Z3649,Z249,Z249⟩,⟨Z1123,(R (R Z4735 u78 78) u79 79),Z1123,Z1123⟩,⟨(R (R u102 Z1976 102) u110 110),Z5585,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u117 Z2751 117),(R Z6739 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z466 u42 42),Z3873,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1288,(R Z4856 u78 78),Z1288,Z1288⟩,⟨(R u106 Z2176 106),Z5872,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u57 Z2921 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u46 Z668 46),(R Z4096 u79 79),(R u46 Z668 46),(R u46 Z668 46)⟩,⟨Z1455,(R Z4978 u79 79),Z1455,Z1455⟩,⟨(R u46 Z2351 46),Z6206,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨Z3087,(R Z7212 u47 47),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3471,(R (R Z7651 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4630 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1808,Z5310,Z1808,Z1808⟩,⟨Z2680,Z6546,Z2680,Z2680⟩⟩,⟨⟨Z310,Z3725,Z310,Z310⟩,⟨Z1161,(R Z4759 u78 78),Z1161,Z1161⟩,⟨Z2020,Z5749,Z2020,Z2020⟩,⟨(R u117 (R u102 Z2787 102) 117),(R Z6803 u47 47),(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3954,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1325,(R (R Z4881 u78 78) u109 109),Z1325,Z1325⟩,⟨(R Z2215 u47 47),Z6022,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2940 121),(R Z7044 u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z758,Z4178,Z758,Z758⟩,⟨Z1507,(R (R Z5035 u79 79) u109 109),Z1507,Z1507⟩,⟨Z2454,Z6266,Z2454,Z2454⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7306 u64 64) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3534,(R Z7733 u95 95),(R u68 Z160 68)⟩,⟨(R u117 Z1053 117),Z4672,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1838 4),Z5403,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2709,Z6630,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z352 4),Z3776,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1203 u32 32),(R Z4779 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2055,(R Z5822 u109 109),Z2055,Z2055⟩,⟨(R u117 Z2835 117),Z6888,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4008 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1377 91),(R Z4897 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2236,Z6078,Z2236,Z2236⟩,⟨(R u121 Z2976 121),Z7093,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u1 Z825 1),Z4250,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u96 Z1539 96),Z5066,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6318,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3258 u128 128),(R (R Z7382 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R (R Z7482 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z915,Z4406,Z915,Z915⟩,⟨(R u1 Z1663 1),(R Z5169 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,(R (R Z6398 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z186 1),Z3603,(R (R Z7836 u64 64) u128 128),(R u1 Z186 1)⟩,⟨Z1105,Z4715,Z1105,Z1105⟩,⟨(R u102 Z1951 102),(R Z5563 u109 109),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u117 Z2738 117),(R (R Z6712 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3835,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1245 57),(R Z4820 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2095 57),Z5858,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2904,(R Z6956 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u46 Z656 46),(R Z4043 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R (R Z4944 u79 79) u109 109),(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2275,Z6162,Z2275,Z2275⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3420,(R (R Z7556 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),Z4598,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5233,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2663,(R (R Z6490 u64 64) u128 128),Z2663,Z2663⟩⟩,⟨⟨(R u102 Z258 102),Z3683,(R u102 Z258 102),(R u102 Z258 102)⟩,⟨Z1127,(R (R (R Z4743 u78 78) u79 79) u109 109),Z1127,Z1127⟩,⟨(R Z1998 u47 47),Z5722,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2755 53),Z6764,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3877,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1299,(R Z4869 u78 78),Z1299,Z1299⟩,⟨(R (R u106 Z2183 106) u110 110),Z5966,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u57 Z2928 57),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u46 Z672 46),(R Z4116 u79 79),(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1472,(R (R Z5021 u79 79) u109 109),Z1472,Z1472⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6226,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3098,(R (R Z7256 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3489,(R (R Z7677 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u68 Z1012 68),(R Z4638 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1816,Z5336,Z1816,Z1816⟩,⟨Z2693,Z6562,Z2693,Z2693⟩⟩,⟨⟨Z330,Z3732,Z330,Z330⟩,⟨(R Z1176 u95 95),(R Z4763 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2025,Z5798,Z2025,Z2025⟩,⟨(R u53 Z2807 53),Z6823,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z3976 u78 78) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1331,(R Z4885 u78 78),Z1331,Z1331⟩,⟨Z2221,Z6034,Z2221,Z2221⟩,⟨(R u121 Z2944 121),(R Z7059 u95 95),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z771,Z4210,Z771,Z771⟩,⟨Z1517,(R Z5041 u79 79),Z1517,Z1517⟩,⟨Z2472,(R Z6282 u47 47),Z2472,Z2472⟩,⟨(R Z3180 u64 64),(R (R Z7331 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3550,(R (R Z7753 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),Z4678,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1854 68),Z5408,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2715,(R (R Z6650 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z366 68),Z3784,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1212,(R Z4783 u78 78),Z1212,Z1212⟩,⟨(R u102 Z2059 102),(R Z5828 u109 109),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u117 Z2845 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z602,(R Z4024 u78 78),Z602,Z602⟩,⟨(R (R u91 Z1389 91) u95 95),(R Z4901 u78 78),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2240,Z6094,Z2240,Z2240⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z7115 u47 47),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4278,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1567,Z5084,Z1567,Z1567⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6338 u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3263 u95 95),(R (R Z7397 u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,(R Z7509 u47 47),(R u65 Z23 65)⟩,⟨(R Z938 u27 27),Z4520,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1698 65),Z5183,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,Z6422,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z208 65),Z3632,(R (R Z7848 u64 64) u128 128),(R u65 Z208 65)⟩,⟨Z1113,Z4719,Z1113,Z1113⟩,⟨(R u102 Z1963 102),Z5570,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u117 Z2742 117),(R Z6722 u95 95),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3858,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1268 121),(R Z4824 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5862,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z2909 u128 128),(R (R Z6970 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z660,(R Z4048 u78 78),Z660,Z660⟩,⟨(R u96 Z1431 96),(R Z4949 u79 79),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2282 106),Z6174,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3052,Z7181,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3427,(R (R Z7587 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),Z4606,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1782,(R Z5288 u109 109),Z1782,Z1782⟩,⟨Z2668,Z6506,Z2668,Z2668⟩⟩,⟨⟨Z281,Z3690,Z281,Z281⟩,⟨Z1135,(R (R Z4747 u78 78) u79 79),Z1135,Z1135⟩,⟨Z2008,(R Z5728 u109 109),Z2008,Z2008⟩,⟨(R u53 Z2762 53),(R (R Z6778 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z517 u27 27),Z3881,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1307,(R Z4873 u78 78),Z1307,Z1307⟩,⟨(R (R u106 Z2187 106) u110 110),Z5982,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u121 Z2932 121),(R Z7024 u47 47),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z710,Z4126,Z710,Z710⟩,⟨(R Z1495 u95 95),(R Z5026 u79 79),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2435,Z6236,Z2435,Z2435⟩,⟨Z3102,(R (R Z7277 u64 64) u128 128),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3498,(R Z7688 u95 95),(R u4 Z152 4)⟩,⟨Z1023,Z4650,Z1023,Z1023⟩,⟨(R u4 Z1825 4),Z5368,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2697,(R Z6582 u95 95),Z2697,Z2697⟩⟩,⟨⟨(R u4 Z335 4),Z3738,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1180 u95 95),(R Z4767 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2029,Z5811,Z2029,Z2029⟩,⟨(R u53 Z2817 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z3984 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1337,(R Z4889 u78 78),Z1337,Z1337⟩,⟨Z2225,Z6042,Z2225,Z2225⟩,⟨(R u57 Z2948 57),Z7072,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z782 u32 32),Z4230,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R Z1521 u32 32),(R Z5047 u79 79),(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2498,(R (R Z6292 u64 64) u128 128),Z2498,Z2498⟩,⟨(R (R Z3208 u110 110) u128 128),Z7356,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3570,(R (R Z7768 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u117 Z1069 117),Z4688,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1862 68),Z5413,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2721 53),Z6666,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3791,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 Z1217 96),(R (R Z4791 u78 78) u109 109),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2064,(R Z5835 u109 109),Z2064,Z2064⟩,⟨Z2859,Z6910,Z2859,Z2859⟩⟩,⟨⟨Z618,(R Z4028 u78 78),Z618,Z618⟩,⟨(R (R u91 Z1393 91) u95 95),(R Z4907 u79 79),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨Z2248,Z6106,Z2248,Z2248⟩,⟨(R u57 Z3000 57),(R (R Z7127 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z882,Z4291,Z882,Z882⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5107 u109 109),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2581,(R (R Z6348 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3323,(R (R Z7443 u64 64) u128 128),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R (R Z7458 u47 47) u95 95),(R u1 Z9 1)⟩,⟨Z899,Z4302,Z899,Z899⟩,⟨(R u96 (R Z1653 u95 95) 96),Z5114,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2601,(R Z6366 u95 95),Z2601,Z2601⟩⟩,⟨⟨(R u68 Z173 68),Z3587,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u68 Z173 68)⟩,⟨Z1090,Z4698,Z1090,Z1090⟩,⟨(R u53 Z1888 53),(R Z5534 u109 109),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2728 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,⟨(R u96 Z1223 96),(R Z4796 u78 78),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u102 Z2070 102),Z5841,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2883 u64 64),(R Z6929 u47 47),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R Z4034 u78 78),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R (R Z1417 u27 27) u32 32),(R Z4928 u79 79),(R (R Z1417 u27 27) u32 32),(R (R Z1417 u27 27) u32 32)⟩,⟨(R Z2268 u42 42),Z6126,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u57 Z3013 57),(R (R Z7142 u47 47) u95 95),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3388,(R Z7522 u95 95),(R u65 Z30 65)⟩,⟨(R u91 Z952 91),Z4538,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1736 u42 42),Z5191,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2648,Z6450,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z219 65),Z3642,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1119,Z4730,Z1119,Z1119⟩,⟨(R u102 Z1973 102),Z5582,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u117 Z2748 117),Z6734,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z461,Z3863,Z461,Z461⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4853 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2164 106),Z5868,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z2917 57),Z6990,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4080 u79 79),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1447,(R Z4973 u79 79),Z1447,Z1447⟩,⟨(R u46 Z2300 46),Z6190,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨(R Z3077 u64 64),(R Z7193 u95 95),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3462,(R Z7640 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R Z4626 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1799,Z5303,Z1799,Z1799⟩,⟨Z2677,(R (R Z6530 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z302,Z3719,Z302,Z302⟩,⟨Z1155,(R Z4752 u78 78),Z1155,Z1155⟩,⟨Z2013,Z5739,Z2013,Z2013⟩,⟨(R u117 Z2784 117),(R Z6790 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z541 u79 79),Z3886,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1317,(R (R Z4878 u78 78) u109 109),Z1317,Z1317⟩,⟨Z2199,Z6006,Z2199,Z2199⟩,⟨(R u121 Z2937 121),(R (R Z7036 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z719,Z4166,Z719,Z719⟩,⟨Z1500,(R (R Z5032 u79 79) u109 109),Z1500,Z1500⟩,⟨(R (R Z2451 u79 79) u109 109),Z6254,(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7297,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3527,(R (R Z7722 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u53 Z1039 53),Z4660,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u4 Z1834 4),(R Z5394 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2704,(R (R (R Z6600 u64 64) u95 95) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z346 4),Z3756,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1189,(R (R Z4776 u78 78) u109 109),Z1189,Z1189⟩,⟨Z2047,(R Z5819 u109 109),Z2047,Z2047⟩,⟨(R u53 Z2822 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z583 68),(R Z3993 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1370 91),(R Z4894 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2233,Z6058,Z2233,Z2233⟩,⟨(R u121 Z2973 121),Z7085,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4242,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1533,(R Z5054 u79 79),Z1533,Z1533⟩,⟨(R (R Z2506 u110 110) u128 128),Z6310,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7368 u95 95),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3355,(R Z7476 u47 47),(R u1 Z14 1)⟩,⟨Z911,(R Z4390 u109 109),Z911,Z911⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z5161,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨Z2609,Z6382,Z2609,Z2609⟩⟩,⟨⟨(R u1 Z180 1),Z3594,(R (R Z7822 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1100,Z4706,Z1100,Z1100⟩,⟨(R u117 (R u102 Z1907 102) 117),(R Z5559 u109 109),(R u117 (R u102 Z1907 102) 117),(R u117 (R u102 Z1907 102) 117)⟩,⟨(R u53 Z2735 53),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z404 1),Z3829,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1235,(R Z4817 u78 78),Z1235,Z1235⟩,⟨Z2076,Z5852,Z2076,Z2076⟩,⟨Z2895,Z6940,Z2895,Z2895⟩⟩,⟨⟨Z653,(R Z4040 u78 78),Z653,Z653⟩,⟨(R u91 Z1422 91),(R Z4935 u79 79),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u106 Z2272 106),Z6146,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7162 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3415,(R Z7537 u95 95),(R u65 Z34 65)⟩,⟨(R u91 Z961 91),(R Z4592 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5206,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2660,Z6474,Z2660,Z2660⟩⟩,⟨⟨(R Z250 u38 38),Z3651,(R Z250 u38 38),(R Z250 u38 38)⟩,⟨Z1124,(R (R Z4737 u78 78) u79 79),Z1124,Z1124⟩,⟨Z1977,Z5586,Z1977,Z1977⟩,⟨(R u117 Z2752 117),(R Z6745 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3874,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1290,(R Z4857 u78 78),Z1290,Z1290⟩,⟨(R u106 Z2177 106),Z5954,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2922 57),(R Z7002 u95 95),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z669,(R Z4106 u79 79),Z669,Z669⟩,⟨Z1469,(R (R Z5004 u79 79) u109 109),Z1469,Z1469⟩,⟨(R u46 Z2352 46),Z6210,(R u46 Z2352 46),(R u46 Z2352 46)⟩,⟨Z3088,Z7220,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3472,(R (R (R Z7659 u64 64) u95 95) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4632 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1813,Z5329,Z1813,Z1813⟩,⟨Z2681,Z6550,Z2681,Z2681⟩⟩,⟨⟨Z323,Z3726,Z323,Z323⟩,⟨Z1162,(R (R Z4760 u78 78) u109 109),Z1162,Z1162⟩,⟨Z2021,Z5750,Z2021,Z2021⟩,⟨(R u117 Z2788 117),(R (R Z6805 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3958,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1326,(R (R Z4882 u78 78) u109 109),Z1326,Z1326⟩,⟨Z2216,(R (R Z6026 u64 64) u128 128),Z2216,Z2216⟩,⟨(R u121 Z2941 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z762,Z4182,Z762,Z762⟩,⟨Z1508,(R Z5036 u79 79),Z1508,Z1508⟩,⟨(R u46 Z2465 46),Z6270,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7311 u95 95),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3536,(R Z7739 u95 95),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),Z4673,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1848 68),Z5404,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2710,Z6634,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z353 4),Z3778,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1207 u32 32),(R Z4780 u78 78),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2056 u38 38),(R Z5823 u109 109),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u117 Z2836 117),(R Z6892 u95 95),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4013 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1381 91),(R Z4898 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2237,Z6082,Z2237,Z2237⟩,⟨(R u121 Z2977 121),(R (R Z7094 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z840 65),Z4258,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1541 96),Z5071,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6322,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z7387 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z916,Z4410,Z916,Z916⟩,⟨(R u1 Z1666 1),Z5176,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6402,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z202 65),Z3611,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1107,Z4716,Z1107,Z1107⟩,⟨(R u102 Z1954 102),(R Z5564 u109 109),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u117 Z2739 117),Z6716,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3837,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1253 57),(R Z4821 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2097 57),Z5859,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2906 u128 128),Z6957,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z657,(R Z4045 u78 78),Z657,Z657⟩,⟨(R u96 (R u91 Z1426 91) 96),(R Z4946 u79 79),(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R u106 Z2279 106),(R (R Z6166 u64 64) u128 128),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u121 Z3039 121),(R (R Z7172 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3422,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),Z4600,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1765,Z5264,Z1765,Z1765⟩,⟨Z2665,(R (R Z6492 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨(R u102 Z264 102),Z3684,(R u102 Z264 102),(R u102 Z264 102)⟩,⟨Z1128,(R (R Z4744 u78 78) u79 79),Z1128,Z1128⟩,⟨(R Z2001 u47 47),(R Z5725 u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2757 53),Z6769,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z493,Z3878,Z493,Z493⟩,⟨Z1300,(R Z4870 u78 78),Z1300,Z1300⟩,⟨(R (R u106 Z2184 106) u110 110),Z5970,(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u57 Z2929 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z706,(R Z4118 u79 79),Z706,Z706⟩,⟨Z1473,(R Z5022 u79 79),Z1473,Z1473⟩,⟨(R u46 (R (R Z2374 u38 38) u42 42) 46),(R (R Z6230 u64 64) u128 128),(R u46 (R (R Z2374 u38 38) u42 42) 46),(R u46 (R (R Z2374 u38 38) u42 42) 46)⟩,⟨(R Z3099 u128 128),(R (R Z7262 u47 47) u95 95),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3491,(R (R Z7681 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R Z4640 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1817,Z5337,Z1817,Z1817⟩,⟨Z2694,(R (R Z6566 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R Z332 u79 79),Z3733,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1177 u95 95),(R Z4764 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2026,Z5804,Z2026,Z2026⟩,⟨(R u53 Z2808 53),Z6827,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z3977 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1334,(R Z4886 u78 78),Z1334,Z1334⟩,⟨Z2222,Z6036,Z2222,Z2222⟩,⟨(R u121 Z2945 121),(R Z7065 u47 47),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z779 u32 32),(R Z4224 u109 109),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1518,(R Z5042 u79 79),Z1518,Z1518⟩,⟨Z2485,(R Z6284 u47 47),Z2485,Z2485⟩,⟨(R (R Z3205 u110 110) u128 128),(R Z7334 u95 95),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3563,(R (R Z7758 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),Z4682,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1857 68),Z5409,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2716,(R (R Z6652 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u68 Z367 68),Z3786,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 Z1213 96),(R Z4785 u78 78),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u102 Z2060 102),(R Z5832 u109 109),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u117 Z2846 117),Z6901,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z603,(R Z4025 u78 78),Z603,Z603⟩,⟨(R (R u91 Z1390 91) u95 95),(R Z4902 u78 78),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2241,(R (R Z6098 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u121 Z2981 121),(R (R Z7117 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z864,(R Z4282 u109 109),Z864,Z864⟩,⟨Z1568,Z5085,Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6340 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3317,(R (R Z7410 u64 64) u128 128),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3382,Z7510,(R u65 Z24 65)⟩,⟨Z940,(R Z4522 u109 109),Z940,Z940⟩,⟨(R u65 Z1700 65),Z5186,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z6426,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z212 65),Z3633,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1114,Z4720,Z1114,Z1114⟩,⟨(R u102 Z1966 102),Z5572,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u117 Z2743 117),Z6725,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3859,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z4825 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5864,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R Z2910 u128 128),Z6976,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u46 Z661 46),(R Z4050 u79 79),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u96 Z1432 96),(R Z4950 u79 79),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2284 106),Z6176,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3072,(R Z7185 u47 47),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3428,(R (R Z7596 u64 64) u128 128),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),Z4610,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1787,(R Z5289 u109 109),Z1787,Z1787⟩,⟨Z2670,Z6510,Z2670,Z2670⟩⟩,⟨⟨Z291,Z3691,Z291,Z291⟩,⟨Z1137,(R (R Z4748 u78 78) u79 79),Z1137,Z1137⟩,⟨Z2009,(R Z5729 u109 109),Z2009,Z2009⟩,⟨(R u117 Z2780 117),Z6781,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z518 u27 27),Z3882,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1310,(R Z4874 u78 78),Z1310,Z1310⟩,⟨(R (R u106 Z2188 106) u110 110),Z5986,(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u121 Z2933 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z711,Z4134,Z711,Z711⟩,⟨(R Z1496 u95 95),(R Z5027 u79 79),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨Z2444,Z6238,Z2444,Z2444⟩,⟨(R Z3103 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3500,(R (R Z7696 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u53 Z1027 53),Z4652,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1827 4),Z5369,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2698,(R (R Z6592 u47 47) u95 95),Z2698,Z2698⟩⟩,⟨⟨(R u4 Z339 4),Z3739,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1181 u95 95),(R Z4768 u78 78),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2030,Z5812,Z2030,Z2030⟩,⟨(R u53 Z2818 53),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z3985 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1338,(R Z4890 u78 78),Z1338,Z1338⟩,⟨Z2226,Z6044,Z2226,Z2226⟩,⟨(R u57 Z2950 57),(R Z7073 u95 95),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z783 u32 32),Z4234,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 Z1527 96),(R Z5048 u79 79),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6294,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨(R Z3209 u110 110),(R Z7359 u47 47),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3582,(R (R (R Z7781 u64 64) u95 95) u128 128),(R u68 Z169 68)⟩,⟨Z1070,Z4690,Z1070,Z1070⟩,⟨(R u68 Z1863 68),Z5414,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2722 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3800,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1218,(R Z4792 u78 78),Z1218,Z1218⟩,⟨Z2065,(R Z5836 u109 109),Z2065,Z2065⟩,⟨Z2871,(R Z6914 u47 47),Z2871,Z2871⟩⟩,⟨⟨Z619,(R Z4029 u78 78),Z619,Z619⟩,⟨Z1394,(R Z4912 u79 79),Z1394,Z1394⟩,⟨Z2250,Z6110,Z2250,Z2250⟩,⟨(R u57 Z3001 57),(R Z7128 u95 95),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z885,Z4293,Z885,Z885⟩,⟨(R u96 Z1643 96),Z5108,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2582,Z6350,Z2582,Z2582⟩,⟨Z3325,(R Z7450 u47 47),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39255 ok39255)
