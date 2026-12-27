import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s39593 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 882795697656070180) (lf 57349)) (node (lf 31338833174565) (lf 1116999921515298860) (lf 31338833174565) (lf 31338833174565)) (node (lf 12819325087) (lf 1116979577059868702) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517712) (lf 950352988990685192) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 110511187370117) (lf 3408193) (lf 1098986071956291652) (lf 110511187370117)) (node (lf 3288653839) (lf 1117004870861127756) (lf 3288653839) (lf 3288653839)) (node (lf 57729259970569) (lf 954863182198259752) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1098994319904112696) (lf 15503777959) (lf 15503777959))) (node (node (lf 14295408787) (lf 3342701) (lf 7674674288259443916838) (lf 14295408787)) (node (lf 16443220133) (lf 837769590141796368) (lf 16443220133) (lf 16443220133)) (node (lf 936862535504150670) (lf 8265042159511796252716) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 16040927409) (lf 6936741458422261956616) (lf 16040927409) (lf 16040927409))) (node (node (lf 1269909) (lf 918841536568459288) (lf 9002857885863061717048) (lf 1269909)) (node (lf 94902964506261946789871642) (lf 1116976278524985368) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1777753) (lf 9298077849736501100602) (lf 1777753) (lf 1777753)) (node (lf 113643491687329514818043960) (lf 6789149494732342476814) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1597579) (lf 3424537) (lf 1098969579281874982) (lf 1597579)) (node (lf 57728186064937) (lf 878307492936286266) (lf 57728186064937) (lf 57728186064937)) (node (lf 106115691389089) (lf 8264961087021922041886) (lf 106115691389089) (lf 106115691389089)) (node (lf 1990885) (lf 950352989795991572) (lf 1990885) (lf 1990885))) (node (node (lf 11476885643) (lf 3539273) (lf 9002758795676143108132) (lf 11476885643)) (node (lf 11142328850567661961254) (lf 1135030264486920288) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 128107668906121) (lf 1135012667535654952) (lf 128107668906121) (lf 128107668906121)) (node (lf 16712016073) (lf 6272532570977943535624) (lf 16712016073) (lf 16712016073))) (node (node (lf 12282175639) (lf 3187075) (lf 6789194546121779052586) (lf 12282175639)) (node (lf 105015777091763) (lf 1135009369000722448) (lf 105015777091763) (lf 105015777091763)) (node (lf 12396644407632502259728) (lf 9298167914032467279916) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16846332147) (lf 8560117987306438590472) (lf 16846332147) (lf 16846332147))) (node (node (lf 86441664369572064459407374) (lf 864780749256523806) (lf 8707800054874742849596) (lf 86441664369572064459407374)) (node (lf 9224218816401005428890) (lf 7600878297068635340824) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711950553) (lf 7600977398250670227520) (lf 16711950553) (lf 16711950553)) (node (lf 16980599019) (lf 7674638246268285353998) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1351813) (lf 3162407) (lf 882802294725836848) (lf 1351813)) (node (lf 1053944578863022218) (lf 900827140743299136) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1613893) (lf 9150449838557864919070) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 950357389050527782) (lf 7852597349) (lf 7852597349))) (node (node (lf 927828394254614662) (lf 3424597) (lf 6936804524210208047140) (lf 927828394254614662)) (node (lf 11215908654132547092496) (lf 86864103194640) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 44535388921925) (lf 1117009263874179112) (lf 44535388921925) (lf 44535388921925)) (node (lf 68726792478797) (lf 765699906710355976) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 84122774184073) (lf 100066497314832) (lf 8707709972986590625834) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 1117004865827602448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728659) (lf 9298023804341949300790) (lf 1728659) (lf 1728659)) (node (lf 139104933028069) (lf 8707745983091911983112) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12953329817) (lf 102265520603176) (lf 12953329817) (lf 12953329817)) (node (lf 16980091067) (lf 7822284261949826400280) (lf 16980091067) (lf 16980091067)) (node (lf 2056413) (lf 8265060189303468556360) (lf 2056413) (lf 2056413)) (node (lf 139105067245757) (lf 8707709957593427836942) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 936849888300892216) (lf 13355835527)) (node (lf 130304007577771) (lf 927851485340483656) (lf 130304007577771) (lf 130304007577771)) (node (lf 8412670172895966150788) (lf 9150539910550412492830) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 950360688256548912) (lf 16443547845) (lf 16443547845))) (node (node (lf 10403094675) (lf 3473761) (lf 8781713118765142343716) (lf 10403094675)) (node (lf 12685090995) (lf 112155286634512) (lf 12685090995) (lf 12685090995)) (node (lf 8707854109071898132676) (lf 7527109346167288709164) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484301) (lf 7010501413119470108680) (lf 16980484301) (lf 16980484301))) (node (node (lf 7969822190145161576584) (lf 136350381572112) (lf 9002839867066505691184) (lf 7969822190145161576584)) (node (lf 12416639129) (lf 7084261376612771282968) (lf 12416639129) (lf 12416639129)) (node (lf 679959) (lf 7379562422871689527354) (lf 679959) (lf 679959)) (node (lf 16712130791) (lf 792721504877281294) (lf 16712130791) (lf 16712130791))) (node (node (lf 88255274378863047984037892) (lf 878304193461829676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592315) (lf 9298086838244058185752) (lf 4362592315) (lf 4362592315)) (node (lf 15101305045) (lf 9150539935839179931724) (lf 15101305045) (lf 15101305045)) (node (lf 137455464202430) (lf 801728704534691860) (lf 137455464202430) (lf 137455464202430))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 1071946882005975076) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 878304194132918326) (lf 26940786663433) (lf 26940786663433)) (node (lf 35738356260921) (lf 7379472335485979164702) (lf 35738356260921) (lf 35738356260921)) (node (lf 1013430876934635680) (lf 950373879711924232) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 900803497552822404) (lf 3547567) (lf 1099005863165591656) (lf 900803497552822404)) (node (lf 7449485327) (lf 954876383787122766) (lf 7449485327) (lf 7449485327)) (node (lf 99135754527527676485877768) (lf 864793387331960872) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66527500509225) (lf 1044951124644003900) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 14295441557) (lf 3195253) (lf 7010609516003201613862) (lf 14295441557)) (node (lf 1098981675520901284) (lf 927841584031383568) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1712209) (lf 7822338316140471222316) (lf 1712209) (lf 1712209)) (node (lf 15906513073) (lf 8707628889501600137224) (lf 15906513073) (lf 15906513073))) (node (node (lf 1548449) (lf 1008913529116033048) (lf 8707908139066776682552) (lf 1548449)) (node (lf 103916399648939) (lf 7084324427007554584600) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973385241) (lf 8265096210403906191418) (lf 5973385241) (lf 5973385241)) (node (lf 136905641107641) (lf 6494019603950962294798) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1089541) (lf 3359007) (lf 846770199171924010) (lf 1089541)) (node (lf 89464347826477860678582280) (lf 927843788759089210) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 106115288670369) (lf 7379535385880762466334) (lf 106115288670369) (lf 106115288670369)) (node (lf 1990887) (lf 116009483894820) (lf 1990887) (lf 1990887))) (node (node (lf 1417349) (lf 3457357) (lf 7010528450110397169700) (lf 1417349)) (node (lf 11142328850567259275278) (lf 83565568262160) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 8560262138234951729288) (lf 1008916274136809512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960491) (lf 6936615357632695353352) (lf 7449960491) (lf 7449960491))) (node (node (lf 12282224791) (lf 3473789) (lf 7674638261661448142890) (lf 12282224791)) (node (lf 135802505339063) (lf 954868679756480528) (lf 135802505339063) (lf 135802505339063)) (node (lf 14027448521) (lf 7527109351664846848054) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056519836713138) (lf 7010609499510527197192) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014031999119) (lf 918841536971112478) (lf 9003056046445689634876) (lf 105014031999119)) (node (lf 68723570860077) (lf 9297978751853001097240) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711884953) (lf 9298077853035035983936) (lf 16711884953) (lf 16711884953)) (node (lf 2056379) (lf 8781451897892126474254) (lf 2056379) (lf 2056379)))) (node (node (node (lf 13221798021) (lf 3391789) (lf 1071953479075741744) (lf 13221798021)) (node (lf 59926672416811) (lf 927848738507571264) (lf 59926672416811) (lf 59926672416811)) (node (lf 97926681115941660810297348) (lf 8265042151815214858270) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 950356289807319082) (lf 7315693637) (lf 7315693637))) (node (node (lf 927828394254614662) (lf 3408215) (lf 7010609514903689986084) (lf 927828394254614662)) (node (lf 32439284424723) (lf 864777994168942608) (lf 32439284424723) (lf 32439284424723)) (node (lf 12249124497688531386436) (lf 1135043453861691432) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 68726792233005) (lf 846764700003172360) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 101715094462601) (lf 105564055535632) (lf 8707908131370195288106) (lf 101715094462601)) (node (lf 66524816023607) (lf 1117005965339246608) (lf 66524816023607) (lf 66524816023607)) (node (lf 102762089264516544363790356) (lf 9298059833138968330294) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16712114405) (lf 8781587002582412951560) (lf 16712114405) (lf 16712114405))) (node (node (lf 1008911880453079192) (lf 109962102112296) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953559213) (lf 7527172385566955733016) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 9150512912042392404040) (lf 1728667) (lf 1728667)) (node (lf 1139548161054703804) (lf 8560145012202737745934) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1122313) (lf 3227961) (lf 855787294031331388) (lf 1122313)) (node (lf 11879686309) (lf 1008916280780783688) (lf 11879686309) (lf 11879686309)) (node (lf 98531217785703672605851654) (lf 9298275992726942973982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 1098994319367241776) (lf 1892455) (lf 1892455))) (node (node (lf 7748434236364146507923) (lf 3162467) (lf 7010528451209908797478) (lf 7748434236364146507923)) (node (lf 12685041829) (lf 136347495235600) (lf 12685041829) (lf 12685041829)) (node (lf 61028331806735) (lf 9150422824656682041388) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 8781388844198808289288) (lf 1957999) (lf 1957999))) (node (node (lf 3959644171) (lf 138551552344080) (lf 8560136023695180660784) (lf 3959644171)) (node (lf 12953526425) (lf 8264852997332330070040) (lf 12953526425) (lf 12953526425)) (node (lf 103367511432038938879508502) (lf 8265006138411358617658) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023655) (lf 882793497424855054) (lf 2023655) (lf 2023655))) (node (node (lf 15369347237) (lf 900827139401121836) (lf 15369347237) (lf 15369347237)) (node (lf 4362592287) (lf 9150593950447406153752) (lf 4362592287) (lf 4362592287)) (node (lf 14832804045) (lf 9298276018015710412876) (lf 14832804045) (lf 14832804045)) (node (lf 8120967233) (lf 1062937482922655764) (lf 8120967233) (lf 8120967233))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 801732003874881574) (lf 1335429)) (node (lf 57727112241161) (lf 927848737836482614) (lf 57727112241161) (lf 57727112241161)) (node (lf 35738222010417) (lf 8264916051025648255006) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 950352989393338382) (lf 843877) (lf 843877))) (node (node (lf 2885804043) (lf 3260741) (lf 6494001601647080685604) (lf 2885804043)) (node (lf 4228210703) (lf 1135020368882270286) (lf 4228210703) (lf 4228210703)) (node (lf 114912455614601) (lf 1116994970222805032) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757367775272) (lf 1098994320172548156) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1237015) (lf 3342709) (lf 8707709970787567370278) (lf 1237015)) (node (lf 1499191) (lf 1135007169977434128) (lf 1499191) (lf 1499191)) (node (lf 53331750412361) (lf 7822347323339725979692) (lf 53331750412361) (lf 53331750412361)) (node (lf 1071986469257216176) (lf 7010555456314998652936) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1810581) (lf 1135014318682636312) (lf 8707718990081450033212) (lf 1810581)) (node (lf 105015911211163) (lf 7822194189957278826520) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120901705) (lf 9298167921729048674362) (lf 8120901705) (lf 8120901705)) (node (lf 1121531563521802424) (lf 7231889366900686536718) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 1044928582776586282) (lf 2483200005)) (node (lf 3959775243) (lf 1008913531397734458) (lf 3959775243) (lf 3959775243)) (node (lf 869299194305052832) (lf 8264979101420431556638) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925315) (lf 116010826072120) (lf 1925315) (lf 1925315))) (node (node (lf 1171471) (lf 3440975) (lf 8781415881189735350308) (lf 1171471)) (node (lf 3288702993) (lf 864774695634010128) (lf 3288702993) (lf 3288702993)) (node (lf 5302231115) (lf 1008918473160097832) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 8559928836122088685576) (lf 15906726059) (lf 15906726059))) (node (node (lf 13745439023113) (lf 3342721) (lf 6936804527508742930474) (lf 13745439023113)) (node (lf 105015642841239) (lf 918844280247222288) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101206733) (lf 9150422830154240180278) (lf 15101206733) (lf 15101206733)) (node (lf 13724918087124272316500) (lf 8707709954294892953608) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 855771900802154638) (lf 1008913529518686238) (lf 8560172060188781084734) (lf 855771900802154638)) (node (lf 1423205656265465914) (lf 7600896311467144855576) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 761883) (lf 9298086860234290741312) (lf 761883) (lf 761883)) (node (lf 8389615677) (lf 7674674275065304383502) (lf 8389615677) (lf 8389615677)))) (node (node (node (lf 4764803079) (lf 3440943) (lf 855781796473192498) (lf 4764803079)) (node (lf 33538393350181) (lf 1008911880586788928) (lf 33538393350181) (lf 33538393350181)) (node (lf 112713432342661) (lf 7822338308443889827870) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 950363986388828202) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398537) (lf 3539287) (lf 8707709969688055742500) (lf 44533509398537)) (node (lf 11289920813158002606098) (lf 954849988058529808) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 13758980293) (lf 7527091331768779194412) (lf 13758980293) (lf 13758980293)) (node (lf 110016824868412175078228012) (lf 1062937482117349384) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 101715631349897) (lf 112163272884240) (lf 6936777509209513541680) (lf 101715631349897)) (node (lf 35737953443865) (lf 1135023662652096528) (lf 35737953443865) (lf 35737953443865)) (node (lf 8117540287063797563540) (lf 9150503894947532996662) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16980549845) (lf 9003056017858387312648) (lf 16980549845) (lf 16980549845))) (node (node (lf 417827) (lf 116561319460904) (lf 417827) (lf 417827)) (node (lf 139101174472877) (lf 9150485864056349065240) (lf 139101174472877) (lf 139101174472877)) (node (lf 1126020867216195738) (lf 9150593976835685220424) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 1139544861982818492) (lf 8781532962685419290638) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 40133852274697) (lf 3506491) (lf 1062952876890751036) (lf 40133852274697)) (node (lf 12684992677) (lf 927853678659469347) (lf 12684992677) (lf 12684992677)) (node (lf 15503843527) (lf 900814488306286632) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 950373882530496562) (lf 7047274535) (lf 7047274535))) (node (node (lf 1243006692703223812) (lf 3260777) (lf 6936768496512700645414) (lf 1243006692703223812)) (node (lf 16443138213) (lf 864785690750451728) (lf 16443138213) (lf 16443138213)) (node (lf 100949364644900102929465358) (lf 7600923344060025405484) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040911055) (lf 6936723444023752441864) (lf 16040911055) (lf 16040911055))) (node (node (lf 1532059) (lf 878296495538143256) (lf 8707718983484380266544) (lf 1532059)) (node (lf 1116998273120780440) (lf 819738698689347608) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1777815) (lf 7600959380553625829434) (lf 1777815) (lf 1777815)) (node (lf 8121147497) (lf 1071944681774759950) (lf 8121147497) (lf 8121147497))) (node (node (lf 6912663591) (lf 927848737165393964) (lf 6912663591) (lf 6912663591)) (node (lf 4228309023) (lf 819741997224230942) (lf 4228309023) (lf 4228309023)) (node (lf 1810637) (lf 9298167932724164952142) (lf 1810637) (lf 1810637)) (node (lf 3187075) (lf 7010609506107596963860) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 936839992696242214) (lf 1335431)) (node (lf 31338833158153) (lf 1116999922186387510) (lf 31338833158153) (lf 31338833158153)) (node (lf 11806208975238779568176) (lf 7084369466302363254814) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 942187) (lf 950362884998135822) (lf 942187) (lf 942187))) (node (node (lf 1663115) (lf 3375433) (lf 7674593222366639472676) (lf 1663115)) (node (lf 7449600039) (lf 1135023667417153620) (lf 7449600039) (lf 7449600039)) (node (lf 128106595131529) (lf 927847081589604392) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835915977) (lf 1099008065611399276) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3691241495) (lf 3424633) (lf 8707718977986822127654) (lf 3691241495)) (node (lf 93694038668630720082395158) (lf 927843783054671888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 44535388905489) (lf 8265096202707324796972) (lf 44535388905489) (lf 44535388905489)) (node (lf 1990771) (lf 6936777487219280986120) (lf 1990771) (lf 1990771))) (node (node (lf 10551960965571011592206) (lf 878296495940796446) (lf 8560172059089269456956) (lf 10551960965571011592206)) (node (lf 7010609527555859234970) (lf 6863008534118911098904) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14564368585) (lf 7822320312737077985344) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 6789194530728616263694) (lf 2056315) (lf 2056315)))) (node (node (node (lf 10000343173) (lf 3227941) (lf 801737501433020464) (lf 10000343173)) (node (lf 837764100167843978) (lf 1135014320964337722) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 581699) (lf 7527136360068471586846) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 950356289404665892) (lf 1597603) (lf 1597603))) (node (node (lf 5301854223) (lf 3244369) (lf 7010555471708161441828) (lf 5301854223)) (node (lf 35737416605737) (lf 954846689523597328) (lf 35737416605737) (lf 35737416605737)) (node (lf 15772278987) (lf 1008919572671741992) (lf 15772278987) (lf 15772278987)) (node (lf 16846250155) (lf 6936642379230459625480) (lf 16846250155) (lf 16846250155))) (node (node (lf 10330573028832560988180) (lf 10939072528) (lf 7010609518202224869418) (lf 10330573028832560988180)) (node (lf 9076653869361651925158) (lf 1117002666804314128) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 696403) (lf 7600923349557583544374) (lf 696403) (lf 696403)) (node (lf 16712114419) (lf 7674701293364533772296) (lf 16712114419) (lf 16712114419))) (node (node (lf 15100813471) (lf 94568939094056) (lf 15100813471) (lf 15100813471)) (node (lf 106115557187757) (lf 9297996766251510611992) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007643) (lf 9150593972437638709312) (lf 1007643) (lf 1007643)) (node (lf 8389369917) (lf 7010609502809062080526) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 11208302727) (lf 3162419) (lf 1098976176351641650) (lf 11208302727)) (node (lf 90673421238059478307651620) (lf 1135012670153392192) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8412670172896167502018) (lf 8265069173412979130398) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 1062965521945559082) (lf 15638241445) (lf 15638241445))) (node (node (lf 1225023082331250696) (lf 3318163) (lf 8707718976887310499876) (lf 1225023082331250696)) (node (lf 16308953267) (lf 94560953106448) (lf 16308953267) (lf 16308953267)) (node (lf 15906513101) (lf 9150404810258172526636) (lf 15906513101) (lf 15906513101)) (node (lf 15906726061) (lf 6272631650169745866760) (lf 15906726061) (lf 15906726061))) (node (node (lf 6789122479188201341064) (lf 116561319460880) (lf 7674674293757002055728) (lf 6789122479188201341064)) (node (lf 11511056563710617518104) (lf 711652306692849688) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 729159) (lf 9298113876334496874550) (lf 729159) (lf 729159)) (node (lf 8121147447) (lf 6936642382528994508814) (lf 8121147447) (lf 8121147447))) (node (node (lf 1466531) (lf 138549404860456) (lf 1466531) (lf 1466531)) (node (lf 2072765) (lf 8265060162915189489688) (lf 2072765) (lf 2072765)) (node (lf 8389402717) (lf 8265069198701746569292) (lf 8389402717) (lf 8389402717)) (node (lf 16779231470) (lf 738678309751390228) (lf 16779231470) (lf 16779231470)))) (node (node (node (lf 79791760605869319544422404) (lf 3277117) (lf 1044939577892864062) (lf 79791760605869319544422404)) (node (lf 4228259883) (lf 954875282128011340) (lf 4228259883) (lf 4228259883)) (node (lf 1646665) (lf 1008900880973791272) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 950362887816708152) (lf 15638257863) (lf 15638257863))) (node (node (lf 1243039678253408260) (lf 3195245) (lf 8560081975002093977638) (lf 1243039678253408260)) (node (lf 12416491669) (lf 954857684640038928) (lf 12416491669) (lf 12416491669)) (node (lf 114912858267791) (lf 9298023798844391161900) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040960233) (lf 8707610875103090622472) (lf 16040960233) (lf 16040960233))) (node (node (lf 12550627475) (lf 878304192119652376) (lf 9003074054247129382960) (lf 12550627475)) (node (lf 33539064487979) (lf 918817891967893528) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023623) (lf 9298059835337991585850) (lf 2023623) (lf 2023623)) (node (lf 8121131065) (lf 6936714440123032567822) (lf 8121131065) (lf 8121131065))) (node (node (lf 126455045701766) (lf 1008900885470511148) (lf 126455045701766) (lf 126455045701766)) (node (lf 106115691372703) (lf 918821190502776862) (lf 106115691372703) (lf 106115691372703)) (node (lf 778271) (lf 9298276022413756923988) (lf 778271) (lf 778271)) (node (lf 3260675) (lf 801730904363253796) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 936838893184614436) (lf 155653)) (node (lf 22542605918217) (lf 1135001675037114412) (lf 22542605918217) (lf 22542605918217)) (node (lf 12819292319) (lf 1134993975837786142) (lf 12819292319) (lf 12819292319)) (node (lf 123709890896033) (lf 950356287525617672) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 83572078723204) (lf 3440961) (lf 1044949473497514064) (lf 83572078723204)) (node (lf 7449485351) (lf 1135019267223158860) (lf 7449485351) (lf 7449485351)) (node (lf 57729796874249) (lf 1008906378532012072) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266164902) (lf 950367286131720252) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268876933) (lf 3285391) (lf 8560118003799113007142) (lf 10268876933)) (node (lf 16443220117) (lf 864791188308672528) (lf 16443220117) (lf 16443220117)) (node (lf 1071971074416656526) (lf 9150485875051465343020) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16040730801) (lf 7010528434717234380808) (lf 16040730801) (lf 16040730801))) (node (node (lf 1548443) (lf 927848735823216664) (lf 7674701319752812838968) (lf 1548443)) (node (lf 94905178124558541550665770) (lf 1134990677302902808) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288981) (lf 7822347331036307374138) (lf 6510288981) (lf 6510288981)) (node (lf 136905775456441) (lf 6936723447322287325198) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1335443) (lf 3473689) (lf 792727003643379754) (lf 1335443)) (node (lf 57727649128457) (lf 900822190994817082) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691323553) (lf 9150404802561591132190) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876163) (lf 950356288330924052) (lf 1876163) (lf 1876163))) (node (node (lf 13624500363) (lf 3375437) (lf 6494019616045590200356) (lf 13624500363)) (node (lf 11142328842870677880846) (lf 1135043456478969976) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 8560262142083443769540) (lf 918844280247222312) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1117020816129425608) (lf 6493893499862860808200) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 10671546515) (lf 3219847) (lf 6936768498711723900970) (lf 10671546515)) (node (lf 101717107957927) (lf 900825483422728208) (lf 101717107957927) (lf 101717107957927)) (node (lf 12396644407632368042000) (lf 9298276000423524368428) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16443662515) (lf 8707691939896383438856) (lf 16443662515) (lf 16443662515))) (node (node (lf 105014166282391) (lf 878307491057238046) (lf 8781587031169715273788) (lf 105014166282391)) (node (lf 1548349) (lf 7822239225953552613400) (lf 1548349) (lf 1548349)) (node (lf 15101272217) (lf 7822338327135587500096) (lf 15101272217) (lf 15101272217)) (node (lf 16980598971) (lf 8781442890692871716878) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1613957) (lf 3457321) (lf 936845490254381104) (lf 1613957)) (node (lf 1417261) (lf 918839888039215168) (lf 1417261) (lf 1417261)) (node (lf 46734412161093) (lf 9298023791147809767454) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 950362886608748582) (lf 7047258181) (lf 7047258181))) (node (node (lf 113259295359110) (lf 3473749) (lf 7674674287159932289060) (lf 113259295359110)) (node (lf 12953460909) (lf 774706000279355408) (lf 12953460909) (lf 12953460909)) (node (lf 59928820162629) (lf 1135023662652096552) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478765) (lf 792721504474628104) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 101715094462613) (lf 107214597963792) (lf 8781496949281563050026) (lf 101715094462613)) (node (lf 1515577) (lf 1135019264605519888) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 7527172402059630149686) (lf 1744981) (lf 1744981)) (node (lf 139104933028053) (lf 9002893888271801679880) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15100813465) (lf 107214866432040) (lf 15100813465) (lf 15100813465)) (node (lf 12685107373) (lf 8265006119719660945432) (lf 12685107373) (lf 12685107373)) (node (lf 1810587) (lf 9150503904843137646664) (lf 1810587) (lf 1810587)) (node (lf 139104664527069) (lf 8781496933888400261134) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 11208417415) (lf 3473719) (lf 1044936279357980728) (lf 11208417415)) (node (lf 11611234469) (lf 927851487487967304) (lf 11611234469) (lf 11611234469)) (node (lf 1630279) (lf 9298113863140357341214) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 950362887279837232) (lf 16443547813) (lf 16443547813))) (node (node (lf 12013707411) (lf 3490145) (lf 9003074047650059616292) (lf 12013707411)) (node (lf 12416606373) (lf 113254932480016) (lf 12416606373) (lf 12416606373)) (node (lf 1695823) (lf 7600896322462261133356) (lf 1695823) (lf 1695823)) (node (lf 16980484269) (lf 7674584199774221926408) (lf 16980484269) (lf 16980484269))) (node (node (lf 7969822190145161560200) (lf 136347495456784) (lf 7010609521500759752752) (lf 7969822190145161560200)) (node (lf 16711622839) (lf 7379409281792660979736) (lf 16711622839) (lf 16711622839)) (node (lf 974919) (lf 7527136375461634375738) (lf 974919) (lf 974919)) (node (lf 16712130743) (lf 828750301896310798) (lf 16712130743) (lf 16712130743))) (node (node (lf 10773348921001831055364) (lf 864785697394393132) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 35738356244511) (lf 8265096191712208519192) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101305037) (lf 9298113888429124780108) (lf 15101305037) (lf 15101305037)) (node (lf 8389599329) (lf 828750302298963988) (lf 8389599329) (lf 8389599329))))) (node (node (node (node (lf 1106053) (lf 3408145) (lf 1098968479770247204) (lf 1106053)) (node (lf 57727649128487) (lf 864791194952532022) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356260913) (lf 7527046288075924013086) (lf 35738356260913) (lf 35738356260913)) (node (lf 123709823844512) (lf 1062965519663857672) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 109961364447366) (lf 3178821) (lf 1071986464424575084) (lf 109961364447366)) (node (lf 4228210727) (lf 1008919579315667022) (lf 4228210727) (lf 4228210727)) (node (lf 99135754527527676485861384) (lf 900822184887795752) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282196222757368004680) (lf 1062952873400885308) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1220741) (lf 3228021) (lf 7231970444888118886438) (lf 1220741)) (node (lf 1098981675520901268) (lf 954863182198259728) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 44535523156041) (lf 8265060173910305767468) (lf 44535523156041) (lf 44535523156041)) (node (lf 15638077617) (lf 9002776794681489833992) (lf 15638077617) (lf 15638077617))) (node (node (lf 1810593) (lf 1116982327987077144) (lf 9003074058645175894072) (lf 1810593)) (node (lf 105015911276715) (lf 7379472332187444281368) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288969) (lf 9150539925943575281722) (lf 6510288969) (lf 6510288969)) (node (lf 136904835801273) (lf 6789167509130851991566) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 855777398426681386) (lf 1409359877)) (node (lf 1400875) (lf 927848738104918074) (lf 1400875) (lf 1400875)) (node (lf 7121298999747529801888) (lf 7527109338470707314718) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1892547) (lf 116009886548010) (lf 1892547) (lf 1892547))) (node (node (lf 1679493) (lf 3490125) (lf 7674611236765148987428) (lf 1679493)) (node (lf 1450033) (lf 774702701744422928) (lf 1450033) (lf 1450033)) (node (lf 8560262142083443769480) (lf 1117002666804314152) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040960235) (lf 7010402333927667777544) (lf 16040960235) (lf 16040960235))) (node (node (lf 12282159239) (lf 3506557) (lf 8560081977201117233194) (lf 12282159239)) (node (lf 101717107859607) (lf 1008911876090232848) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206735) (lf 7600896327959819272246) (lf 15101206735) (lf 15101206735)) (node (lf 2007157) (lf 7231970428395444469768) (lf 2007157) (lf 2007157))) (node (node (lf 720663361889681550) (lf 927848736225869854) (lf 8781713131959281877052) (lf 720663361889681550)) (node (lf 68723839311917) (lf 7084387477402337886232) (lf 68723839311917) (lf 68723839311917)) (node (lf 9150593986187708924056) (lf 7822347334334842257472) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 16846315707) (lf 6936804512115580141582) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1105927) (lf 3457325) (lf 1098975076840013872) (lf 1105927)) (node (lf 33538124898341) (lf 954868685058244672) (lf 33538124898341) (lf 33538124898341)) (node (lf 97926681115943859833552900) (lf 9150485867354883948574) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 950357389318963242) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854089) (lf 3424599) (lf 7231970443788607258660) (lf 26939175854089)) (node (lf 63225878470707) (lf 900806791724777488) (lf 63225878470707) (lf 63225878470707)) (node (lf 12249124504285802504266) (lf 6863008545114027376684) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13429788191944845590604) (lf 882793497022201864) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 88520954912905) (lf 107215269134352) (lf 9003056036550084984874) (lf 88520954912905)) (node (lf 31339772715033) (lf 1135020364117164048) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974726248130400632852) (lf 7600977392753112088630) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114389) (lf 9002947931467330224136) (lf 16712114389) (lf 16712114389))) (node (node (lf 303139) (lf 109964249595944) (lf 303139) (lf 303139)) (node (lf 1581245) (lf 7600959361861928157208) (lf 1581245) (lf 1581245)) (node (lf 2056395) (lf 9298086864632337252424) (lf 2056395) (lf 2056395)) (node (lf 1139548161054572732) (lf 8781505941087655018510) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 13745036271623) (lf 3277113) (lf 882808891795603516) (lf 13745036271623)) (node (lf 130304007577765) (lf 1117002671837872200) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893181639) (lf 819749693805658152) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 950360688390766642) (lf 7449944167) (lf 7449944167))) (node (node (lf 1220629) (lf 3309923) (lf 8707628905994274553894) (lf 1220629)) (node (lf 12685041813) (lf 138546786926608) (lf 12685041813) (lf 12685041813)) (node (lf 61028197556239) (lf 9297996777246626889772) (lf 61028197556239) (lf 61028197556239)) (node (lf 1958123) (lf 6272640657369000624136) (lf 1958123) (lf 1958123))) (node (node (lf 1302683) (lf 878288798956634136) (lf 8707709976285125509168) (lf 1302683)) (node (lf 16711688377) (lf 9150296712871999160344) (lf 16711688377) (lf 16711688377)) (node (lf 1777875) (lf 9150449853951027707962) (lf 1777875) (lf 1777875)) (node (lf 2023607) (lf 936836692953399310) (lf 2023607) (lf 2023607))) (node (node (lf 1026915284114751620) (lf 918828892922937388) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4228341815) (lf 9298167903037351002136) (lf 4228341815) (lf 4228341815)) (node (lf 16980353237) (lf 9150539936938691559502) (lf 16980353237) (lf 16980353237)) (node (lf 211114555015232) (lf 1098966279941685268) (lf 211114555015232) (lf 211114555015232))))) (node (node (node (node (lf 1597573) (lf 3522833) (lf 828753601639153702) (lf 1597573)) (node (lf 31339370061861) (lf 1008906383028650038) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362575929) (lf 9150359766565317345310) (lf 4362575929) (lf 4362575929)) (node (lf 876645) (lf 950356287928270862) (lf 876645) (lf 876645))) (node (node (lf 1171595) (lf 3293509) (lf 6789149506826970382372) (lf 1171595)) (node (lf 7449600043) (lf 1008922877850550356) (lf 7449600043) (lf 7449600043)) (node (lf 128107132035269) (lf 1135009369000722472) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282196222757233557544) (lf 1062965523690389572) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 2080579607) (lf 3252619) (lf 8781496947082539794470) (lf 2080579607)) (node (lf 31339772796967) (lf 864793387331960848) (lf 31339772796967) (lf 31339772796967)) (node (lf 44535523123217) (lf 8265069181109560524844) (lf 44535523123217) (lf 44535523123217)) (node (lf 130857723101360) (lf 7674638242969750470664) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1810621) (lf 89620801191966) (lf 8781505966376422457404) (lf 1810621)) (node (lf 138001528610987) (lf 8264916047727113371672) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973286937) (lf 9298276008120105762874) (lf 5973286937) (lf 5973286937)) (node (lf 9187586568371679461560) (lf 8707628892800135020558) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 4630683653) (lf 3522847) (lf 1062942981286101034) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 1116994973108994106) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 869299194036617376) (lf 9150422816960100646942) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925283) (lf 116011094507580) (lf 1925283) (lf 1925283))) (node (node (lf 2080514063) (lf 3457359) (lf 9002776810074652622884) (lf 2080514063)) (node (lf 4362477609) (lf 900803493189845008) (lf 4362477609) (lf 4362477609)) (node (lf 5302214667) (lf 1117004865827602472) (lf 5302214667) (lf 5302214667)) (node (lf 16846282987) (lf 8707502788712033533960) (lf 16846282987) (lf 16846282987))) (node (node (lf 31337759285257) (lf 89620398407696) (lf 8560118005998136262698) (lf 31337759285257)) (node (lf 135802505322675) (lf 927851479636181008) (lf 135802505322675) (lf 135802505322675)) (node (lf 15101206729) (lf 9297996782744185028662) (lf 15101206729) (lf 15101206729)) (node (lf 13724936101522781798484) (lf 8781496930589865377800) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 855771350710796430) (lf 1116999920575774750) (lf 8560226103384309628990) (lf 855771350710796430)) (node (lf 1423205656064114732) (lf 7822257240352062128152) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 680011) (lf 8265096213702441074752) (lf 680011) (lf 680011)) (node (lf 8389566573) (lf 8560117990604973473806) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 2617368583) (lf 3457327) (lf 882803394237464626) (lf 2617368583)) (node (lf 59926672416805) (lf 1008913531800387648) (lf 59926672416805) (lf 59926672416805)) (node (lf 125908377215173) (lf 8265060166213724373022) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 950367284923760682) (lf 15906709733) (lf 15906709733))) (node (node (lf 1225023080250851336) (lf 3359067) (lf 8781496945983028166692) (lf 1225023080250851336)) (node (lf 11289920815357025861650) (lf 1008893184392282128) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 15906480331) (lf 7600878308063751618604) (lf 15906480331) (lf 15906480331)) (node (lf 13429788191944442740780) (lf 1071944681372106760) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 119307817394313) (lf 113260637044752) (lf 6936804530807277813808) (lf 119307817394313)) (node (lf 66524816023593) (lf 1117015860944044048) (lf 66524816023593) (lf 66524816023593)) (node (lf 9003002018649834406036) (lf 9298077847537477845046) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443547861) (lf 9003074032256896827400) (lf 16443547861) (lf 16443547861))) (node (node (lf 1351843) (lf 123156241842216) (lf 1351843) (lf 1351843)) (node (lf 16980123837) (lf 9298059816646293913624) (lf 16980123837) (lf 16980123837)) (node (lf 1810525) (lf 9298167929425630068808) (lf 1810525) (lf 1810525)) (node (lf 16846348479) (lf 8560226076996030562318) (lf 16846348479) (lf 16846348479)))) (node (node (node (lf 40134926016521) (lf 3178813) (lf 1071960076145508412) (lf 40134926016521)) (node (lf 15906218149) (lf 927853684363739212) (lf 15906218149) (lf 15906218149)) (node (lf 13893165191) (lf 918828887084204072) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 1044951123972915250) (lf 7449927719) (lf 7449927719))) (node (node (lf 10182981044251920580612) (lf 3309929) (lf 7010555472807673069606) (lf 10182981044251920580612)) (node (lf 16443138197) (lf 900814488306286608) (lf 16443138197) (lf 16443138197)) (node (lf 100949364644900102929432590) (lf 7822284272944942678060) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1958095) (lf 7010510420318724866056) (lf 1958095) (lf 1958095))) (node (node (lf 10671579283) (lf 819744752580083736) (lf 8560226095687728234544) (lf 10671579283)) (node (lf 1531963) (lf 837753097467265048) (lf 1531963) (lf 1531963)) (node (lf 1728711) (lf 7822320309438543102010) (lf 1728711) (lf 1728711)) (node (lf 8121147449) (lf 1098966279539032078) (lf 8121147449) (lf 8121147449))) (node (node (lf 88859811120682653817520134) (lf 954857689941966892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691405495) (lf 837756396002148382) (lf 106115691405495) (lf 106115691405495)) (node (lf 2072797) (lf 9298276019115222040654) (lf 2072797) (lf 2072797)) (node (lf 3219847) (lf 747687708834709540) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597575) (lf 3326229) (lf 1044926383753330726) (lf 1597575)) (node (lf 57728185999397) (lf 1135007172595253302) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691421881) (lf 7379517371482252951582) (lf 106115691421881) (lf 106115691421881)) (node (lf 106994141370981130044981282) (lf 1044951121556996110) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10403045515) (lf 3408201) (lf 8560036937906308562980) (lf 10403045515)) (node (lf 7449403407) (lf 1117015863829921888) (lf 7449403407) (lf 7449403407)) (node (lf 128107668971721) (lf 954868679756480552) (lf 128107668971721) (lf 128107668971721)) (node (lf 16712016101) (lf 720654014831771656) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268893331) (lf 3449251) (lf 8560226090190170095654) (lf 10268893331)) (node (lf 93696104730989123407855654) (lf 954865381221548048) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53331750395921) (lf 9150539918246993887276) (lf 53331750395921) (lf 53331750395921)) (node (lf 7986913395) (lf 7674647250169005228040) (lf 7986913395) (lf 7986913395))) (node (node (lf 10551960982613777399830) (lf 819744752982736926) (lf 8707746011679214305340) (lf 10551960982613777399830)) (node (lf 9224227824150620029098) (lf 7084369463003828371480) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885013) (lf 8265042170506912530496) (lf 16711885013) (lf 16711885013)) (node (lf 8389615675) (lf 6936768483318561112078) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11074084997) (lf 3260709) (lf 828759099197292592) (lf 11074084997)) (node (lf 1053944578930204834) (lf 900825483422728227) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1614019) (lf 7600923336363444011038) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 950362886474530852) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113810124955787) (lf 3293521) (lf 7674638258362913259556) (lf 113810124955787)) (node (lf 26941055115281) (lf 1008889885857349648) (lf 26941055115281) (lf 26941055115281)) (node (lf 13893197963) (lf 1117005965339246632) (lf 13893197963) (lf 13893197963)) (node (lf 15772246187) (lf 7674512142180183867400) (lf 15772246187) (lf 15772246187))) (node (node (lf 84628054252196339615170568) (lf 13086556176) (lf 7231970447087142141994) (lf 84628054252196339615170568)) (node (lf 9076653869361651925142) (lf 1135017065582231568) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1745107) (lf 7822284278442500816950) (lf 1745107) (lf 1745107)) (node (lf 139104664576213) (lf 8560145008904202862600) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 106113677910169) (lf 107213926793256) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953559227) (lf 7379562404179991855128) (lf 12953559227) (lf 12953559227)) (node (lf 104576584825608356753915930) (lf 9298167925027583557696) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329366077) (lf 7231970431693979353102) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 13355786375) (lf 3309875) (lf 846777895753318456) (lf 13355786375)) (node (lf 11068532865974057410602) (lf 1135014321366990912) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7822338331541218279556) (lf 9150512888952648220702) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 1071972721200316458) (lf 16443613413) (lf 16443613413))) (node (node (lf 1204243) (lf 3375457) (lf 8560226089090658467876) (lf 1204243)) (node (lf 12550824083) (lf 102258474024976) (lf 12550824083) (lf 12550824083)) (node (lf 14832738501) (lf 9297978762848117375020) (lf 14832738501) (lf 14832738501)) (node (lf 16980484325) (lf 6493992579054663139336) (lf 16980484325) (lf 16980484325))) (node (node (lf 7969714099905612644488) (lf 123156241842192) (lf 8560118009296671146032) (lf 7969714099905612644488)) (node (lf 11511308769138242404392) (lf 6346391613663047041048) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 974937) (lf 9150593966940080570422) (lf 974937) (lf 974937)) (node (lf 7986798647) (lf 738678309348737038) (lf 7986798647) (lf 7986798647))) (node (node (lf 1351717) (lf 138551552344104) (lf 1351717) (lf 1351717)) (node (lf 16980091053) (lf 9150503878454858579992) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 9150512914241415659596) (lf 6241820749) (lf 6241820749)) (node (lf 16779231422) (lf 747685509006147604) (lf 16779231422) (lf 16779231422)))) (node (node (node (lf 79791760605869320014209030) (lf 3326269) (lf 1062953976402378814) (lf 79791760605869320014209030)) (node (lf 3288686607) (lf 954875284275494988) (lf 3288686607) (lf 3288686607)) (node (lf 57729259987013) (lf 1116987273641295912) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 950367285863284792) (lf 15638257831) (lf 15638257831))) (node (node (lf 10268876947) (lf 3244397) (lf 6936777503711955402790) (lf 10268876947)) (node (lf 16443187365) (lf 1008900880973791248) (lf 16443187365) (lf 16443187365)) (node (lf 131405666967695) (lf 7527172396562072010796) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040960209) (lf 8781397851398063046664) (lf 16040960209) (lf 16040960209))) (node (node (lf 12550627467) (lf 864780748853870616) (lf 8560136028093227171896) (lf 12550627467)) (node (lf 33539064422427) (lf 927825091356852248) (lf 33539064422427) (lf 33539064422427)) (node (lf 1630359) (lf 7600977394952135344186) (lf 1630359) (lf 1630359)) (node (lf 66528306077753) (lf 7010501416418004992014) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1035927981061849222) (lf 1008900880973979692) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575607) (lf 927828389891735582) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 9298276029010826690656) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 828752502127525924) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 1044925284241702948) (lf 155655)) (node (lf 57727112241189) (lf 1135014320024813612) (lf 57727112241189) (lf 57727112241189)) (node (lf 864796144299327646) (lf 6715389548831227346974) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123709622460577) (lf 950357387037261832) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 900803497552822404) (lf 3473729) (lf 1062963872007028816) (lf 900803497552822404)) (node (lf 4228259855) (lf 1135019269370642508) (lf 4228259855) (lf 4228259855)) (node (lf 99135754527527676485877828) (lf 1116992771199516712) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1908841) (lf 950373883201585212) (lf 1908841) (lf 1908841))) (node (node (lf 1253525) (lf 3482023) (lf 8707691956389057855526) (lf 1253525)) (node (lf 16443023509) (lf 900819985864507408) (lf 16443023509) (lf 16443023509)) (node (lf 1071971074416623758) (lf 9298059827641410191404) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 15906709713) (lf 7674611221371986198536) (lf 15906709713) (lf 15906709713))) (node (node (lf 1319061) (lf 954870333587488792) (lf 7674728341350577111096) (lf 1319061)) (node (lf 94905178124558541550600218) (lf 6715389545532692463640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385289) (lf 9150512904345811009594) (lf 5973385289) (lf 5973385289)) (node (lf 136905641238745) (lf 7010510423617259749390) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1597587) (lf 3490073) (lf 801734202898137130) (lf 1597587)) (node (lf 57728185999369) (lf 900827140340645946) (lf 57728185999369) (lf 57728185999369)) (node (lf 106115557171377) (lf 9297978755151535980574) (lf 106115557171377) (lf 106115557171377)) (node (lf 1876131) (lf 950362885400789012) (lf 1876131) (lf 1876131))) (node (node (lf 1417355) (lf 3391821) (lf 6789167521225479897124) (lf 1417355)) (node (lf 11142328850567661961230) (lf 1135043458626453624) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 7969930299079227113608) (lf 927851479636181032) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449976939) (lf 6567680476157833232392) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159251) (lf 3391869) (lf 7010555475006696325162) (lf 12282159251)) (node (lf 105015777091751) (lf 918839882200645648) (lf 105015777091751) (lf 105015777091751)) (node (lf 114912858317001) (lf 7084387493895012302902) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880243) (lf 8781478916191355863048) (lf 16577880243) (lf 16577880243))) (node (node (lf 105014166282383) (lf 900809546275553310) (lf 8707908141265799938108) (lf 105014166282383)) (node (lf 35738222026797) (lf 8264961083723387158552) (lf 35738222026797) (lf 35738222026797)) (node (lf 16711885001) (lf 8265060184905422045248) (lf 16711885001) (lf 16711885001)) (node (lf 2056435) (lf 9002803819577788989454) (lf 2056435) (lf 2056435)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 1044931881311469616) (lf 11074183301)) (node (lf 26941055131685) (lf 918841539252813888) (lf 26941055131685) (lf 26941055131685)) (node (lf 55531042086981) (lf 7527172388865490616350) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 1062965521677123622) (lf 7047258149) (lf 7047258149))) (node (node (lf 113260302033034) (lf 3539285) (lf 8560118002699601379364) (lf 113260302033034)) (node (lf 12886352044) (lf 819741997224149008) (lf 12886352044) (lf 12886352044)) (node (lf 100344827939109294114947140) (lf 1117015860944044072) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792429613) (lf 801728703729385480) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 88520954929289) (lf 102265520603152) (lf 9002857878166480322602) (lf 88520954929289)) (node (lf 35737953558569) (lf 954876376337989648) (lf 35737953558569) (lf 35737953558569)) (node (lf 64327135043605) (lf 7600959378354602573878) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980582645) (lf 8560226073697495678984) (lf 16980582645) (lf 16980582645))) (node (node (lf 15101075617) (lf 105564055535656) (lf 15101075617) (lf 15101075617)) (node (lf 139100906021037) (lf 9150449835259330035736) (lf 139100906021037) (lf 139100906021037)) (node (lf 1728715) (lf 9298077857433082495048) (lf 1728715) (lf 1728715)) (node (lf 139104664395965) (lf 9002857862773317533710) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 1062950677867495480) (lf 13356032135)) (node (lf 130303739125925) (lf 954873085252239432) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302198343) (lf 9150593953745941037086) (lf 5302198343) (lf 5302198343)) (node (lf 15369543845) (lf 950367285326413872) (lf 15369543845) (lf 15369543845))) (node (node (lf 12013723795) (lf 3514795) (lf 6494019617145101828134) (lf 12013723795)) (node (lf 12416606357) (lf 116553870016528) (lf 12416606357) (lf 12416606357)) (node (lf 44535523139655) (lf 7822257251347178405932) (lf 44535523139655) (lf 44535523139655)) (node (lf 15906480301) (lf 8560027915313891016712) (lf 15906480301) (lf 15906480301))) (node (node (lf 1269787) (lf 136352529055760) (lf 7231970450385677025328) (lf 1269787)) (node (lf 136902151184567) (lf 7526983234382605828120) (lf 136902151184567) (lf 136902151184567)) (node (lf 581655) (lf 7600923351756606799930) (lf 581655) (lf 581655)) (node (lf 2023667) (lf 846764700405825550) (lf 2023667) (lf 2023667))) (node (node (lf 10773348923200854310916) (lf 878307491996762156) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362592311) (lf 9150539907251877609496) (lf 4362592311) (lf 4362592311)) (node (lf 16980386013) (lf 9150593979034708475980) (lf 16980386013) (lf 16980386013)) (node (lf 8389599297) (lf 846764700808478740) (lf 8389599297) (lf 8389599297))))) (node (node (node (node (lf 1138821) (lf 3440913) (lf 765703206855852070) (lf 1138821)) (node (lf 31338833174537) (lf 878307492667850806) (lf 31338833174537) (lf 31338833174537)) (node (lf 4362592317) (lf 7600833264370896437278) (lf 4362592317) (lf 4362592317)) (node (lf 123709823778976) (lf 1098994316682887176) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 109961364447364) (lf 3195205) (lf 1099008062188847212) (lf 109961364447364)) (node (lf 2886000655) (lf 1117005970372755534) (lf 2886000655) (lf 2886000655)) (node (lf 128106595147973) (lf 927843783054671912) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757368004648) (lf 1062965523153518652) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 14295408773) (lf 3277173) (lf 7674692302657953431590) (lf 14295408773)) (node (lf 1098981675118133396) (lf 1008906378532012048) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 53331750412365) (lf 9150503889449974857772) (lf 53331750412365) (lf 53331750412365)) (node (lf 130857723298000) (lf 6789194527430081380360) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 14832607393) (lf 1116999920173121560) (lf 7231979464182001549372) (lf 14832607393)) (node (lf 105015911276699) (lf 7527046284777389129752) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120967257) (lf 9298113878533520130106) (lf 8120967257) (lf 8120967257)) (node (lf 1121531563521933528) (lf 6936741461720796839950) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 882798996190953514) (lf 2483101701)) (node (lf 3959791659) (lf 954870335869190202) (lf 3959791659) (lf 3959791659)) (node (lf 869299194305118384) (lf 7600896314765679738910) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 116010289201200) (lf 1892515) (lf 1892515))) (node (node (lf 1679533) (lf 3359055) (lf 8560054952304818077732) (lf 1679533)) (node (lf 3288703017) (lf 819738698689216528) (lf 3288703017) (lf 3288703017)) (node (lf 8560262142083443753096) (lf 1135017065582231592) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16846266603) (lf 7231763262812585050120) (lf 16846266603) (lf 16846266603))) (node (node (lf 6715326495144419672198) (lf 3383707) (lf 8707655929791062081578) (lf 6715326495144419672198)) (node (lf 135802102669479) (lf 1116998268757737488) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556937) (lf 7822257256844736544822) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727597867093) (lf 7674692286165279014920) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 855771900802187414) (lf 954870333990141982) (lf 9003074060844199149628) (lf 855771900802187414)) (node (lf 1423172670715281452) (lf 7379535382582227583000) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 761939) (lf 8265069192104676802624) (lf 761939) (lf 761939)) (node (lf 16846250171) (lf 7010591488410552565774) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1006706695) (lf 3506477) (lf 828760198708920370) (lf 1006706695)) (node (lf 59926403964965) (lf 954870336271843392) (lf 59926403964965) (lf 59926403964965)) (node (lf 117111747322053) (lf 9298059819944828796958) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 950360687853895722) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898505) (lf 3473751) (lf 7674692301558441803812) (lf 44531361898505)) (node (lf 11289668611578869858322) (lf 918821190502694928) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 12249124504285802504260) (lf 7084369473998944649260) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13429788191944845590572) (lf 936836692550746120) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 101715094446217) (lf 109964249595920) (lf 8781713122063677227050) (lf 101715094446217)) (node (lf 66524279136297) (lf 1008922871206674448) (lf 66524279136297) (lf 66524279136297)) (node (lf 134704470204565) (lf 7822338321638029361206) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664461525) (lf 8707908112678497615880) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 319523) (lf 112163272884264) (lf 319523) (lf 319523)) (node (lf 16980123837) (lf 7822320290746845429784) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 9150539933640156676168) (lf 1663131) (lf 1663131)) (node (lf 1139548160517701820) (lf 9002866869972572291086) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 13745036271621) (lf 3391803) (lf 936852087324147772) (lf 13745036271621)) (node (lf 12685025453) (lf 1135017068199903304) (lf 12685025453) (lf 12685025453)) (node (lf 15503794375) (lf 837764092583575592) (lf 15503794375) (lf 15503794375)) (node (lf 7986815079) (lf 950362887414054962) (lf 7986815079) (lf 7986815079))) (node (node (lf 46730922074131) (lf 3342691) (lf 6567833615037838524454) (lf 46730922074131)) (node (lf 16443220147) (lf 819749693805658128) (lf 16443220147) (lf 16443220147)) (node (lf 100949364644900102929465414) (lf 7379562415175108132908) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943823) (lf 6494001586253917896712) (lf 16040943823) (lf 16040943823))) (node (node (lf 1269907) (lf 107212584583192) (lf 8781496952580097933360) (lf 1269907)) (node (lf 16711622809) (lf 9297870665461944008728) (lf 16711622809) (lf 16711622809)) (node (lf 1777863) (lf 9298023806540972556346) (lf 1777863) (lf 1777863)) (node (lf 2039929) (lf 1044923084010487822) (lf 2039929) (lf 2039929))) (node (node (lf 1368103) (lf 918841537910636588) (lf 1368103) (lf 1368103)) (node (lf 34638576148511) (lf 9298275989428408090648) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810645) (lf 9298113889528636407886) (lf 1810645) (lf 1810645)) (node (lf 211114554818624) (lf 6936723450620822208532) (lf 211114554818624) (lf 211114554818624))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 846768000148668454) (lf 1138823)) (node (lf 26940786647049) (lf 1008913531129298998) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362575921) (lf 9297933719155262193694) (lf 4362575921) (lf 4362575921)) (node (lf 876647) (lf 950357387439915022) (lf 876647) (lf 876647))) (node (node (lf 1269899) (lf 3342661) (lf 6936723459416915230756) (lf 1269899)) (node (lf 7449436175) (lf 1117009268907638868) (lf 7449436175) (lf 7449436175)) (node (lf 114912455598217) (lf 900825483422728232) (lf 114912455598217) (lf 114912455598217)) (node (lf 16712016103) (lf 1062977069569114216) (lf 16712016103) (lf 16712016103))) (node (node (lf 1677910023) (lf 3375481) (lf 9002857875967457067046) (lf 1677910023)) (node (lf 34638441930791) (lf 900822184887795728) (lf 34638441930791) (lf 34638441930791)) (node (lf 53331750412305) (lf 9150512896649229615148) (lf 53331750412305) (lf 53331750412305)) (node (lf 130857454665904) (lf 8560081958509419560968) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 990895282853200020) (lf 107212987236382) (lf 9002866895261339729980) (lf 990895282853200020)) (node (lf 102816351084699) (lf 9150359763266782461976) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120901657) (lf 7527172407557188288576) (lf 8120901657) (lf 8120901657)) (node (lf 1121531562716496056) (lf 8781415869095107444750) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 4630814725) (lf 3178789) (lf 1071950180540858410) (lf 4630814725)) (node (lf 102815948431499) (lf 1116999922454822970) (lf 102815948431499) (lf 102815948431499)) (node (lf 869298094524989600) (lf 9297996769550045495326) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1990851) (lf 127557510103144) (lf 1990851) (lf 1990851))) (node (node (lf 43432789811215) (lf 3490127) (lf 6789194542823244169252) (lf 43432789811215)) (node (lf 3288670225) (lf 918817891967762448) (lf 3288670225) (lf 3288670225)) (node (lf 13893214411) (lf 1135019264605519912) (lf 13893214411) (lf 13893214411)) (node (lf 16040943819) (lf 8781289765007005958152) (lf 16040943819) (lf 16040943819))) (node (node (lf 10330428896601853558792) (lf 107212584452112) (lf 8707691958588081111082) (lf 10330428896601853558792)) (node (lf 135802505322663) (lf 954873077803057168) (lf 135802505322663) (lf 135802505322663)) (node (lf 1008921229322191048) (lf 7379562420672666271798) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 13724936103172250566740) (lf 9002857859474782650376) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 10805829785) (lf 1134996726899245086) (lf 9003074085033454960744) (lf 10805829785)) (node (lf 1423205656265465900) (lf 8264979098121896673304) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 679963) (lf 9150539929242110165056) (lf 679963) (lf 679963)) (node (lf 8389566525) (lf 8707691943194918322190) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 9597689991) (lf 3506479) (lf 1044932980823097394) (lf 9597689991)) (node (lf 59927477755949) (lf 1116998271643877440) (lf 59927477755949) (lf 59927477755949)) (node (lf 117111478853765) (lf 9150503881753393463326) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 950373881993625642) (lf 16443580645) (lf 16443580645))) (node (node (lf 1225023082331250702) (lf 3391835) (lf 9002857874867945439268) (lf 1225023082331250702)) (node (lf 12550856883) (lf 1116979577059786768) (lf 12550856883) (lf 12550856883)) (node (lf 130306155323589) (lf 7822239236948668891180) (lf 130306155323589) (lf 130306155323589)) (node (lf 16980484331) (lf 1098966279136378888) (lf 16980484331) (lf 16980484331))) (node (node (lf 119309428072601) (lf 113262784528400) (lf 7010591507102250238000) (lf 119309428072601)) (node (lf 66524816023577) (lf 1135030259721961488) (lf 66524816023577) (lf 66524816023577)) (node (lf 9003002017000365523092) (lf 9150512902146787754038) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9298276040563618513108) (lf 6272559595874242691086) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1368227) (lf 123158389325864) (lf 1368227) (lf 1368227)) (node (lf 1548461) (lf 7600977376260437671960) (lf 1548461) (lf 1548461)) (node (lf 6510321749) (lf 9298276015816687157320) (lf 6510321749) (lf 6510321749)) (node (lf 16846282943) (lf 8781695092272004923406) (lf 16846282943) (lf 16846282943)))) (node (node (node (lf 40134926082057) (lf 3195197) (lf 1098981673909780540) (lf 40134926082057)) (node (lf 8707709976289488486564) (lf 927853678659469379) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15503777927) (lf 927836086473162792) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 1062965522482430002) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182981044251920580612) (lf 3342697) (lf 7231916401692590342182) (lf 10182981044251920580612)) (node (lf 12685090981) (lf 918828887084204048) (lf 12685090981) (lf 12685090981)) (node (lf 100949364644899552838074382) (lf 8265006130714777223212) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943823) (lf 7674593206973476683784) (lf 16040943823) (lf 16040943823))) (node (node (lf 10671579275) (lf 878301993096364056) (lf 8707908134668730171440) (lf 10671579275)) (node (lf 34638710399027) (lf 864774695634141208) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023635) (lf 8265042167208377647162) (lf 2023635) (lf 2023635)) (node (lf 66528440295481) (lf 6125057700878335901710) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 100066766635142) (lf 954870334929666092) (lf 100066766635142) (lf 100066766635142)) (node (lf 106115691405471) (lf 864777994169024542) (lf 106115691405471) (lf 106115691405471)) (node (lf 794719) (lf 9150593983432754987092) (lf 794719) (lf 794719)) (node (lf 3227907) (lf 765702107344224292) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 1062940782262845478) (lf 1204363)) (node (lf 57727112224777) (lf 1135014320695902262) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115691421873) (lf 7527091324072197799966) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892581) (lf 1062965520066510862) (lf 1892581) (lf 1892581))) (node (node (lf 11476787339) (lf 3424585) (lf 8707610890496253411364) (lf 11476787339)) (node (lf 7449600015) (lf 1117015865977405536) (lf 7449600015) (lf 7449600015)) (node (lf 119311039013001) (lf 1008911876090232872) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241481) (lf 6051171642093026263048) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671562903) (lf 3473785) (lf 8781695105466144456742) (lf 10671562903)) (node (lf 93696104730989123407855638) (lf 1008908577555300368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53331750363153) (lf 9298113870836938735660) (lf 53331750363153) (lf 53331750363153)) (node (lf 7852679219) (lf 6936804508817045258248) (lf 7852679219) (lf 7852679219))) (node (node (lf 10551960982613777399822) (lf 878301993499017246) (lf 8781532987974186729532) (lf 10551960982613777399822)) (node (lf 9224227824150620029082) (lf 7379517368183718068248) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368537) (lf 9150485886046581620800) (lf 14564368537) (lf 14564368537)) (node (lf 2072827) (lf 7010555459613533536270) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13221568645) (lf 3309861) (lf 846773497706807344) (lf 13221568645)) (node (lf 1053936882281627786) (lf 900825489529700416) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1630403) (lf 7822284265248361283614) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 1062965521542905892) (lf 1876069) (lf 1876069))) (node (node (lf 113810124955783) (lf 3375445) (lf 8560081973902582349860) (lf 113810124955783)) (node (lf 35737416605713) (lf 1116976278524854288) (lf 35737416605713) (lf 35737416605713)) (node (lf 8634004080183119200394) (lf 1135020364117164072) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224444023324234301610) (lf 738678308946083848) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10330573028832560988168) (lf 94568939094032) (lf 7674692304856976687146) (lf 10330573028832560988168)) (node (lf 9076626847213796245654) (lf 927853678659469328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728707) (lf 8265006136212335362102) (lf 1728707) (lf 1728707)) (node (lf 16980549875) (lf 7674728314962298044424) (lf 16980549875) (lf 16980549875))) (node (node (lf 123705863954585) (lf 100066497314856) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472891) (lf 7527136356769936703512) (lf 139101174472891) (lf 139101174472891)) (node (lf 1810643) (lf 9298276011418640646208) (lf 1810643) (lf 1810643)) (node (lf 114852565098911132447113276) (lf 7674692289463813898254) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 855785095008075832) (lf 10134610055)) (node (lf 97318390292645) (lf 918844286085726280) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412634141899923931268) (lf 9298086841542593069086) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 1098994318964588586) (lf 15906676933) (lf 15906676933))) (node (node (lf 3422724115) (lf 3408225) (lf 8707908128071660404772) (lf 3422724115)) (node (lf 16308986035) (lf 105557411561488) (lf 16308986035) (lf 16308986035)) (node (lf 15906480325) (lf 7084387488397454164012) (lf 15906480325) (lf 15906480325)) (node (lf 15906676941) (lf 6789140484234552836104) (lf 15906676941) (lf 15906676941))) (node (node (lf 7969822190145161576596) (lf 123158389325840) (lf 8707691961886615994416) (lf 7969822190145161576596)) (node (lf 11511308769138242289688) (lf 6715326495137909162008) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 729111) (lf 9298167919530025418806) (lf 729111) (lf 729111)) (node (lf 16712130803) (lf 747685508603494414) (lf 16712130803) (lf 16712130803))) (node (node (lf 10773096719422698307588) (lf 819749701120606252) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1564735) (lf 9298077831044803428376) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 9298086866831360507980) (lf 8389369941) (lf 8389369941)) (node (lf 16779165886) (lf 765699907515662356) (lf 16779165886) (lf 16779165886)))) (node (node (node (lf 79791760605869320014209028) (lf 3350935) (lf 1044942876427747396) (lf 79791760605869320014209028)) (node (lf 7449485355) (lf 1008918477656555596) (lf 7449485355) (lf 7449485355)) (node (lf 57729796874309) (lf 1135001672419213352) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 950373882933149752) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268876947) (lf 3260781) (lf 6936804525309719674918) (lf 10268876947)) (node (lf 16443187349) (lf 1116987273641295888) (lf 16443187349) (lf 16443187349)) (node (lf 131405532717199) (lf 7600959372857044434988) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040960177) (lf 6494019600652427411464) (lf 16040960177) (lf 16040960177))) (node (node (lf 1319067) (lf 878307490654584856) (lf 8707709980683172020280) (lf 1319067)) (node (lf 67624059232299) (lf 954846689523728408) (lf 67624059232299) (lf 67624059232299)) (node (lf 2023575) (lf 7822338323837052616762) (lf 2023575) (lf 2023575)) (node (lf 8121032761) (lf 8707601871202370748430) (lf 8121032761) (lf 8121032761))) (node (node (lf 1035927981061849222) (lf 1008913530458210348) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12953575583) (lf 954849988058611742) (lf 12953575583) (lf 12953575583)) (node (lf 6510321745) (lf 116009886015530) (lf 6510321745) (lf 6510321745)) (node (lf 3318163) (lf 846766900637040676) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155659) (lf 3293449) (lf 1062939682751217700) (lf 155659)) (node (lf 31339370061863) (lf 837769597188259894) (lf 31339370061863) (lf 31339370061863)) (node (lf 1581121) (lf 7084324430306089467934) (lf 1581121) (lf 1581121)) (node (lf 123709823844560) (lf 950362884595482632) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 109960357789828) (lf 3506497) (lf 1062977066146562152) (lf 109960357789828)) (node (lf 7449600049) (lf 954876381639639118) (lf 7449600049) (lf 7449600049)) (node (lf 99135164195684672269221896) (lf 1135007169977434152) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500755017) (lf 1044938474622967868) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 14295441557) (lf 3178869) (lf 9002839861568947552294) (lf 14295441557)) (node (lf 846777896962130068) (lf 918834384642424848) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1071970524325265550) (lf 7600977387255553949740) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 15906709681) (lf 8560054936911655288840) (lf 15906709681) (lf 15906709681))) (node (node (lf 14832378005) (lf 1008895936929988632) (lf 8560226100085774745656) (lf 14832378005)) (node (lf 105016045559987) (lf 6862963498122637312024) (lf 105016045559987) (lf 105016045559987)) (node (lf 8120901717) (lf 9298086856935755857978) (lf 8120901717) (lf 8120901717)) (node (lf 136905641238713) (lf 8781397854696597929998) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 828755800662409258) (lf 7158066364012550996100)) (node (lf 89462576903014139050622984) (lf 918841538850160698) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 106115557105825) (lf 7084387480700872769566) (lf 106115557105825) (lf 106115557105825)) (node (lf 1925351) (lf 1062965520469164052) (lf 1925351) (lf 1925351))) (node (node (lf 1679499) (lf 3440973) (lf 6936741473815424745508) (lf 1679499)) (node (lf 11142328850567661928462) (lf 711652306021711888) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 8560226109437932765320) (lf 954873077803057192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315742763) (lf 6789041405042750504968) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671546503) (lf 3416479) (lf 7231916403891613597738) (lf 10671546503)) (node (lf 105015777091735) (lf 927847081589604368) (lf 105015777091735) (lf 105015777091735)) (node (lf 14027448525) (lf 7379535399074901999670) (lf 14027448525) (lf 14027448525)) (node (lf 16846315699) (lf 9002839845076273135624) (lf 16846315699) (lf 16846315699))) (node (node (lf 105014032031887) (lf 900827138461597726) (lf 8781695117560772362300) (lf 105014032031887)) (node (lf 68723839311931) (lf 9150404799263056248856) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564270233) (lf 9150503900445091135552) (lf 14564270233) (lf 14564270233)) (node (lf 2056427) (lf 6936777490517815869454) (lf 2056427) (lf 2056427)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 1062946279820984368) (lf 13221666949)) (node (lf 33538393350187) (lf 927847087293972544) (lf 33538393350187) (lf 33538393350187)) (node (lf 97926681079912863791333380) (lf 7600959365160463040542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 1098994318696153126) (lf 7852630117) (lf 7852630117))) (node (node (lf 113260302033030) (lf 3359063) (lf 8707691955289546227748) (lf 113260302033030)) (node (lf 1466419) (lf 837756396002066448) (lf 1466419) (lf 1466419)) (node (lf 12249052440094493458500) (lf 1135030259721961512) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 59930162339885) (lf 828750301493657608) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 101715631349911) (lf 107214866432016) (lf 8707718980185845383210) (lf 101715631349911)) (node (lf 35737953558553) (lf 1008919572671741968) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974726248130400632900) (lf 8265042165009354391606) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905641205973) (lf 8707800026287440527368) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 123708011454617) (lf 107215269134376) (lf 123708011454617) (lf 123708011454617)) (node (lf 16980091067) (lf 9298023787849274884120) (lf 16980091067) (lf 16980091067)) (node (lf 2056403) (lf 8265069196502723313736) (lf 2056403) (lf 2056403)) (node (lf 1139548161054703836) (lf 7674701296663068655630) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 7305658333200028598407) (lf 3211577) (lf 1098979474886524984) (lf 7305658333200028598407)) (node (lf 15906218155) (lf 1008916278633300040) (lf 15906218155) (lf 15906218155)) (node (lf 6912860231) (lf 9298167906335885885470) (lf 6912860231) (lf 6912860231)) (node (lf 9003074085041038983332) (lf 1062965522348212272) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 12013756563) (lf 3539297) (lf 6936741474914936373286) (lf 12013756563)) (node (lf 16443187379) (lf 123151745089552) (lf 16443187379) (lf 16443187379)) (node (lf 61028331806791) (lf 8264979109117012951084) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298226494919463764140) (lf 8707601867903835865096) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3959676955) (lf 138549404860432) (lf 7674692308155511570480) (lf 3959676955)) (node (lf 136901614297241) (lf 7822131139562495524888) (lf 136901614297241) (lf 136901614297241)) (node (lf 974871) (lf 7822284280641524072506) (lf 974871) (lf 974871)) (node (lf 16577880247) (lf 855771899660582926) (lf 16577880247) (lf 16577880247))) (node (node (lf 11611185285) (lf 900814494413422636) (lf 11611185285) (lf 11611185285)) (node (lf 35738356211743) (lf 9298113859841822457880) (lf 35738356211743) (lf 35738356211743)) (node (lf 1843421) (lf 9298167931624653324364) (lf 1843421) (lf 1843421)) (node (lf 8389402689) (lf 1044923084413141012) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 792724804620124198) (lf 1204357)) (node (lf 57728185999399) (lf 900827140072210486) (lf 57728185999399) (lf 57728185999399)) (node (lf 35738356228145) (lf 7822194193255813709854) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709555343520) (lf 116009215311886) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 1138699) (lf 3227973) (lf 6272640672762163413028) (lf 1138699)) (node (lf 7449436199) (lf 1135020366734786638) (lf 7449436199) (lf 7449436199)) (node (lf 110514274869385) (lf 1008908577555300392) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 1071972722408276028) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1745045) (lf 3309941) (lf 8560136018197622521894) (lf 1745045)) (node (lf 1098981675520786580) (lf 1116992771199516688) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 44535523155985) (lf 9298077842039919706156) (lf 44535523155985) (lf 44535523155985)) (node (lf 130857723297968) (lf 6936768480020026228744) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 1548437) (lf 1134996726496591896) (lf 8560145037491505184828) (lf 1548437)) (node (lf 138001528610995) (lf 7600833261072361553944) (lf 138001528610995) (lf 138001528610995)) (node (lf 6510288921) (lf 9150593969139103825978) (lf 6510288921) (lf 6510288921)) (node (lf 1121531563521933496) (lf 7010528438015769264142) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 936842191719497770) (lf 4630585349)) (node (lf 58827831877675) (lf 1008908582051905594) (lf 58827831877675) (lf 58827831877675)) (node (lf 869299194305118368) (lf 7822257243650597011486) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990891) (lf 101165807853624) (lf 1990891) (lf 1990891))) (node (node (lf 112161729888388) (lf 3408207) (lf 8707628904894762926116) (lf 112161729888388)) (node (lf 4362477613) (lf 837753097467133968) (lf 4362477613) (lf 4362477613)) (node (lf 1663051) (lf 927853678659469352) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 7674485120582419595272) (lf 15906726091) (lf 15906726091))) (node (node (lf 1253401) (lf 3211649) (lf 9002803834970951778346) (lf 1253401)) (node (lf 105015642841255) (lf 1135012667535654928) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027432137) (lf 8264979114614571089974) (lf 14027432137) (lf 14027432137)) (node (lf 13724936103172250681444) (lf 8560136001704948105224) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 855771900802187406) (lf 1008895937332641822) (lf 7674728344649111994430) (lf 855771900802187406)) (node (lf 11658900736126696767532) (lf 7527109335172172431384) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 761931) (lf 9150512907644345892928) (lf 761931) (lf 761931)) (node (lf 2072701) (lf 7231952417295469838350) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3408175) (lf 846774597218435122) (lf 2617319431)) (node (lf 59927477723179) (lf 1008911876090232867) (lf 59927477723179) (lf 59927477723179)) (node (lf 125907840344261) (lf 7600977379558972555294) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 950362886877184042) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398543) (lf 3490135) (lf 8560136017098110894116) (lf 44533509398543)) (node (lf 11289920815357227327522) (lf 927828389891653648) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 14027432139) (lf 7379517379178834346028) (lf 14027432139) (lf 14027432139)) (node (lf 13429720636300764741676) (lf 1044923083607834632) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 119309428007061) (lf 112161125400592) (lf 9003074050948594499626) (lf 119309428007061)) (node (lf 66524279136281) (lf 1117009263874179088) (lf 66524279136281) (lf 66524279136281)) (node (lf 9003002018649834406084) (lf 8265060179407863906358) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549861) (lf 8781695088973470040072) (lf 16980549861) (lf 16980549861))) (node (node (lf 352291) (lf 113262784528424) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 8265042148516679974936) (lf 12953559213) (lf 12953559213)) (node (lf 2056347) (lf 9298113886230101524552) (lf 2056347) (lf 2056347)) (node (lf 9335178535360133824700) (lf 7674728318260832927758) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 22541666230281) (lf 3473723) (lf 1044938478381236284) (lf 22541666230281)) (node (lf 15906250925) (lf 1135017070347386952) (lf 15906250925) (lf 15906250925)) (node (lf 13490512007) (lf 864785690750451752) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 950367285460631602) (lf 7047274567) (lf 7047274567))) (node (node (lf 46730922074117) (lf 3211625) (lf 6789194543922755797030) (lf 46730922074117)) (node (lf 12013838485) (lf 837764092583575568) (lf 12013838485) (lf 12013838485)) (node (lf 100948774286038799349235726) (lf 7527136367765052981292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1958119) (lf 6789149491433807593480) (lf 1958119) (lf 1958119))) (node (node (lf 1269899) (lf 774708756306296856) (lf 9002857881465015205936) (lf 1269899)) (node (lf 136902151184537) (lf 774702701744554008) (lf 136902151184537) (lf 136902151184537)) (node (lf 2023641) (lf 7527172404258653405242) (lf 2023641) (lf 2023641)) (node (lf 8121147509) (lf 1062937482520002574) (lf 8121147509) (lf 8121147509))) (node (node (lf 3691323431) (lf 927836092177694764) (lf 3691323431) (lf 3691323431)) (node (lf 4228341791) (lf 774706000279437342) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 9150593980134220103758) (lf 16980353229) (lf 16980353229)) (node (lf 3162371) (lf 6936768486617095995412) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 855775199403425830) (lf 1204359)) (node (lf 57727649128485) (lf 1116992774085738550) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362543153) (lf 6863008537417445982238) (lf 4362543153) (lf 4362543153)) (node (lf 942183) (lf 950360685974847502) (lf 942183) (lf 942183))) (node (node (lf 1400971) (lf 3342663) (lf 7010510435711887654948) (lf 1400971)) (node (lf 4228177935) (lf 1135023665269669972) (lf 4228177935) (lf 4228177935)) (node (lf 128107668906181) (lf 918839882200645672) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638257865) (lf 1099005866588143720) (lf 15638257865) (lf 15638257865))) (node (node (lf 3691192343) (lf 3408249) (lf 8560145025396877279270) (lf 3691192343)) (node (lf 34638441930775) (lf 918836583665713168) (lf 34638441930775) (lf 34638441930775)) (node (lf 53331750395977) (lf 9298086849239174463532) (lf 53331750395977) (lf 53331750395977)) (node (lf 129757943038128) (lf 8707655911099364409352) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 1302559) (lf 774708756708950046) (lf 7674728343549600366652) (lf 1302559)) (node (lf 138001260109995) (lf 9297933715856727310360) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272277) (lf 7600959383852160712768) (lf 15101272277) (lf 15101272277)) (node (lf 1121530463204868280) (lf 9002776797980024717326) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 1122437) (lf 3195173) (lf 1098971778305130538) (lf 1122437)) (node (lf 129205167038635) (lf 1135009371618508858) (lf 129205167038635) (lf 129205167038635)) (node (lf 565315) (lf 7379562407478526738462) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 950352990869733412) (lf 1990819) (lf 1990819))) (node (node (lf 5301739535) (lf 3539279) (lf 6936768495413189017636) (lf 5301739535)) (node (lf 4362477585) (lf 927825091356721168) (lf 4362477585) (lf 4362477585)) (node (lf 15772262603) (lf 954876376337989672) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 720657313366704136) (lf 16040943787) (lf 16040943787))) (node (node (lf 10330573011789929414664) (lf 107212987154448) (lf 9002839863767970807850) (lf 10330573011789929414664)) (node (lf 7010591510958326464662) (lf 1008916274136809488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728595) (lf 7527136373262611120182) (lf 1728595) (lf 1728595)) (node (lf 139104933028083) (lf 7231979435594699227144) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12953329823) (lf 1135014319085289502) (lf 12953329823) (lf 12953329823)) (node (lf 12953559227) (lf 9150422813661565763608) (lf 12953559227) (lf 12953559227)) (node (lf 614427) (lf 9298113881832055013440) (lf 614427) (lf 614427)) (node (lf 8389500989) (lf 8781478919489890746382) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 10134560903) (lf 3211569) (lf 1062947379332612146) (lf 10134560903)) (node (lf 59927477723173) (lf 1116999922857476160) (lf 59927477723173) (lf 59927477723173)) (node (lf 125908377247941) (lf 9298077834343338311710) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 1044951123436044330) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389090457605750792) (lf 3440987) (lf 8560145024297365651492) (lf 10035389090457605750792)) (node (lf 12282388627) (lf 1134993975837704208) (lf 12282388627) (lf 12282388627)) (node (lf 14027432133) (lf 8264961094718503436332) (lf 14027432133) (lf 14027432133)) (node (lf 15906726093) (lf 6125057697579801018376) (lf 15906726093) (lf 15906726093))) (node (node (lf 119309428007049) (lf 116559171977232) (lf 7231952435987167510576) (lf 119309428007049)) (node (lf 66524279021593) (lf 1135043453861691408) (lf 66524279021593) (lf 66524279021593)) (node (lf 729171) (lf 9298086854736732602422) (lf 729171) (lf 729171)) (node (lf 2023543) (lf 6493920524759159963662) (lf 2023543) (lf 2023543))) (node (node (lf 1400995) (lf 136350381572136) (lf 1400995) (lf 1400995)) (node (lf 16980091053) (lf 7822338305145354944536) (lf 16980091053) (lf 16980091053)) (node (lf 6510321741) (lf 7822347340931912024140) (lf 6510321741) (lf 6510321741)) (node (lf 16577847487) (lf 9003074035555431710734) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 79791760605864921497911300) (lf 3244349) (lf 882809991307231294) (lf 79791760605864921497911300)) (node (lf 3288686631) (lf 927853686511222860) (lf 3288686631) (lf 3288686631)) (node (lf 8486430125394151096454) (lf 954857684640038952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 1098994319501459506) (lf 16577798375) (lf 16577798375))) (node (node (lf 1243039678052057092) (lf 3178861) (lf 7674638259462424887334) (lf 1243039678052057092)) (node (lf 16443220153) (lf 927836086473162768) (lf 16443220153) (lf 16443220153)) (node (lf 114912858300559) (lf 9150449846254446313516) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040911055) (lf 8560036922513145774088) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550660251) (lf 837759151089598488) (lf 9003056039848619868208) (lf 12550660251)) (node (lf 34638710399019) (lf 900803493189976088) (lf 34638710399019) (lf 34638710399019)) (node (lf 1728663) (lf 9150485882748046737466) (lf 1728663) (lf 1728663)) (node (lf 8121131113) (lf 6272631653468280750094) (lf 8121131113) (lf 8121131113))) (node (node (lf 126456052375714) (lf 1008900880973791267) (lf 126456052375714) (lf 126456052375714)) (node (lf 12953575611) (lf 900806791724859422) (lf 12953575611) (lf 12953575611)) (node (lf 778319) (lf 9298167936022699835476) (lf 778319) (lf 778319)) (node (lf 3252619) (lf 792723705108496420) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335435) (lf 3408153) (lf 1071947981517602854) (lf 1335435)) (node (lf 31339370061833) (lf 864793393975787578) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115691389105) (lf 7822239229252087496734) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925349) (lf 1098994317085540366) (lf 1925349) (lf 1925349))) (node (node (lf 13624270987) (lf 3457353) (lf 8781397866791225835556) (lf 13624270987)) (node (lf 11142112670088564097038) (lf 1135030262339436640) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 128107132035209) (lf 1116998268757737512) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899593) (lf 6124958618387998687240) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268893319) (lf 3506553) (lf 9003074048749571244070) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 1116994970222805008) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12396576851988690042896) (lf 9150593961442522431532) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577896691) (lf 7674674271766769500168) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777367054) (lf 878304192522305566) (lf 8560226102284798001212) (lf 10551960982613777367054)) (node (lf 9224227824150619963546) (lf 7527091320773662916632) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272265) (lf 9298059838636526469184) (lf 15101272265) (lf 15101272265)) (node (lf 16980599027) (lf 7231916388498450808846) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1220741) (lf 3326245) (lf 855780696961564720) (lf 1220741)) (node (lf 8633913990596238000266) (lf 900825483422752832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1663171) (lf 8265006123018195828766) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 950352991003951142) (lf 7315726437) (lf 7315726437))) (node (node (lf 86871016292486) (lf 3391829) (lf 8707655926492527198244) (lf 86871016292486)) (node (lf 35737416572945) (lf 1134990677302771728) (lf 35737416572945) (lf 35737416572945)) (node (lf 1679437) (lf 1008922871206674472) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 747685508200841224) (lf 1941613) (lf 1941613))) (node (node (lf 10330573028832560971784) (lf 107213926793232) (lf 8560136020396645777450) (lf 10330573028832560971784)) (node (lf 9076653869361651826838) (lf 954875276826345488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990867) (lf 9150449851752004452406) (lf 1990867) (lf 1990867)) (node (lf 16443662549) (lf 8560172030501967134728) (lf 16443662549) (lf 16443662549))) (node (node (lf 123708011454623) (lf 107214597963816) (lf 123708011454623) (lf 123708011454623)) (node (lf 1548475) (lf 7600923333064909127704) (lf 1548475) (lf 1548475)) (node (lf 1810635) (lf 7822338331533634011208) (lf 1810635) (lf 1810635)) (node (lf 139105067245805) (lf 8560136005003482988558) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 882806692772347960) (lf 11208351879)) (node (lf 11879686315) (lf 918844288233209928) (lf 11879686315) (lf 11879686315)) (node (lf 8412670170696942895236) (lf 8265096195010743402526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 950357389721616432) (lf 15906676901) (lf 15906676901))) (node (node (lf 10134659219) (lf 3440993) (lf 8781695104366632828964) (lf 10134659219)) (node (lf 8929061901273685835922) (lf 109955994943504) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 15906611405) (lf 7379535393577343860780) (lf 15906611405) (lf 15906611405)) (node (lf 15906676909) (lf 6936714436824497684488) (lf 15906676909) (lf 15906676909))) (node (node (lf 7969822186296669536392) (lf 136347495194640) (lf 8781478938181588418608) (lf 7969822186296669536392)) (node (lf 12953526455) (lf 6862900447727854010392) (lf 12953526455) (lf 12953526455)) (node (lf 680007) (lf 9298276005921082507318) (lf 680007) (lf 680007)) (node (lf 2040055) (lf 765699907113009166) (lf 2040055) (lf 2040055))) (node (node (lf 10773348923201055662114) (lf 878301994438541356) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738356244535) (lf 9150512885654113337368) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389369933) (lf 8265096220299510841420) (lf 8389369933) (lf 8389369933)) (node (lf 16510730430) (lf 792721505279934484) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 110511187370119) (lf 3375425) (lf 1062957274937262148) (lf 110511187370119)) (node (lf 4228259879) (lf 1008918479804039244) (lf 4228259879) (lf 4228259879)) (node (lf 44535120437257) (lf 864791188308672552) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 1062965522885083192) (lf 16577781927) (lf 16577781927))) (node (node (lf 1220755) (lf 3309933) (lf 7010591501604692099110) (lf 1220755)) (node (lf 12684927125) (lf 1135001672419213328) (lf 12684927125) (lf 12684927125)) (node (lf 1071971074416656582) (lf 7822320301741961707564) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16040927441) (lf 6789167505832317108232) (lf 16040927441) (lf 16040927441))) (node (node (lf 12684894363) (lf 900827138058944536) (lf 8781496956978144444472) (lf 12684894363)) (node (lf 34638576115755) (lf 1008889885857480728) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108004269683425430) (lf 9150503897146556252218) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 8120901689) (lf 6494001589552452780046) (lf 8120901689) (lf 8120901689))) (node (node (lf 26940786663461) (lf 1116987276527599660) (lf 26940786663461) (lf 26940786663461)) (node (lf 12819325111) (lf 1008893184392364062) (lf 12819325111) (lf 12819325111)) (node (lf 6510288977) (lf 87970057707528) (lf 6510288977) (lf 6510288977)) (node (lf 3326211) (lf 855774099891798052) (lf 3326211) (lf 3326211)))))))
set_option maxRecDepth 524288 in
private def p39593 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c12230c25f24b247f430f86b908c2136c2e852318a8a3cf40f58ee30396193c01881e51072244c47d92310cba494a918c5451e7a150c012800f03d63b8c3278461246212fc7a387bb0d4e1b4292cc25f047d490620582e51d760b8479682e71e9649640f58ee30396193c01881e51072244c47d92410eee3d1292dc46f004d496638c81eb1dc6072c327803103ca243641d8903121a1ed4397524183d63b8c32787010e0e4902916c4370a8a1122205cf1303d63b8c20581ff1dea0c8c0ec82171215102e789921924b20c8c0ec81f500be3abc1708f2d245a20e44898877081609ec782440b83d63b8c128840aa4b34864191924b1e25495e7a482931e71492e0ec924b002a00740fe862905bd492e0ec925703fa005c02f82df1d5e18bc13d924aa4af189c33e82411e9209f478252199e26076477a828123b60a0c13f8eaf1e923ce404e9218a45b07ac771825124aa0b9c7a540298cb607ac7718029006a00c479e8ebb0876153491652558396193c0ef52539e8e49463dd91bca48349047a38f49249f1a94366440b86e60e2c79c840b0759493641c891310ee0eb2925c2411e0949262cc857e92231b6431d4801839619140f241fb80ca07ea3cbc80112211e3e3c7856f0f2d491e0bd8179004d4916757867d00be07f2921c873075949063dd8f468fdf1fbc004523f812e08e291ed2271e8d48ee0d28ecc835306a405f5239812e489a91bc6b90ba148d6484892311dd48ce0c48ecca463150c2a28f3d245f10ec916c4dd08c1216621b864d0a8a112a413c92110b120164028826a4571ccc07b92298ffa243a47bc6a50cd61b3430d88f7124223a23e4c7c90b821f4290dc43b08c124063d287288ff722441d8c903121907ae02081eb04c624020f5c3b103a607ac32c865f0e2d1fc606e871d03a2222c44887f10ff6216440b890d05a21cc41a780f4a423017c0fc52059e923abc04e91c2a3f707d40fb80150c4e0902485c1f70cf63d12480cf0507623c4c8ed827b1202017c75749019e0a0ec478981d323b609f40fc867d1e9123b640089009083248442048198c36200447647f7a3f63c123f9c6ad0d5e1742256cf051e26476c13c832f1e710ec613481d3242212b475d86631e9609a43f992030cb2129c90d92051e3e3d143bd863d0c3a482c78292291e7a00cc21b81d303ee07e4025805f1d5e02441d888191e720cbc78d80dd0e3a002439887f70fdd0ec618884ad1d76198c7a582690fe6480c32c84a72436481478f8f450ef618f491483b11e720cbc485520b83a648940f5861d0c3e482a914c26903a6073c0e88f051e3648940f5861d0c3e07dc16a823aa44b002c00681f90c4e08f240cc37706fe206478d43b1895a3aec13492031e7a484c7a585450c9a481478f81d3008207ac32c865f1e8a3d1c3bd922907623cb4174890b9e361c74912873110b21fde490890687633aec2a2864d1e3e10243dd873512161fdc43b83b0a45318743f981d3062207da913c6b10479489606e82cca44705c41ce52218cc6483290fc1d303d51fce3f98f4b2427198c134920d83a648423f9cef504d2074c3f992131e891fce9068f1b05d23cb43da8269240a3c7c3bd8641041e19c43f9868ca43b10ec024866508b9486e2a185451e7a23e621d80490cca117a3f9c269240a3c7c3bd8641095a3aec47787f311f2242439a872f0a86151430c8f3d087601243328461097e13743658f46a4330e2c8e1481985d23cb23fec7fd1031485e134921583a6484e32c9211808207aa907c921108948360e684ad1d7609a49028f1f01ba1c7418982d110b21fc448392031e7a19342a287790e6100160e8820f06260012256c1851d990016256800505a1482e0fc8015047948262cc92078bda154a447c913111d48160e992031e7a48140068029008a3aec17182fb05ea3c6c7a58f2d03a2037438e854501ee20543f8885905a60dcc1bc82391e0948169018f3d03a607ac17c82e305f60bd430f863d0cbe3aec78d8f4b1e5a3d1c06e854503a21c743dd8733120e1fc442c82d306e60de411d8f04a407074c024866503d548062118ecca3ff192c01881e4a3fb1aec051823ea3f70e2479651f98d6e08f28fbc0b51b5d478e2b7856d23c547d640491f3925a20a2063c66108b103160628015018d47c61a9834906aa2dc25cdc34d06ae2e6a8f7cf2d08263c7a781d1ef1dd63bf413f8f02a3df47bc77982791dd947be14582771e2147b62b5816f23d7028c2e84f278efa1ddc79351e9a3d247ac781827b1d5547ae14282791d4147a67888ea305223bf28f3c6f10c75479604f85d0a3c718148f0c7d90b9613fa8efc56b0ba14776482889ea3b73bd478982771e09476610581ff1dc9475e2d0860a892f05ac0d5448d892e12342bf51d58d7208f23d6c7ad0f5618ea8e9c175004d12b633881f2894f12b42b684a6a3a31ad435985d0a39f169c0af51cd82da05bc013469391ba1a4649388be8c231a4c3088690898f12c426348b58afe1f4c2e84803900622d28e5c46b096a149428051c988d614128e3c7a90fb9471625a84e0a3871adc12051c18bf216540898355033e46fe09e839b905224b440e4163847208f40b886b90d7617420acc1630ae205621ccc39b0b9e0e628dec6a70d9946ee0bb81aca37305ac0d651b78232066a04ac095013217420f0c1cb03c1) (ReplayFast.packedGroup 6 0x49ce3ec92718dd61bbc31d526f8b520572936c7e718fa1d7c91889b913761e742f987cd0fb21aac3778838a4d724b446d52699052066a1fcc3f924cf04a40d652658b522112931c1c30bce0652930c1c32465476e2c4853923b5497e471925791ca221a92ac5a50d421e52926c5a1247d492e2f786e10f9949160828194a483041c0ca523f838a481291ec3ff071903ee08180fb004d48c60c483cb18de48c491dcc792467179c8eb523187b21f9c63e4925924e249290cc5f907c6059c0cd52058bce182a8fcc8bf1137249c44d48c1923623028edc54b02723d2e45f8927103d3d263d4875f1c130fdc3ed490d917e249c415490b823a057243bc6750fb1219e3af86950c761e9c37587d8908b04840ae48398e6e1d0431d482591ca20c2400c5e50c151c66414892d10fd1b463af86418e9618562cd87908c27163c30044ad82ea06b2246c5990bda1542230c5e9089a1542207c3550b2a04f2204c09723f10e3e340867f0afd0e363d483898ed61f6a18ac6410eee1a320fdc1d50d0207ea142c6330c4e01640fc40db91ca2092047c657091a1a8a014c029011e4862014c029011e3c4c06d8f39065e492a13cc6b1012e099c11f40db811e3c4c06d82791e09036e014808f1e2607641438285240900a606d8f1f03d63b8c0478f1306e60c5479c840f071a3c141c48f2d04a24934014438d811e3c4c18a82791e7100a606d8f1f03d63b8c0478f13042600a218ac373011e3c4c1c58f05062a09f47a4431581b63c7c0f58ee3011e3c4c7828245042600a441b892311de20d44908845062a184c30a86a71e8e036c78f81eb1dc6023c78982130df23d143be868c862b023c78981eb1dc63c1412281d9039608cc04891db095a4912175c0a10ba1023e0ec808f05d6118491842eb83b2219c047923f1e0a48c41758f47062a1bf47a4828f24823bd218ac2eb062a3d1a175c2eb03b2242c433838d05d620041c7808f07460bac0ec828d1dea0a5419788771e923d1433e81fd002e1c621c6c6a703d63b8c325838f005220e448988fb0da1023e1c782eb10ce07ac77181cb06e60e2c1c38f051e5a092c014883510722484489884511f60e347a3864b0d4e08cc04780911d5e1024368c4bf0da120062048eae871f0bac06d8f1f03d63b8c100821b1dea21dc7a2438d9c120bac1c7838d09be0e2c782886703b22004485c01501263abc14a828d1e923bd433e832f03f920062048315862a3aba204c801015d0c5614a8f4a85d70bac0f58ee324663cb41258f05121a0bac43381d903d63b8c1c480971e5a095c91e42eb921a0b541758407121a0dcc92a83b71e5a493401442eb9e72219c06d8f1f03b207ac771923b24ae0bac7968409199a31bc18a890aa4af219c79c923b01b63c7c92a8c6f18d60d241f3834718f62fbc5b7811d0b52057a92ac0db1e3e07640f58ee30402242e10d890b1de948ee16a890c9e4f1ab426f4ebb8d6208ea486cf3901b63c7c0ec81eb1dc63aec100821b121a3bd47a28f0524720a447574ebb9e72219c0ec8ebb1e0a3c9c918d2331e593c9e230837718d93aee43381d9247d243643380db1e3e07640f58ee3040208ec77a8627121911860f584611dc5243611c801503f1219e136886690ef0764197867b03ed219e433825f1e09219e43380db03d6090c77a8f1f1dc60804796802923de20e44898877048609bc7a387b70769219e06d8f1f03d63b8c79681d910ce086c7a2867b24723aec75782911e71219e486812f048600a441b892310ce48c40ec923b03ee017c33e8eaf052a3d2238cc0db03d6076416f8723061e3c9c38c523181b63c7c188832f06b2102479c490d921a3bd4918805f04be48ec782524180be48ee0ec81f903ea19f41979256a47319ec9085231921a3bd412f8f051d5e0a4414a8f391e9219f475d4f4b8dfa3d22014c1eb1dc6072c014490d84be3c147a5890d24030a347574f4b85163ce2014c1df24aa07743258f4b00523d1a486d2011d9a069406281c90bce181c37991e290f3240c43c471981c607640f58ee305be1c6439182eb1e963cb4327890d24a90d6e0e586450efa077c1ad88371246219a75dc1d9065e07da449c7b7075d1fde2f085528da31edc368440b813a08f20f2c5eb0f95036e0f282d501b5079606d81eb1dc6102c7a381e504ae09343fb4801801648ec05f41e583d63b8c75d840b1e8e07ac77182e71e96193c06d83730396079441c891310ee2004782838907163cb479c87bb081a0eba400c839122623ec2058f4703d63b8c1738f4b0c9e036c0ec88931e720e1c9288f2c8817036c40081710815224e148828b24823abc02f8ef490031ea406d440b9c12137c20546a991b2224a205c40b04de076491c86a900163c1420581d90dfa3d2414792308d530b84057808f1e0a036c1b9840b03d63b8c0e58f2d04961c1c37e8f451e921aa41198847122620e44008ebb80620b9475d480183d62004771525d8396079226fc4d309be1742929c2051de94906145923183ea3bd226dc4d10ba1036e20581d903d63b8c1708f2d01b6118612582571e0a3d1c04b86b124b1036e1738f4b05ca3aec1708f2d0816076492080db05be0c841918f391dea0a2c78280e784be48fa06dc1eb1dc6072c327803103ca20ec481881703b2036c07380f7004a003c00e8e090a86151479e84612462)) (q (ReplayFast.packedGroup 6 0x1d442a94c73a5e62dbc1c68c7b0b2a4bfc5f7811318de0d546398c6d243220a4496881d027a4bc497b859f18e201c456c4c73a5fe2fbc9798b6f022631bc1c68c7b06aa4bc4977817125ee165c63b8c7318fa1cb42ee83bf25be476a639d2f125ee165c63b859f18e215ac0b892ff17de4bcc5b7811318de0e3463d835525de0f1c3d181950ba203ac98085db18e6133c3065301871a31ec2ca8139103e249c45f853923b6152439584430f9e137c63952f7a5ee4bc297fc0c725fb04a420191b8a5f704841b092f9820a057297bd2ef0c154bd627d80c4a5e74bc49778c6aa5e331bc1c68c7b0fd231e2977d2ef18dd499e2e19266a5df0e3463d87e90fca31e42f28c7ca5db031c1c68c7b0fc631f4975c79d25af1dac1fd87daa41314ec904486d924e21b2920c5390886151a42ec92d10b931ae2d1860a937717b492040c7a5ae0e3463d89bb18d631f43f18c790bce0714306860b25c614c42cb85a315b2022c6388c7318ee2dbc03884430e5a3b2c0638ed498d74b5c2f983d318d631e40e2860d100215bc974c79d0f9a4b9e37d87d898eb1194463c92d118e15a2635d2d707a617cc635838d18f626e44dd858d0f3a1f2c3e6865b0dc21b5463985d7253e2fbc9728c750fb6059c1fb8c6ca5cb1d943b4863aa53f06dc94f83fd0afa1f6a903c53b240d4b5e96b8c6b071a31ec63787e918f2179c0e181b915b22dbc5f783e725c631c403880b323814b8e29992e18b3e181a96fc0eb03294b7608292db8be60f640ca52d9920a22ca96bcc6b071a31ec63783490fd21f9463c8c7d1002167c2d18c7101162dbc1b88ad900e23b1a96ac79d0fb54b4e038813c83cb1d440f248678bf20e3463d87e518fa17944334c758bf20e3463d87e318fa1e743ec87db0de60f7463a91b7105224b446d86010a1a31cc968c3cd24954b3e1b48158a59b1bcc23592cb896a13fa964c3cd06d210d2959c3fd0f524acc3ed52c7880246ea962c1090aa54b0e0b583f8a58314fc2e852bf812a009a95ec79f0f954aee3b18790a573178c2988606a56f1a6c31d86d50f421f1a95ac58b0a3a1802959c57d25630fd48dd52af8bd6154a3fbc53b0fed20ce4448832a55b173c3e552a7905a0c74430c91b10c14a8646f8821923620823aec7610eba18ea94ec5f30f460f1c3e548678c0e1424298852b0a662b646398c7518e212c405a846509dd0e361c6875f10ce31bc7a48c6d253a31cc95087910ada15c42d4859b0b4216945b78c7718f231c42ea85f5255a4a9c30988db125a20a40db8bef2477044c91d52a78bea4a949538bef02ce044c0cd926b0c254ab6284851118ea4aae25a92a98de613fa953d2a507de2fba952c3fd035a173c3ed529b822e0fb494d529d90ce31bc7a48c6d0ebe0e349268c790bae4a843c8878f0ae216042d4929d16de49a45f792a3836e4a7a934c5f502ce180446d892d02260fbc93452a190ce0dac637529f87fa46e294ec5170d4231c2935d26b10514a6e2c785f502ce4a040cd52998f4e1e9431d49018a7e240294bc5f50a2e180294ac29522d94a4e3d484010fc14a4629d8552a51f11342a7528da092408c147900ea517046490c52898a76153a471c8e511c54a1e2f987c6a50b1e74941c3d90f954a061cd8138a4ef044c90c486795b21d7c1c689b91376219c49688ad24ee4a043ec52778ebe0e3437486f318ea17dc05b92830f1a1a84638851324ed4a0e2fb85a10b4a31e4638851d24ef1194279408d824e11bc2bf408b8116002c04648678ebe2b6493b8bef056e0e344dc89bb10fe236c941878d0f220d0c43383dd0fb61f7c3d387a50cea1a6c31d486790ce1062936c79d0bca1f2a433c3a30ebe0e344dc89bb0d36219c3d287db0fb21be43e4840124da31f2941c5a90b3616842d28b6f18ee31e463885f50baa147430952778ebe0e344dc89bb24ee4a063ce87a518fa1f9c63c85a10f1a49fe34d8866a4ef2b6493b8b6f24fe31f408984070ebe0e343ed87d907ba0adc93e8829125a21fc94082c50fce1ed43db8c7922f216842f386fb0c0d4a061c6841906861f9c3c885a118f149fe08985f90ebe0e343ed87d907ba49f4414892d10fe236c15b927f0f8e1f2c1d1841906861be43c7527f8ba617942f78c7918e6146c309527d8bf202cc0cf52778b521d7c1c6836d0f211d061a18794871b1d0463c85a124ee0e343af89b9137606e439c874924e2219c3ef87d90f2a1ea41b18404a4f71bac93cc7390e9218ea936c3a718d91cde3af87368e8349dc93647378e6e1d043ce9272a4ef0e343af89b913763d2463692770fbe1f641ee842307fa0fec390879d17de31ac63e85f902ce46dc414924d038224b463c8b6f11b617642c786010a121c5432a8866a4ef0e3493b81b717dd49de7a48c6d071a26e44dd85f9249a070463c8b6f15b2044c91d8829125a236c37786f30dd620e463a8c7d0a2a1764309523b82ce17e41f7819a871b0e3491d52318e721d24938438da4ee0f7493c8bef246231bc1f183e718da0e346355231a4f22fbc93b83dd24623d242178c6d06ca0fb46355277a4ee2fbc93cd27924db49b46375279a4620ff41b5842ea4ef1d1463e85d924da31bc7a48c6d02ce17d43af9231137226ec3a587390e920dac63b842f0b060fec63591b7105224b446d860110ce1e5456c85a50a3a31c293ac5f30f99) (q (ReplayFast.packedGroup 6 0x1fd648987f490d3244c43448d792462422446c923111921d64918874906f248c41b48a9920a22a2425c9051095203e482880e9087241442148c992362322467c91b1231233649388cc914b249c4524849924e212243ec92d119d11a643e846891ab21f449848d390fa23d244ac87d112922ee46c88ba900f2364403486b920621aa40bc903102d186e490861a8fdf24843f7461b91d2186a468c8eb0c3516ee46b85ba919f234c2dd48cd91aa16ea2b4c8cd0ad1232e46885689193232c2b44897919e15a23ffc8c90ad111a644b846880131ffc00447f98ff200223fac7f5001107ce33881cd839a07ca961c119033717e40cd52658b1e18062fa860098f316642f48c78a47305ac0da811d035948462d49328a4170d9c932448d8a76123242cc03310b1102e0eb840aa3fb0754908440983ae10228eac1d723a9470e0eb91c288b310ec22c445f8876117a394c53f0e5103a62a080e883fb07540fe423983ae08e20fcc1d503f107de0ea81f683eb07540fa45558a7615522a8c53b0aa112f621f84bc88b710ec22d445d8876117223bc43d08ed09060eb82408477075c11d423f83ae08fa11ec1d704793b8e0f58ee29e3700a478d42df83b20b7a636c1b725852e263ce8b6e92031d94480427983ae09e2456c1d52471227e0eb91fc84bb0974905454f818e2e242a785e7269e33dc9718ced15e2227c305860d0ae2142498a852b0a624bb444c8cf119de301c49685f708ca12c424b88ad016213ba44fcaf10bce4b8c67680750b2a0d5c0dc8c6d180e208c97689050c0e227c2b6859718e233cc67892ab19de4c8628c9320a69f179c5c480c70b42182c3038af1037214240378c070bf24b8c95c852b19da33bc678859308ca12c405a84ef115a24b444c8809103a122406b822118db06e49b1813c8c27169435087928a9f31b49a78cf51712031c4f189e515e2153c1a58ccd0aa61d8c67985d5267e48f42d28cdd19da1474309889d8fb61f7c3d387a50dde49fc93c878e8c27163c2019269180d153e67a8b89018e2bc4037936719da022c28e8ec703921d7c9b38ced0b1e17d44f189e50a9e2b643098565022e237c666891b113a1224342878f0e921ce420192710fbd153e4f189e50baa17646798cf90b36153a9b3c5a50d424d963af8794a6c7044c60345538b3617b429d810f0aa531b69a78cf5250a33e42ec83431712031c578806f26c633b428e8c6ca6c72e24063806f06864b3463653618246125a950c1990b6e13ba2a9c74b0aa522fe46e8927117e14e42a3872b0f1931b61b18ccd17df045c56cc58f0bea04f495086128a9f17cc29d874315b2153c3c68bef021a195c99a8c6d08b94a162f9874525094d7e350878c8fa317cc3a283d917de1f2c3e89334a6ab00dc041534fa69e33d2933c40324cd4d3e67b9355269d4d7608b831e90ef1da443b473b8e9a1cec938535b8f3a0e229aad35513c627949acc79d0be60f649abc7d1269a1f329aac9e313ca4d4e3ce87d90f3a17cc1ec87d10f964d4639e9270a69f1f8c67c4c778bda14ec0878c76a69b1b54972534b8cee1a8a3e8c6db0e9e1f429a4c79d24954d1e28a8cf0a68b21b4415492b8696045c8ed48ab92562394455534388ca131c243889b913622929a0c75f06da4cfe3c887950e7249fa99ed1f909094cee08e92c6a5df0d8497753398bf2044c0cd5337904204f299ac7a10f3e18ea999c5c30b9e1f3a998c91b1139495e788813c906320c492b8418a65f01d4579532d8bca4b8a685c50b1a154cae39e874f24e14ca63b183670f292036039880ca64f1f643ee93258ed61012991c6bf0f994c8634480730886122a433c59d10cd0e262018388a63f4b1444c45498a72152298ec6ab25c9203663880d7113a246c406531b88ca122298cc82f03de02cc429c90510a60a9a98bd2c510114bb628485f925c614ac298931519da33c46778899016a1194258892d25d94c56971852b19da31c46785313816a33c2988c59b15b14c3e3af8790a61b472c678530b905a218418f48678ea2219a984c11302714c1e0ff903aa60b01bc09e52cd8a12145428d8cf1259a33ba8dbc5f907e246da981c46b25514c062bd815a91130364409c88910254bde09a92f19042203277dc06101853ba67a78ee9040a3bea976c8ad09dd4b1649688ac87831e8c1e087450f954abe03780731715489e5798075155504fe0eb9226826b04fc2ae8134a51f17940de8c6aa3d31d7c39b91c98f1a240493f4f119042220a63dcaf90a2a344256cc53b15b131e629d928e88c314ec2304c718d12164403984650a261222637c5710afa1e42636c6e10f8d2fbe3b086950f192dbe3af87da95b31d0c95748b39e2243cc10190b890cf14ec2f592c4905307bc18f438d8a52472219cc90510a5031e63c8339038a31e419c838d18f631bc0638c6d0372070c5f78ad916de044c90c8829105e24b4482881d1166103c0388c710b3e219a063d23d018d31e663c92ed25e131ce0bb81b2937312bc2e84339867231cc98083bb018e4b0c97b85e71372182c306856f0b3e168c3ef87db0a5631c45b78ad901161acc38180c500e208ec8f4530186724bdc2f38c730c161834218856f25ff1c0c3ef4339818e0fec6394337866e15f419c52f798e64bb463c52f38ed64b52977c10702424b7e2ce815c98fb14e4396854a98ef) (ReplayFast.packedGroup 6 0x4de42a353858f3621f29a6c8b710660672228c451033133de8f9819c90cf198422c408f8a9e023c4338cf699eb047c0434cf38f521f82678c46b09fd33be37987d899db1b6c9a649e3896221f2047c08f19ea278c67b49e58ade15f40ad49e399da33cc2ea858313c627949508cef0a2e110c3ce93850a8e22f49628cf126b21f629c2c5f3278d4d1e021845aa66b15f40ae531380864c36330845e99f31b843ce928699ef33d42a789e313ca33e43f1892119ed33c637486f319e213b623284eca5b7017c0fe52cd8ef6419295bc5f1239a0652905c4652755471629391c4a3971d7c99f5019a4d6180266ec79d15e31d7c3ec49b98cca486a45fc5090955023e67a8cf30a9e023c040807f137222fc0828af0980f146c3004af193c6279466e48bf8a9e020403f8af100d217542c181b5180e4064677851b0c02236c47392c510264c4c45f852919e2420e05a80d2917f2bc405780d30132024c45f5019980e2bc49868ccd0a2a33c48e580a7017d33362ea85830c02239c40980d29373153c67a808f19f233340a689b8999b33e467a92b7259a153c0478af119e64b6c677851b010201fc2d386a1203214a467884b10a9e482c6669335180e047484153358b06175430088db258a47cc3af8119016a067c27883dd26471ba43ef50198a9e482c5788cef0a36031c2d393230946480c90d861d03fa4062991c54f0b4e15ec841c36d02b940668419019040a400a966c54f011e4b3467c52db99f2278c4f2854f010201fc8e685a70be24b6c0ca80a7004e046c07482e102b94b6e2a792cd82a226e69b392b692634b64470408f8a9e041404744518aca13ba047ccf31262023c2288cef0a9e169c0ad811d180e26e457851d98086486a228c54f13c62794082852f0b4e056c2bd811f094a114466ed1cd25b5023e498854f19e606d46038af1011e33bc4dcc51b0b06175430088db258a237445291f30be626e42948cf1096202d427785650332059c66e83c70f464c8c26549b98a36160c2ea860111b64b1498988dd0a9e169c4f189e5094a12ac22086570d2e4cd49d048bf816a4762047caf1126233cc29788bf0a9e2bc40da8c07261a4b3429786e10be6153c2d385d50b06278c4f2860111b623749628691011e12942558441089e1a5c2a393350e564e3a047c5f30a9e169c4f189e50af615e4231857308d611b467884ef095e1384227808f266a26e245fc54f0b4e17542c186a1117e12ac300846b268d24c66798cf90baa160c57893d519de146c30093cf12624ada989c46b26264e12498c8dd0d22153c350836d12614f562a78af10b4e14bc9ea851519e211ac25586a1256d4f5629785d50b06180495b88bf8a9e169c35084ab094e15e422088bea7a70fb40b392c29373129c255845108c615cc23791cd137213ba9e8c5b7033124c649891cea79f04142a751fb8b2e47ea9e6c7a30f994f2e2bc8506a793100c0d653c78e564a0a9e2c04308b94f0e08980b5026e4f064109398a77f02f424b53bd812602ba9ddc57d03594e462949390a77316949b253b78a664dca244c465016a12249cc5303a606152a244d33109114ed62cf860aa7670bf417b8194926316942bd857d095224c43c95337a66e4e629d8c1290ed6100c19d53af8aca04f29d6c79d0f994eae05a8926a75310049d3c7a90fb54e963ed87d907ba1ba40cf84f127474b6441753a18d2222942f985470e560f643e786bf09994e7e2e584e10086117a3b3c76705b21ca28eec095015d15a62b491dd09114c3605880b526191bb625c86ed09fd4e762f392e2a73714e425584a708c611043ff86910a8d47e631487548917122c16bd1f90a8d049609282d6a73320b44588926a72f179c9c05395a5ca1f629c9c037015e00540424c778b3231da27ed1d109fa12f29c8c46b0a014e3e1ec87ce8fa316943e8538588c611ac9c249318e5624c29c6c117069e04f29c5c07101a54e2623284eea70f0aac06c5385a6d233c29c1c03d08b524c62208546825704ac49853818b42181a9bfc8db23e606629bec4430a924dee26293799152230a99ec5db08864cf42a45377821e1d5244dc485113613129bac123004d4dce2cf860e85af0b5c07453718cc211729b7c5e50c194db62d0860ea6d7179c3065369896213ba9b1c5b709dd4d3e46388bca683155490e830ea6531e743ee5321805207ac18453158cae1172981cf4b026d4bb62f085970c0d4ade3f18cf6a56b1fbc40a52a187b24d22934c6f324b31e743ec44ed896213b2927c2d5066d48962bc8794a3ff195c22c51fb8bc2182a8f3c34b17dd47662808cf09d77016c2bf4b9b88ae4a22498c125004d24b634a92b6924f17dc95049238d56479a490c5a926812036289880c86b7086c1ad416383ae058a48dc585264124662c79268922714a498149098bea4ad2482c1d51d75240e0eb91fa91eb18fc92748eb83ae3aea474c1d724b123961a98b9a91b308248ec42d183ae48920e5c1cb23fd06762fc819c83a3074416842cf83a20b3a169c1d105a50b360e882cc8467073c1194447886e111a224c4370891112e21b844a83bf072c0ef44ef8bee13ba2a5c5390a95151e29c8546834317e40d041998bf206620cfc5f9033d13d62fb84f489e717dc27944ed8bee13b2278c5f709e1078e0e581e283bb072c0ee489791ca225a408c8e51021)))) (q (q (ReplayFast.packedGroup 6 0x492c9e98b8d23e6146c46d940e903f4fbc1e985f30f3a1f3432d881f13fa27e467693510fb1207e259879d07a606dc40f8af9181e33949258d090bae22fe28d8918903f502437b84b327de0f4c2f9879d0f9a196c0db873d103e0f7445f8997133233b493948bf8f3a492c45f87d9123e27dc8f988db281e146c4f589ed26b127de089927c923f24f449f9358917f1bcc45f891f23e6236ca07851b0a2a341a48fc1132672067c0b380b519c522fe49e893f24e1207e1e985f30f3a1f343ee881f0dfa10b240fc79d0fba1bcc1e9924b0baa06dc1a180c7103e302c60693d50a1e4f7a40fc79d0fba0f4c2f987cd0df21bec92592d50eae15e42b785d50bea12cc9f7865b0e5606dc089881f281e22fca109410917f128c9cd803d2435207e25993ef0e56236c46e88df23e61a44467931d0a8e1e0422086890946500a259d3ef07a617cc3ce87cd0cb605c41fb91c7073e4b5435581d70aea4b941adc43f0ba1036e331875480a34e1c047805108f61dac04783fb062206dc06d89fd1a3227e457d8d211822347c396923d0fb61f7c67387a50de649c468980c5016a0fbc7e686630caa0d7c7bd8fc906b63eb206dc76b07f606dc06d8d1d181e176491e87df19ca1bcc63d891881b706dc06d85d50ed60fec9f884b3247a1f7c3798d170a2a4f9a259c5d50ed60fec91e87df0de61f8c68a8ce90a2a2462028c05108f72e4c5cb87e3172901460db80511822036e60a87e327c1014637b85f9022601442598d1915f6348466b8d011a3e14e42ee834f0eb201c4396813d103a207c06d88c70d22247c2a3847b0f0112ce02881130dee12cc68e8af91a3633fc66a85d913ed12ce08985d527e212cc45f8d0519b6348c4fbc51d00e20d3c56c48bfa7ba14743f18d028967044c1dd817107ee1ea48e387db073e0e7437586f30aea0b1c11e8015001a028c04285d10be214d4a10940f1e36236c03891f327f6333a028c1130bf206dc37b8479117e27dc4fd8d1915f6348466b8d1f0a7217741a787590e5a476c07780ed283e339c0b3879b27a620ac4168691119a233c41088c90a8e12bc3c0813d00a2244c321866f00de344c34784b311a60022a0fc3cb02e20fdc3d491c7073a1bcc06280b307e23eb41738fcc917f22fc9f9cd1d0fc6346a45fc5d527e222fc9f98ceb19b64f4c8f988db281e146c28a8d0f1a2e501e25a8912a7e7044c063806f27e60d5c1a58cd8a7e704f43f1881d23e64fca9eed40f11b647cc3f193f2917f0eec0b883f70f52471c3ed839f0dd615bc2bc876503ae08f400a800d004249c434e88bf085a1c0c04184aa917f0d0c0638083117e4f7a9c3c08f036e1bdc9c38b9117262e5c55593dd16b54ffe03980d6a7bb17543af8f49170e059c3cd93dd280e4ffc5c285a507f62e2c3ef851d12121ba437988db171e4b1423280b509e54f762ea85f50a7220ac8f988cd11b612bca0789090a2a2e2c4898b8ea70f023c0db86f70ebe4f741b283fb0fbe1ba4a0293871822303c9ea8c090baa147448486f311b63034962941988ca02dc27953879e924e1c68e8d1915f233fc67285d928314e1e3af87db0f4a1f7c7a49411283e4e1ca10c51d0a2a50729c3d387281d507e4fe89f924e249fca0dc7490f1d4e1e08987df11b6239c8f988132836059c0cc80b5283a01c41e59386a83b1bcc67e541ba58a47cc66f920b0de6338aa08cafb15e62bbc2ea86f315ee144448c54058ebe0d9492a53dd811e06dc37b940b280a304460793d527ba30242ea851d00e2479c0635405811e3d24a028d1d1a322be467f8cd519ca1764a0993d2a80b023c7a49411280a335c6678ccb0baa506628e8918a82f0f2c216540f8baa1802a02c08f1e920dac29c85f9280a1424a0b816727a620aca0789fd13f2348468091cb0bba1e6c289856d119a344c25792a8a81f142428e851b0a2a27a44f38cfb19fa472c25a940ea82f337c28e8ce6a80b023c7a4940527a647cc46d94171a0a34842ea8908a82f4f4c8f988db105e203c2ee86011a0201c4a0ac0b301a5501666f8ceb19ce177448488db23e65012a09d1f311b62422a08c5390bf23d243af8afb15fe24f449f8aed15e62bbc2ea879b02ce4f4c41591f3119a236c25786010a1214441b58af7267e503e379856d09fd503637987dea8171d7c1b59254a8131d149f75407a7a63d245c35387a70e10b2a02c11327f6246466554039812333c9e98cdea80315f40d953ff92e225bc3af8f49170e4f4c5c283fb06ca1f6c3ef930f0f2a1e9c3d286750caa18ea9fec5d512314fee1f8927ca7f34a643ec53f782ce4fd61f7819ca7e74f8466c8ce902ce0fb499c53f195fe1f8c57e531da5d628044ff8cd9263a0f741fb92c302ce33a298ed3ef07a61e742f987cd0cb64b5498e87dca7df1e742f983d30f954fb632d93eb8d5618ea9f4c06f06ae2b629f3c91919d5234646886a9088d4f963d4839ca7a302d49e884f0a7c7059c0cc53e1836e304a9efc06f15b2479c08993dd836e30129edc0b503314f662f885d0a7af0fec94c87da9e4f12dc2f884e102fa3c9a9eac1b715851bde37b8b910b1e346237bc5890b062e4a2a7c06f23cd023e047854f0b4648142a781c3011d1bd637b86f50c754f3e32e845ca69b1f643ed86e907ba4d3427953c782ea02ec0d553ab816a4e229d0c54726f213329c7c5db098e) (ReplayFast.packedGroup 6 0x10ec2f6954f821e1542aa6d54d0fce1f8c52b554d94b61fa4552554b8a7a10f42d4875f0afd552652687e7153154c63a287c8a9270704a8e53e5877605c41fb93e4a13f17b4a494eed879210d2774ceed1dd2084410e909ea23b0dbc3af831aa1bf16142c88a949e9f10d4384860c9def173c3e64eed9e9e447410190de91b33bb4a9888d92136085477b554780de2b62aa2c1191429550e1c885d0aa8314649d0553fa96e09d2a9ec53d087a54ae3b5952aaa4717cc21f853d2a4554ee2849359270e54ec286851714c554ee53b851114bd4e1e21d843f270d524e2ce9492aa731e7421f853d0be654de0b585d0aa6b10fc21e92a8aa67004c00d8082aa633bb478a90bd040643e29acc43b087a4d62a97c16727a954b62d4853d087a1d8ca95c1210afd54a61b785a9261d4f569ea819aaa4f05ac4d1552582520cfaa91c7a302e21742a90c7450b520db4987551f879610ba474ca45088629322dcc09711d115362f085508707153422f4381870616e41c0551d8bce31aaa8dc0b901662bdaa8cc4b10a1e132a935d26b0339545e0058015015d48be021865d245d545664f8c9b0e5a3282a89c36925f1544633d8659243e002c0fc550f8d6e102aa86c23904760034a80550b816e31729f3c09727cd54260ec81d70741541e394863aaa0b1af431d55038c4e08f2a31d4630d19528e02094a2aa03187c90f54ff812e08e2a7ec32529f719ec0fb54f982ce4ce2a7bc65929eb00ec90f54f387aa10b2a78c49f010d53be61e8443186d53b602c81fca9d719f40fb54e980be07d2367c6a50d9d539e33d94d6a9cb01640fc54e380b207d2a70c05929bf19ec0fc54dd816e02cc5fd54db8b163662a6cc8730f6a0ecaa6bc1f9003618eaa6ac05929a719f40fc41cd809e0732a68c51b0a1e14646e354cf8c8a19aca3281dea99b19ac34754cb8d4a1edc36654c981260302a63c09d238553160998b82a987236ca07c583281d50be1898c868acf19f48fe431b8b521e5218cc31b0ace0c620a0c141285d5306032805f0a011d0e2cd85eb0e864a22378c6f108e213faa5fc5e9096a149c36e845709c1126624c8657007a117aa5ec1c3276d420e2879082a74316149d054bb8ca6196c3c640e181c2026c01348f78c7e23daa5cc7590d121e02a5bc097048152d60e08369085d524e08385509e433c84862909b041a3b92790cf210402086477b4f219e42080c88152d18f3a4b42776ceed042e082c1118ed69ddb524c10e82051dd9524ea498edaa96752cc89f90cf048a45a2a59d4b3048e094485654b3a17a092c89554af8de614d438b54ab9d9e406c1019004a94300e404452d5861e1f0e07182de83cb4fbc1e9879d0fba4b54a5786ab03ca15d43a787c32916492ca4c41e587a61e743ee94a1295e079437e94aaa963081410590b6a95f0f4ca56c79d24e952ae2038431085a0da402854a98296020aa53c01900364b92a52d1252172092c8b154a38cbe487aa50c3d30f3a17cca25549f9026239aa4ec1bb03594f562c193d4a937071c400549984864772a4bc22d21d1523e116948ea92b1adc11d549384224242a48c3eb03de405aa47c2ad2145523611683ef2055522e008801325c94b6e33e92daa91313c4a43c5af0c0152161e987c8a9071f743ef87692531520605e80bb004d51fe38b84fb0e1d51f61ee86e9238d51ee2f694368b6720bc96c882d0bf202d423288c90b6613baa3cc5c10b860e7a230c59908c151de35784bca8eb1664255547381d2009aa38c281203d51be1fe8430a8ab00fc0218550a3a751540d881af024e474aa36d2e50fbd51ae04980c2a8d315e49fc542d8a3a50b2a33c5290de61c52704c7a91c115196347946391a620faa30c16b0be20652a2fd039207a51761bc9022a8b705dc0d7545984a642a2a2bc865104a0682a2ac1232371514e0b58194a8a31a3c03b944f900e23caa26c4b109e1512e37187cca893172c3ee5411822e50429bac12726e9511e2c38591179950fe3ce943ea88b4eec30594438ade15c495253bb8b8617041fe93bb28830ff43ed4c758bee31d29f0c5e327c115a62fb84650ad150fe3e5841b25a950f62ca8071271950ee03484a4a873209443246f78dee0682a1bc171077606529d0c5db08864e82a1ac0cb1ee54a0608c9281258550ce122825304a24502a18c24b049a45aaa17c0df025950a62c69428a85b01c456c542b922a1e02a14c5870b2a2f8aa13c5db0a9519de33c86770afd50965f2858f1be94de62ed84cb26f2152aa11c6e10dc602baa10c117027115262218548a83f17742ef8de0873b0e748ea8398a823044c611540388864e3a9f8c52b0c194f9e133813ea7c314c430653df88d614a4255445582e24f92086c455021a12329eec50d12314e7e99685e50a621b849cf924aa7ab49aca07539b8a1a12c405c93a4a70f17bc37084e0a65f01bc997537d869e30129acc5a50d42128a44ec75f11394d4622786dd09c14c760068084a5770d9495d53058b0a4df293ec36b261d49ce1fe8b889033206403580089ef71adc11e4051811e07140284f1b8e12181a37bd3a309e5014604786f700a1207e40f87c88def4bac37b4ce586ae4c12671c097047931ee42e881c93f7149c281491f80b24d5240fc7070f1d0f062f983c08def0f4c0db86f70f3a12cc40f8b9117262aac5ad8b85170e)) (q (ReplayFast.packedGroup 6 0x55643ed568790da0e12b42c1712a115a0e1269028a6e30d241aa8ba48707011c1c1529190f223f20bcc55126e24a4207ec0fd02f15a0608c83e7033d59fe0ec81d5068159f612894ceacf707640eb8398acf311942858486acef1f64ab09270905304641f88828a617197432d9288a36f04641f891b703de4c2ab3ac8b710660662b39d203061d59c608991bf033159be9a28384acdb0154013566b905620bc436833907020a7c16381ed067959a608981191751599e01681e2aaff2d4459d8443168505e60bc957eaccb135c9a355018082025c13195010479598e28e80d6ac37586c0ce556b8be255aab30c2b701ad597e3a984570aa959760879208908b0d84422565b8bce59661df81710329025604a84bcacaf017c05f5655a3c61bcc29585bf0b8213fc2bc87d8aca72ec42858bac89db142c2764c7d8bba31f2b28c44d213d593e2b985d099ef33dc43f564da3e6592e96293d0ac9302cc7b3564781723d9ab22c50d26d1590e221964287870f0c0ca56438b0e176c2a356418f3a582ab1fd20725c958f6b1885d09c2f39f473080cf1c2d58ee84f80432b0158ce05a84b12c6558e613195c8891f0414247909eab3f47cc08c816707da4e140d084af2b3d49263b583ff19e5123e090876b06c2492424791ce87b70f6cb0156378f3a58d620287da8e9f1d3c39e863aac67067c9d19626ac631ea4acb839f2c5f1aec25e562d8a1e131ab15c2b701a958a63d685d08ac302d425885df0bf2059c1f1879b033a585441585611199589e28784eea757146425893aaac4b15d43ec47f78b2e1fda92dc43d24b5588e28c80d8ac43202406b561f90120352af3c4410a9951562cb94552bcd58763ce89491296582ab0dd1f501a9478e379852b27e2478c30356198dea1f62b0ac5f92c29585e3b587d8ac2b12c405a850f2a9e06642af9613919a20aab08c465266d47ae8f58162ac1f12c416b560d900e01dab05c3d90be61f349a9cced26a558260879206ac0f0abc06356058ed21f82903c753240d580e3ce944aac031aa422455ffa38657740b785d0abfb4b6446155fb871e07f2afcc00b015d57de04995f2abeb169c04355f380aa02faaf8cb7d00e62ae2024c049137116ee46485baabdf4bc406b52d5a5aa0c22af6c093017d57ae91e8d90abd307d40fb8063071d579e2cb87f726e21532af2c1810ba157760518240899b11bc92444c9899216bc266559d87ee56743054c81abba0d5c1a78c80abc70e2c13a531589264c5263ec58718f957860b887a9073d577e1618434abbb2df41a68ba2abb702d427755d980aa020aaebc61f0c5e1d52aeac41f0fb550dea3c9436aba7097cae451d98cc24762199c11327b50cc619983310afd56462f682fb2b2157463b587deab9f1e9c11f55cd8cb619742aa55cb87522ed29c2c5f92709572604b80ae846b08d41cf55c7904204eaae2c5ed2b234824ac855c3a3e64e32ae0c65b0ea94e563799394ab7f11cc28355bd8bda1742addc3fb086156e639693a0ab6f17b42aa53959226519c2e584b90d3a4e52adac3f7238d54be1f6952eab672c846728c92ab6335240388b10ab5f11b434155ad87f610b2a57d4af0e1d04960b68124ab570fdc2175585ab0a4522ad4c3fb085d569e05982b101a956962e587d8a6af1bcc3ce93570fb1568e36484caab430fdc216412782d646e40d78093024d567e058850698ef31dc91784a6ab3b15bc9d352cf83820414967559b8b4e00dc19f959980b2021a444c8e70a362222953d38d07e24a9aacbc7a923d60e7a9a0d34125214c261a79308a68316649a055958dea33caac9c3f7077605c43d4839f038204141b493350856025c679825f1ef5564690e8554a5931f3413792c8ab1f074c18355698b3a55a2ac6c0b30339562e09980d2ab1308b41c255878016003405f554f896202d40cc93a309dd103e1f1811329f20e6c207512d8bce165caa750e3a17e50948964f93a29e46b412590e29efb3f047be824b1f25561689a877b229d560e21e853d0afd560684f859d26e255a2abfc2db01d155f630f86270d4503a608d80e8aaf715ac2bb815ca66b15bc99a5579823e019a8cac1d903aa0cf28c6c5451fdd3fc67f8918d0a8a4652980c56d260155de25584a50cae486aabac055006e021aab9c16d03b20b7c31a91ccaae3385c2bf42d78a72176c466407d8b22177c221872d00f70b5c242400180f6000403e538582ce4e12ab7c30f060e1c8c16f499d832a0f54057499b93362674013556d823e01fc0ad556b82e20efc9225569820e481aab3c5ed02e20efcab2c10f0329554e2f38597021e4a422a4c5db0a91049e09380df004d535e0ea94d6a9cf0754a7354cf842e533aa5cc34d297133962ca8ce4813f16fc04f533d8b0a4cf2a54c5952aa550c601c94a8a84b0914a1853fba85250929c6c11927f511a62ca938c887310e423443838cc20e0aa4ec11d2939050602b8140a88f1654a23555b813a08e29e4c12927912416130890481cf075c073551d823a556a2a6c5970a99526e0e1951ca88b168ca4d41bf837e5112ab1c5e52701558616e8900aabf05ac0da8194aabb071c8fd555b83764ac2aacc7690eca4a6493887dca49314ec9245557a3e617e43cd921902ce158443e44fd8ba2027e04f84fc921706d44855555861e0c1c3918754aaa71d641a78780aaa3) (q (ReplayFast.packedGroup 6 0x3b622b879d0be6163407681c107a64bac3e681e52496580c36a83dd084208ec11885d70a1a180446d91f308722abc9e98aac8873044c05c819e8463065c27180c5162e2c1c55a8af5069e3e2a076c4570fd25872035c5d7180d00260898167033220bc19c882d10c220841f785390a3a16342fc8759069e11a4464929b063e01ac03680d101da07c4152843904620022272d4bf2c5111ae29384b50de211ac37684850dba113c8e244858c761eb49604457890a1f8c2c6923d08ae07041dd8e0907ee56d4b3484550eae1ba437982c728fa13946ab8be1069e4a9a272c515016a1394ad988db033254be2d88600a8fb59a455f8b1116960d3c1f880b9287b0c74a1c819e88af121491e87e90fc616343b685fb032e2cbc0e4954d1a82115c6d4940d8bae4f8e28d86012717570c46d44578f5205c42f884571b624b2e25a964f2551115e2f8923d1a82046452c87a902e2145405a84e511b64b2c3008db70b5e14ec84f93a50ba2115cb4744e5816a47cc962819f28fa4f42242c7e3090a070427285d70b1a4e2c9f153e98ed60fec3ef538b8bae059c9f4851b0c02236c8f992c527164fd62588451816a11429f4c5d712ce25a455f89190a2e143459d85fd16954f8e5908bb90a36044c9f48c92a7173f1c089966917c24d463b583fb28193f1e05981988bfb1bcc9ca8913084651222d6c2b1045a0a92272c4850fc6163427285ad0ed60fec3ef86e90de617f45a18d811bba02d428a95b327ed17f60cb876b090a0fec3ef86f3018a1ba40e087e326a217f45a58d8717c2059c08980b307de06647e3882f0a5e203c9c58dca8bfb12140e087e30b1a17f405a95b327ee2ee4089819927a216c4940d2c511b649922fecb21157e059c08983ef01721bdc9358465167516b6272848503821f8cb3485fd090a07043f1876d27fa16b46ab8b4b1b0e2f849e9810f105a1184410943d1b9516b63f1848503821db49fe92812cd216342d680b527ea1d5c935952f1a9234cc2d993e2aa5f02d4a978bb91af201c423293c108d154be2c693d30b6654bc9e9882d10420d3c672929b01d6118465653f58fc612140e096690eda4ff494085ad016a163493593f51a922ea4699807102ce0664b3887730b654fd605a926b090a07043f1858d27ea2ee41a78d7900e258429fac759016a065c3b693fd03821f8c2c693d307da20b441791f30b66218496c88db29121ba43ef8421084603149fa834f2a5f49ac5e953f5863e0a0c7cc45ad8b1a17e45908b1127a61d6408791f31066118446d8b3b0c0211942d688caa5034fd494053fda55215e49fe52818b1a2d2c6c38be10a3a059c6e584611aae0fb41a780eb25014ff6a978ceea7eb14542888b3b24d7043c23044e5890a07043f1858d09ca1dac1fd87df0dd21bcc9359351168614546ee526ba4d6361c6f693fd17c149ae9fa811317722afc5f38167016a503c1f7926aa7eb4fd45908d8d281e593446d53f582ce4fd4b48c0b5033256ce41791f325b2236ca4453f582ce2d441f793d4a6a30fec3b587df0de61bbc3ed85cb0b8214249fa8b4b15222a3c28e93d726a2372a9fac50907f61dac3ef86ef0fb6172c2e085150a22259c4b48b3b26a24f5a272c48503821f8cb3484e50bfb2d0c6c08bdd1aa64f4c416882119ca32d2272c7e3090a0704b3484e516222ea46ac85d50bfa4fa464345fd8a2a14746ab94071a9113963f18485038259a49fa87992d2615e495495b30eb21f8c2c685fd09ca5a42b49c48503821f8c3b696932b6654be293952eab6756cc1a79695164236342ea954719255a560b393d307da4f544168b511042339466156938f321d643f1858d0eda14242fe84e52a5e5a46b498be0aa5f172c37986f112261f7c21187130e2a1b7435144e58bf214545908b5102ce4f4c29c882b105a232427288cca7eb1f8c24281c12cd24fd42bc92a92a5e56ce5dc83ed2d2154be2bc92a90fc65a54ad9952ea55312d429392a8aa5f361ca978decab670d3c2c695b316a2363405a81672ce201bc66155b3a81e236c46f91f310424f4cad956958af21f8c284969525565a4ab4ac5090fc614542888967167625a42bc85750ade17c40be85d1096e1344972869d09455a4e5a58d8727a620b44108ce519794fd624287e3038259a467787db07ba4fd4b48cbb9157e2f9c5f081670a2a4f529fac48519de1f8c0e0966927ea2d446c68ded0a2a02d448c85af27494fd61a78197090a33bc3ec80c50fb6108c21083dd0fc60704b3487e9015a1024028969127ea4f542db8167274a02dc5905691832e03145a580b305623e629fac51516423e2e05c822d1f1512163f487e30b1a17ec0cb8b2f039235b40b384851b52146c2eb860111b647cc903c0b327e912160b387e30fd216349038d4102421dac05983ef033a20b48f9933111b64b2c6db853b0b3a427c08384610afe11046cf84630a3a12143448ca0a5971754a0789090a2a367ca038db0a40f059c3f187e914b21db4aa6858d0bf204643ac93d307da20b48f9810511b65a446db859d2ad21184903873f1b3e49c4484851d0b5a16cc4648db108c6149c96556918bf214e49ea88c90a12145423192ab1b615a3e25b92e4ad1b1fa49a9c79d0be60f6492587cd148a290c9a9568b9e8a436c101911aa57f15dc08f92bead132404938532b8f3a33e499587d8aab3) (ReplayFast.packedGroup 6 0x1f7c3d280bf0842007c93f8794826f065c2fd81c90202163c08984db281617f4416882f10420ce439d81370a2a147453a83fb1a8a5a646524a7581661d7c3ef86e901da02b467e41378b1e065c2fd81c90202502c2fe91f311b618042ec8553026d1cee8f988db2d4218042ec8d872d5235e22fec1970bf60724080940b0ebe136c2d6858f2d4217f46c38d710bb201c448480b30e7517f608980b50332067c2d883dd24ca1f7c46d86e92c9504060cb85fb03924ff400485fd1f8e47cc46d882d10424f442c78113032e17ec0e4852f0202180428a8a751aaa5a6465d41018b1e1764b4f8aa302013f1e0898fc6a7a317f40cb85fb039200249fe81131f8e47cc46d93d11b9237cca0ac5d912114f468f988db0b1e1454b5492650bb237527e3c1671f8d17f62c781970bf6072426d80091b261764a0a85fd1b0a4f4428a90188bfb28d451985fca7a3163c0898d85016a14540cf860107ba236c96293d10dd21f7c3b58d310a9e3242a0ac4db001235dcb3a851d1212239c4099414a7974f2c3ef4137a3e6236c09b851d2d52503c6f641379b9604dc6e7543b8b165aa209bc515281d0406226810d08c2166405380eb0202496ca1d8136ad53147405a96a8896f12dc35e56af80de322a912c56d244950c62cd852f0d42113423084a70946016ca1856a18a2a14746b856759aee01c45db44db89b60f1c9a454c38a2a5a9ca615311820e4c4299fcdb52ca23672278c0b52cea13c298cc6e92d59355e3d48af089cb0fa415b80b3054d136e3d496a1038205c42f880092596139426d875f15e21f6c91e86e907ba355c5978b1116962bac08c82b303de02e4429819e9aaf1f6c1ee96ad2d5e355c65e82b726324e3226dc5f102e21ea49658df316ae36f428a83e92d4e236ca0784db1bf113962f881710f524b2c1ad96a1038200242ec87e7247a4cfc27256af8fb60f74b568c991a724e3405982b503de214e429882ead5b1f6c1ee80b50a2a25042ae8559274a16dc37b44e5965a36bc69f851502320fc4b4984e511b6503c6da533f8ebe16a41df810506da4a9c99f44e582e217c42a1965109ca249c6ce56ab9bf259446ea56a988ca05fab53c5152d255a9605c8940924f145405a858b1212119446d817f258a249a653cae500e2329a272ca551b6a13946d756a395d201c4655561d81725872498c93109dd5a862fd81972d4207229c5d38b281d56fe25a95bead431ea41fb92c10fb95a7e2ec85d51bf15a660379698ad3b1a84253569b80ea479ab4cc34b02791cee08988e71026237c410873b02795a5e33084e0ad2b006c010843d017e1402b49d2c523e602d49b1c19f033a15949b1568f8226067ab46c36b085959ce059962aac9f169ca9e564d8f3a0f642f9960b0f9a007c0089422ac7f4764b39558b8d3a562ab14c0412c7158761f4819eac230fbc6924cf38f5205c41cf91eb081215d467955c38ade5544b1f558f856a035aac5c6970c750d6e29e835aa97f1bcc4fd548b857a035206dc0db060d521e591947d8a2a365a9fad1ad228a09248b7539b8a3a144459353538dc214bc27052c182e206240568409073d118e23192a8a54f0764ac7528780fe473a903c81711213e862ea854689b717c429d84db213d3e2e034815e93f712d44fd44e58a7612d429386f109c929d61fd876b0fbe1bbc3ed83cb06be56b416186fd0e0629d26bdc2c30479352e16195a0980f02e45a54a758b961704270843b2406061418783070cc2076494c4a7389b2134c27f488d911a23ba538c18b0ba1254e05a874c824b03fc092474da7a21594279473bab1604da2d6c167240d115e25a852519e108c603880d682ff20bc8f992d911b6521c27740ed87de16b2004c4570f3a00240b883c72a465424b05400988ae1e743f4800901da287c510960a81db002411880ed08ae1e743f4858d02ce4d4c2eb851b0c02236c46e91f30d224f4c0bf87db07ba56320bfc79d0be615d42bc876b0eca1da45068a0b1a7233b43799357250e1f740bf872b07ba17440ce84b9016218ec282874d0a5234ecb218d3489c706741528339105d002611880ed08ae1e742f9858d03820f4c97593ef03ca492c1ee84230012138c2eb851b0c02236c8f980b3271a067c0898b9889c71e743e68d7b09c633ba004c1e507ba163460391f311b601ac3ce924b0f9a4bac271895319de1f645ea8d4b14e229d453b8a730dd21cec05980091bad301e0b3958c92a7580c3ce924b0f9a065c2718cef0fb2031468386fb01660ac47d044e38daa1b6cb01879d0aea138a118c0ed08ae1e742f9858d0a2a02d44a0857504620f4c3e6924b2c061b6c36a84e3a9164772118c58d08ae1e740768515016a25043b587e90462138a4a0c7d90fb61ba41ee95b3033a16c42db8601126213c2271ca21143e1e742f981972c6a33b40c487cc846303b42c68167046210e628a85d70c02236c8f992c527e908c6b46845681db115c3ce85f30fd203b40b883c7247a12cca91950924961f345818ced26ae2c9408c939b164d03b622b879d0be61fa4076961d03820f4c97587cd27de079439583dd0846138c21c823119de24d44998cec89c7251c4a29357163108c62f982310bae1634a7c882d23e6233c46d86010a1210e437995350e2a4d5c34294a9128110e63ce895512a6582a118c79d249625444a793571679))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb437897178dba18eab8ac7490ca61e3a468c43711a15c4e3af87deae2327fc5009482ae1f1fa45788d22aa0b14f429f85c50b8e54123fdc64d0ff557c6af88ca7994e01d40378b34abe357c45e6570d8cae117ab85c4c308fe111ab84c5a30c1d072e32580312c02072a3fdc545245a1fec39a57078a8a48b43fd8730ae0b01940fc57038b961f6a28fc4e90a3d48ae38e80dd24555c063d9872e86eb5bfc834837506fe40a2b7fc37506f240aab7ec6a704655bee0fd81fd00c615fab7cc3cb0861580641e85452c015bde0f78f5cadeb5534b79ca5315421f9454e5471ade64124a388f70ade75bcc144829b201d5bce7b082831eb95bc66cd85131b595bbe00a800d010d5bb600a800d01051c9638f872506195baeaec80552472030207ac0dd01e9074638e81d0ad7b0c4cb5e56e98402078ab73c5cf036550861a39420adcb02e4b71c119033d5b8637992e527f14b4e2c992d2adbf175c28d9264abfb1524afe84eeaa2715ec2b69512adbb0ff40f256db80aa51aab6cc16b03655b5e25f854308864d1c76556d5838e31aa67ac15d19ea0562a3dc107038251ea138c271242948a606e85450e3a03d49148732ada703d4903844aada30374078446d88da12a2b67c021002602bab66c01f002202bab65c4b90a0d5b260b3879b2d8f5aecb62c4b12c255b0e3f18a1aad830274120556da93e0352a97d52f2ad9581e1599606ad7f10040bb93a7238e15f4a8781b2ad7b210441381cd0c2e0742070c1bb023a1d7c952403982c2057402a803901c15aee0b3811907da0682093c185024d18fe31f867109061a3ab5ccffd048a40a2b5bc055010a0034061563d8f5258f2b5ac4fd28011e063968780ad6706dc0b585ed021e5ac61e5819482e7024c04180272be605cc074481f8e8a207a96ec3d3038217cc3a287cb0b9e4b72b55c50927a95aa60b5835aad430d7c21752bf8b9e05b495f567582d64ef40d5565183de0a9ab25c6f319b9577627f850308e602faad9c5a90f2155ce85a90c50416424aab6cff71ff60884802553182d606baa97d52f042e084c831552fa08a086c81d5521a0163f642a29000a9731ae411d54318be61e8c1e387cc81e74ad407943d787ae54c2228d2c523e61142118c51d046150563ac834d10514db63af91d726da1704a05c7030fb14ffe91e876b04821ae43ec53d78ca61a8a9e8c1b9276d4d0e28a96a723ee4c6646d933ea62304740de81b0a4d706e48dc4a8f8f521f62543c38b238528a61b7831a8e9b1aec11e40db81b60c2a1cec171014e02b41ce45b182ce0f8c0ce455d82421d8c9e8436789b6065c2d8874d0382157428485150a3a28a43f395210ebe16a45478a911b964954350815106ce12ac253963508da4d0a514c1c11492291c490455d8e9a16c42ae926b1452503c3f3931926222a2454393fca6332a3c548892094534c6451453d186ce4652935ca290aba1d340e085b124d6236ca0793d09453136c2ae8a29145616c49eb8d8727fb1cdc67c53d789b615743a681c10fce35922aec5b10ebe1d340e080b50aba4f5c0b383e3033a5a4ca1d91f711b61ba4a0787e70fb21e749fe96512a922a5c49053fd8ebe1f643ce85531b9d4f5e2ae80b50b621d7c3a684db27fa5a4c46d940f267e1f9ca1d91f70dd21f643ce93d6a7fb0fa42ae53d79af259446c6455d816a16c43af874d0b5207049fe81670aba5a4c0ce88db287647dca0786e90fb2154c5268a4b1b321a7c1b687948abb4ff40b380b50b621d7c3a681c107ba2e249eb940f0fbe1ba48fb81990aba18042ec85531b6d4ff63a681c10b62136c9eb940f1ace4c44b288d6d282a35829ebc5b10ebe17f446d469f8d3e1a6494c53d19b564c44b288db1282a365a99fc19f033a1574a974953a58a47cc4a95323857e4ffa3a6c5b1020217ec0cb81c90e9a145428e93228e9b17ec0cb81c925a2136c08085b10e9a2ec42fd819703922f842ec931912124c8ea058bcaa633236c935d1f30b591d363af874d0f3a4c64578474d8bf6065c0e4875f0bfa236ca0780b50202136c2f8874d24d6059c0ce943b0aa6502c5e6526b97722ecc2ec890928622eb23a6c75f07ba1f6c3ef87a507de1d328fbc82f2b664b642ac84f28e9b503c4bc897717662e6c93845fd816a47cc962969307ba1f7c374874c8b6316c40c493488b6317f40e080090b6214548fb45b18bfa070400485b123ef36bc3f38df28b6316c40b385fd0382002405a91f72d26067446d943b281e4cfc3f396aaa3ef16c42fe81c100120f8c6de85d923ee503c484933ea3ef0f8c1f68d3f0ed60f7405a88db23e64b148fb8565264613ca2d8c5fd0382136c0048d6b1b0a145405a83e92d26236ca078d8b2ca235dc484943b0b62067290cc7e71b2547de0b38199243247da2fec5fb032e0724968810100122f7c080800917da176428a84db176e0fbcb4988db281e24245f2926b17a104062fd8197025e07249688100826f006400f80be820304bc2fd8197039204042fe8136a687113c94c40ed816603b25cdc7470b362e6a080c5fb032e04bc0e492d102014c0e0b89572a4171644a5c409f8b9a027a7d0c5831f4115262c285489f8f169cab64d558d7657722d9c5130b653516289920a891716142454cef8ed64f5a53ac58926051cee28593428bfb1d7c95494bf0de633bc2b6843d08e6) (ReplayFast.packedGroup 6 0x5d9c4dc902c8d8f408c823824d049e3fdc81e8041031e3f7cbb2885b0d8e0ba4180903920965714bb197678a8a00cc915485b831e01041ec83cb05ea216c6d4903b068a32d2bb2c3010f66412a42dcfdf05d20c0481c904b2b8a03740e8885b0d522164bb1c9b920815d8603896609e233c4420c5589874a56229b1d58108b52066457882b26c501b60368818aebf00dc042574fae9e15221e8c3d128955d76038851301a55d6e32a883190ee1a8a1a4c3e3069220c49e944c98d921322bacc4650a2613cababc5c715e1568e25895a2a3d316a48f443db8be60f6a8e4c75f2391527ea4f9322aeab1d7cb96878c844f07bc11357539cc61eec734417380aa00dc0b955fd896257f2ba8c79f0ecd5d3e45e92c509d951263af93a6a4fb166c3a5927ca79751249e5574d857e035aba5c51327115d263af93a8ae8f02dcb3057458b520db40af56738b221cb4a014f8b86863e2a8fad58d23ea59ca80cc5ad0a364062ac6c3e92b195d0e20c871924ed5c8e03892d3082e035ab8ec1b52e451ad62f9879d09fa5c743e644bd8d6a12f2ba0c11306a23202b9fd345262158661b585a50ebe4c3c3ca87490e721a7cb0c56f9838a5be2b9ec1c523f55cee2b8972eae73047495144ab8b4a12aa19bc1d903aa0cdab9bc1770f5210041cf4fd5a27e443c1468fbe9fa73f4c84c82112d153f4e0ed821d2d153f460da84969d6b144c75a87032e6a3f4a75acfd51fa2120475a57359d5e12047e7560583ee53acb025733a04640f41258ff6878b1b8c1e2444d8bd21134270572bae5a1c32b28c517281d4efe15a9650a49f047c9df442b85aa0fcc92783990612097421557298fc6079460a4e8b83823a2ab93c019003e030ab8dc11d03550f0e0b883c2adab18bc16f56978bbe568ab33c3e907ca0f8460b559b88863672aabc11f1d7552d604d816b0181193e32796669f130a3c7c4549da84a125c20254258242047420253c98de62bc298dc171072647aa974c75f12ae1bac377972aa57f0f6493651bf80e2103a8d4d23d297252543ec50d1a1a250cca129122a1a342dc8688249214d3a2e090836925f64b3c2b7959a9d0f1c04b964c8180de16248df94f896a304149098306969f1674083909f137617b40ac815d007a4afa0bac17503552d360458ec6968b1df43bc91a8846b009c9238234966b0fec3b5857f1653171c3ed4b0b8a32122e221848a95f3119428980b50ded2b9651486552a512b460de970892af1bfcb9648cb834a03120a3c155028e15fa3bac5910a264cc4410931b0eea4b4a304c4650b2a15a4465877d100a4b4a27ec79d0be605ac0dc88010ad615bc2b887d909fa125a150c9570c122ca41fb89570c122ca41db8af9169e2cd4217843106be0aac5728b0b03de3204568941507e2218c19c95b503ca1ba45a882a7054202e41158b4528f22be45a787e323c62d32640c9570c124acc5944b358c122ca47438af9169e182459481e50fc62d4258dc1b7085d2be63048b291e92255e4ab8b4d0bce18245948957169a07143048b2912ae2d3457c8c8115ca06fc5688b1b07de5b541e491d7276a18342188b4f166a57c4045870b0d123cea640c957169a182459481bf15a22c6cb6a816707f62c2c74591d7169e2b9464092a58eb246da745c6091652255c743c1c516992be657c969716a12cfe1e685e525d12be657c8957169a2c6c3048b290f360ea49528b4f037e2b442fc8167079607142f393b727c24fc43068b35167e2d1428486c90bbe12c49e488af124a23343de8e8b0eee1c1474353c9896211949ddc0b909dd4a964ab8b4d0c12493459448ab91561ef255cc3cb296925661fe83cb036e05ac9dd8195024f042c093403987fa06ec08e949d03624a942b7803892af25644ab8ab92e4e2d3c3f1964116a12ae658d860916522ae41a1836b06be2b945a78b0b0fc61d645a896dd15a24cae0b391b6957325644ab964116a217643f18ab923962d3a55ccab90c122ca458d895912ae15bc9e49255169e1f8c5a896dd24d24cac5688b4527ba2cfa9e4c56d157217ec58d8609165225644ab8b350b5622741fe8ad112321444b94538199da1bf492c53118f360ea4ac44efb8dc60f5a304d6970c122d343f38b508ac7158c27a46099df62b442fc860902ce5a5c5a8879b0fca2d3c2d0955725721ba43798b3f168a177c05c84b10b6220ac41788cd25b2157c27a52678a564e02304cb1b2e362d4430487a91df62b442d0875f151e48f4585811925721bcc59f8b45017212c49d28509272d3beeb988b4f2d2e5cca304c7e5169d12b60de85a302521dac20193c924ce4c4425685c90c1215fc27c8efaae671f945a8572f8bce5cbab8fc4032e3d5cc62f385a12e5f06e4305572ba4f21e32aabc75f12b2255c92c8a8f2e5a2bc4b898b51163617041ee83a72e5e5cac2d091d723c64e042989365168a2cfc1a184b10bbe106443f955703722b42b97c2b315c95cb693f87a515e15cae3f38b4cae53145c5a292a9167d5c9e4ac895712415c9626d956aae470474b90c10506da49bab8fc12924d55c760b584de8273045c1a781389def17cc77b56978f3a25644ab960aaa6f1e742f992590fba15d43b5953708095006a0087e0a73f14c437085e50f9a1f249cf85cb2d2d0f163d183c50f995c6e4ac89570f46582ab8cc5a10ebe1e32376c527238a)) (q (ReplayFast.packedGroup 6 0xbc32486a71fee4014385900309865c2c35488ff0d961ecc44640f183a201a407980050006580422592cd200a1a1c0ac8fd9026600bc21b819305da3fe406e8353102a03c21a9c6171eb622b47f9820d2d79064e1248ff7005e19240c9970b0e16400a0c9c4412a42402c7ec81330c92064c1a987b317cd0d4e44883b10f5e0f3439a8bc106a62df2343c18f0009185e0e78091009a1fba225c1d101e60014223818f06024224831802f1fce04cc11782e920a908be2a28649045d111e1219214845f037491486c92da50746079800500060924b00824301ea074411792151d9d08be12194f720c60c0484482ff05d23f9c117905483a3090cb0080030492001407980f51d7a401401b81d10942111caec818f121657da223c0f32c02401400182491fee3d6c38082952011074601b80872aea01647ad828d1fe503ce002800304925804121818f01e603d617a88951fed03ce07a848108f2001400182492c0203cc7ec8eb71fc63f7c01d92130116021c67a82e91fd64cd402c811f0b523f843bd8fdb067a083c1898c8481e703d42408479000a110421b80032c0200cc0798ebd259a00dc2238ff905da402ca9081930ef6022c0438cf500b216a40e88ff2888f3af422584472da1112e06e8ebd006e073c40b80872aea012c7ad80910ff1060e3e087c523ba133c0c1419383261552079c03301ea120423c8005086e000c0e7830105d203cc76a90590076021caba80dd0116012c7b9812f01224ad4b6840f3800a0ba401980f5090211e421b8003039e15142258ec7209a00ec043957501ba022c0258f63025e0244079444b800a0ba407a848108f21dec2a28041045e3b14043808b19ea016408f926f0b3a0744808422f8a8a00cc32487f108961b24bb340f5800a000c1249601045e3fdc18082ff05ea412c7ef80f5207509c61089012845f090cae6800481eb1dec13840058d7e580490480410006093c124903d0c92090c90a921320de41d40028fe5006608bc82d82e3209e1c7407a84790eee5c1a07ac7770e3a00cc2a2864904e21cc4240890f1d921ff407a8447825e022a117d0750a8a1dec1388479090208bc76442718066192491697070d52185c479868a845f41d43bd80870116015c02c97212ad240540e8c20f198100161278249207a484c83a82430082487c30e921520de0be4177905b209e001423c84811d92041404540058e3a1dec12780051d920744308820f29ca40520e8c71d0ef6192447788d72e0100163bd8649005e089411784470d921cbc91a8610800758041218ff504e211e4b5c902d0006409cb99902904aa408c39982f91fb9000eb5c902d0c9209c423c96011fea1a1cb008ff504e211e4b5c902d0c925d8c81b82432052010490a82550f76487c81890230c3a1dec3998fdd05de409438e872f120e243c42088270d52001480688f1088e000c01781d11d820c44a7648f1ac023fd413884792d7240b43249763206e090c90a90310ef640a43dd804104aa408c3998fdd05de409438e872f076223c425f8611044a02bc76081052dd91cce90a903100661ccabb1c24324415cceb5c902d0c9209c423c96010d0e3fd2916c03324591a1e34382ff00663f72b5cd6011fea216612192028d0f0bfc1808fdd206e21649164271ac023fd41218271242a40c2138c6871d8258047fa8243240640b435f848104e20c1481b82ff05f240a481387bb044a1f2465642718d0e3b04b008ff50486480c8168481005e09c43998fdc90b30c0481b854510b11cce901902d0c92484c81b8545245a22441d8885920521eec39a87330ef61c7481382e32049216617482f5204a1fc481342718d0e3b04b008ff50486408c12a902904e2480c818902d05fe0bd424082231fba409c0ac813316ed1a1eb008ff5048600eca7a86630cca40dc81696ef011602bc0978105097e3f7442c80330a8a1a1ab41c0570292020ab00c24d04a6408c35f9067048657361e582c48307060c2e852cd9ff6093481352099fea401c1278ffca40f010c22e92092435419e83382572d05419e819824b20e126e63f38b2c912b1094162488d85ee402a42dc5790f191e5e818877d204d1b1e843848120fd193e84692cd210d18f63ed841f05890b4e16990670efa4222169c7790eee418a117c88d0c21078e31786e681ef03dc121822f03c618f4327819303060b4c3f983d90dcd193eb9982472d710b4e0c982d28c7b38b41228e2885a7063c31e865d05a6400412290408c7b3f7c1228fd885a7196c329863d048600cc169904b1fee41143638ec3043a193c24096008d8f15140198037015e5bbcb768479025e48b4343d20701f1186e23c808485a7063cae6865d0cb60914a9082b10541078e117824301ee38ac8118ff504a240a40c7819303063f7401887f305a61b9c31e86530cb619748189037205a085c2a281e3107620f440b86a901f248b4097847909024e4c76042d384a20f64814422f8486528c07bc2430d8e216c81981cf048e09148389007031e01047f480af0602024c84695c505d23dbc4dc905720fe037438e84370c9a151401982a101ee032c40a881b1da2209c44a879729ee0b4c9168731210e08bc343861a90b7095412982491fea40a4020818f1fba0c04ae290370c8e0ba4812885b0d920bd481389b9205a151401987f110b1216e7ee95c5206e) (q (ReplayFast.packedGroup 6 0x1e34170870121e1337e487814306d6023c66f87e71a0d337e3af87db0f4a5c4c5028a0319bd341e3af87db0f4a5c4c4fc89fd19bf49fc93887490f19280687290f106f243b2225c5d708951a1e343941d0a2e341a487d285028523c619294ea808f011c22d48d7a76e4b8c33fc5e100a10ec62c7837f822e5a620a1c14311e2031c68f837f19ae0ec40f78fd911e2050c4fe89f912b20ec20e1c82928724e320a1c3b111e20dfc06383430286277c75b96dd096628020a1c8d70762070c1bf84b3028619fc3b880c70d120d0c4878ccf2656337a487c8d70762070c0f2841f2dba0dfc7c481430d0a031ca3396410032007c0e989dd13de03240f780b91efe085c7ba48d78762070cb6e89972c81070e063867f0fc60ec447881c306fe33d478188d719d6243c60a83fd1bfe5242487c67f0fc60dfc0e183b111e233d446b8ceb02ce050c063837f11e233d43b88343236d235e06387a925660fdcb028c1503de0fc480b467f91ae0d0c1d8837f19b2348c06385d911e20da4487847a883707dca75867f0fbd0ec647883b0828723c41d8814306fe106c4ffc9df13ba590220dc37f11e2050cb6e81e508363e2425981c3018e0d0c5008fdb132e27e44ff858d0eb250549f7885d0e5650aa500c99913c228047eec16725493f6e06381ef0be64eb467692590df2406a0a1c8f106fe031c67a8eb71e0607bc0a18d2312b23054a0a8865104a4e3457f414391e23c0c75b837f19ea031c0a18d1f12b23f6660883f1282a219441282a92d76339c3d495b507ee581437980c51f090aa60598afa828723c47818eb706fe1f8c4ac8c130552107c1fb8fd929f6050a154c7e306fe23c467a8eb71e06256460983f1038641e43f1837f11e233d475b8f0312b2304c1f881c329f6405a0a1c37f11e233d41f887e303860d0c67481430dd21bcc68a80b92d7620b4417886106720c641548379079640520a1c7e319d2050c2ec88f11e063adc1bf8cf506863f6c32987130a1224641b4847a9fb7031c94c86a30fb24e543ab8d15105202e40a7c865104a5aea0a1c8f106fe33d40e183430c3a21dc37787690cf25c442e085c70b9e1ea420d83fd032a33a460980eb253611ec0a781430afd3f663f181c3018e2bf415a90449f1307dca75876924b13d2e609972918213c0e4fc89ff0fc6280a75bc9fd140a1f8c50041af836206bc2be85cf288137fe0fb94e903ea18ac00591d29a174fcc68c4cf7970a04645ad4ca78caa1d5431486a2961701cc25648f186fe23c4203949b06e123c60e1837f011e0f2c2f3860d0a1248fc2c085710ade4ed4a4d91fb018e4f849f8808b167e23c45c28cd5199e334499796d691e3031c5858d1b19fe303c3ac88f09617022c063853916161d646538b8b11e22d6a653c759018e045c9978ca719ee2bcc67e8ce50bfa207267bc759018e23c634488f0994f302460686890ad12cfe0b59675007e0652585cb951a06343403a96d691e3022c063811911e22e446538d111bfe15a2478c8f115562e3c957848891e314e403a85692dae341a1a9c56f167e18320e1c3530386071404741c386a60dfc20381c306e10d4e4788cf716161e7467d808f06a627fc500960a99f710840f24cf78e5e023c0e08b950fc62e4a585cb970e3a2c2a67accd919ae1f8c66d4b0b8382023a479c51b0a9d23c6478812f06fe0dc421080c7068607944798cd91a461764487cafd1217045c2a7942d0a361454483cd031a1a501c68a48f391e20dfc0978371084207943f18009036e3052478c12f06fe0dc42148421018e0d0cb7c81b71a3e335c57d8c110b2a045c3ac9699103a217441444ad8bb62c2a1bfc35f06fe023c3f484ad06c20bb41ec80c7265a022c3ce92f324da0b1419282fb2eb62362477ccf708310dfe1bf84ac91af27fcb2044ad895a0d7c04748959e9604ea448c5c125ad2236037881782ce59c231ec58f00de0ad428a80b701ae202440792c511c25222256c4ad0e5e1c72256c76b2352101c06382b3095a0c9420187c70c7a0b14b0b85c123c60314a8d8f7f1f123e8a31ec4ad08061f1c06382b30ed61f5437987f9017218f4062949b0fe3031c2f392e301163a8c9579226895b031c15984072ba21bcc25687c707d21fc23fccd170fca34523f8c0c5058a546c7ce44ad8ed61f6c2e092e30b9e574437980c7056646a491e8407025206cc16284ad2d6e159c1a08f0305c64abc45983e115dd1fbe29892ec8f8f304c3f28c148f8b1f3417b87c68c1317dc28980710c111ad61ec86b48f8301c4af792d28763023c39783b10e391cd63f4837e8e671454398c41924be503a397c7e70fca347a38ecd210fd2348a365c07125a60adc05b95ee8d17170457846878d0e144468546879a02143467d44ed8bae1802225d28109d90ec61a9837f93fe2804b2043538fd20bb64fe89f92c810ba64cb89992c810746b978c14834f01342408077289e184204dc1a70136064eaee80c481eb135c98a40f38cae4f12002c2430589000eb008003000a1afc9048243049257347fb400581ea00140018249048603cc42c904120be0c04840921520fa1dec1749053058a10741e683b70f1e41dc3d9837f1b2503ce0028003049e090c07940f5800a000c124824f2c021afc12180f5241203ce901906a81e315fc19695fa800b000c1249601000a03cc0e880f105ea) (ReplayFast.packedGroup 6 0xaa6154881690a70cdc2ff814310a63044397808f07fa242a429c5ff066e1ebc397808f01c211ec0a182a90226241c67383ef02ce0684416886110a60f2cad648539a3e214c66b4907866e1cbc0478143077656822ffc3370fc617fc57e469f87f657443778cee8bff1ebc070833708f61f8c39785d90d3e304c2c7808f0bfe02cc67493f7123247cc46d89068d3f1a7c047490b836e10ca34fc3fd0286031c57e869f19b21dac1c48129067e57442e7856703651a7e1a5890a866f03844fc85d90fce023c68083370d3e25bc1fe87012e2525be4cb89991d0d1a7e34f808f0ebe050c3ca85a50b360144a218997133230240638ac30a3a5a6c60283fb11391a7e047875f02862d6c4b787950b360144a2143379a0227e43f3808f0ebe03840a1819719ee0fecb8983370fb61ba43d28d0b12e225bc34f92710de61e3c5c5866101162aac5c7951b018a3ad2685c7e7011e0fecb8981970ebe050c92a87010de6031c045932f0f2a546c062859b00a23a6a67bcd0113f21f9c0478f490bb203840a18cf71a161e3c98785a512de2bbe0898d1315dd25be4b8896f1d0d33de0cb875f02860f74b8992550de63c4c5c58aab171e33dc4934f13832e1d7c0a192550de61c0406394eb01164cbc062951b1d623a9c1078e9e9a1727e43f3808f1e92038468581131e262bbea7c819f01662bba789c0e113f2342c08985d91a261d7c0a192549a2747cc46d882d1042163c063932f027a0d2c667890915d9342e0cb87e7011e3d243af8143170e344c67b816724aa1e545c58aab0b3614749ea8b909a03342c3a58d009a33006c012812d2b05340607089f90fce023c0a18d009a271e140a1897112de472a685c9f90fce023c0a180e10ebe1854680c05119bd29d61fd833e93f32bec0a18a75261e1694680878f01c22e4c4fe89f900e2031c04582b52e5a1bcc4ab87011a26144c7894a7594ea27f44fc923094eb27f44fc8d0b01c22e4c57d97130ebe2a3c673814313f227f4578869f1a0201c42e785c107ba1cac34a87950b3634642ee8a75056e0e9c7ed8c110806335c08b83471e233c449694fdb87ba5d040634a759a322e4c047805107fa30440898a7501d65ac234fc75f0b4a1a7c3ca4f259e4a3bfc14a8ea69fb3440c10b90ee9a171d2494c927b15e1038668580e11f9327f44fc89209a1703844fe89f90286347c397808f007230441548d0b19ce48f41fb91c719ae1bcc1f880c51f5a0d340634d0b81c227e40a189fd0e5e023c01c8c110552347c1f78fd91a16335c090876b067e57443ed867d0de64a640628fad0efa1de47e486551f993f66070872f011e0fec66b8d0b8e5e023c07089f9028627f401c8c111a3e0aa4500d6bb105a2184429d415018d17fe059923d07ee471c67a86e90de60fc49a18d1481c303843f187af1e06050c3f3808f1d6e00e46098853140247cc46d85ff19d20fdc8e386f315fa145468a45ff8bfe1f8c2ec890715f9337e1e58434920f406428a8909120d280678181431d6e00e460995931401214e42987e30fce023c07087af1e06050c75b8039182655a4685940f11b647cc66f8d1501724fdc674923d19ea3dfe1f896e499bf47cc37995b51403280467448538fc61f9c04780e10f5e3c0c0a18eb70072304c2ec85f510a61d4c084873f24e256d4b888ce907ba0fec3cd816719ea4b0c41591f311b6337c30085570b16233468184af08c2244c68684b11a29337e084850919be34547bf8d0d0a362bf27bfc4b525521bc4a344cdf8a22143468184611a19214e3f187e7011e03843d78f031d6e342c429959319d1214e3f187e7011e050c01c8c1307de059c42993d5281e046446d8cd923e60fecae8819d0de602e468a48538fc6050c3f3808f0072304c429882b140316b457e48538a12059c3cd85390f5e575c39585d90bea1a444668fa1095e11042608d0d121e196c9728852921f17c42704853abae1d5431487212dc21f6468a86e92d5a2bf2070c7e7011e050c070892110a304141e592a681c31f9c047875f01c2050cad98f492a9626644f083ef022249540b389e90e9627d49ea85090a2254d44f842278ebe5cb418d414382860dac047836d044e16849cb972f058a1fc606382b30a5603143f8951b158602dc60642a7a1e23e6c1469122844f050c1b1890f02860a9c2d4836b011e089c5cb87e71725089e06382a70286243c1b5808f0f12166c2d285810ada0d0c42887e719ae340468c8075044d0c66221873a844f177408b83e503de0acc09e881d1046208442e884311060c641138419058e076c1d187b5061a03ac53a48519a42336c6828d1d0baa5a6c28485110a2e345c9558d0e854f050c1538563a9d65d5caf442a7921e050c3af80c70686337c1ee8a011c122a3c200808f0dd20acc37982a70fce336c60a8d1703de02e442996e4854f335c6088d1303de046415482a710aa2144412880310c2068418f85b70ac528060a1836b140137fe7f982172035341e10a8ff29403243c0a180c7011e0acc68387e719b607bc50086f31a2e1bbc3758a03140a1d7c93c92e90f1a1a843808d050a2243da500c90f011e1f9c6758a03140a050cb87975529720bdc17382c51401341e063808f056627e44fe8cd71a42339c0f783a71a0e5d5417b82c521e1341e0478d2119ce0e9c4fe89f90ebe1bac37792792392)))) (q (q (ReplayFast.packedGroup 6 0x14401c81bf080e050c39788d70cfe1dfc06287f12a361dca3f8c039028630345ad8513016e01c47d88ea70a624e4a3e0c0b50a26119408993c125a519fe203867e8eff00e40df84070e5e235c6048051028633f405a8773838a03147b14745807206fc2ff814318262bf43a285a3038e5574b8492b9276e346c2958d0d008e340c22180b3018a3da23a2c5ff15fa00e40df8c1300a2101c46b8b951a06044c969881d23e64b146a28d150cff1bcc33f46b58ade48fa22cc59f247d011e023938302b1031e82f886708b2195c16940518e8a0ba401c80c700a247ec9db93e10ee61df43bc834d0d6a4fa43078cdb19aa333c66887c119a51ad63a280c700a21dcc1a68039037e17fc38186f32e12183444886b48ee700e49f093b7018e06fc2ff8c1315fa340c6868073016614643b987030de65c24062808b1d5d1dce2ff803923f6346c29c81bf182617e41748d2327c2507c68695b527d2183c6748cd92d923452343c1672d8d014601c8745018e101c2ff81c700a24bb438193e90d0e33641a58b948d0f1dfc3b993e92b6a00e40df84070bfe235c343867f0d6a1fc408c834f01722e2c5c396bb0b662aaa35ac039080e235c3bf877d0d6a2e1233fc03923c619fc307d1e30a561704307856f0fb11fc6669834f171d1f062ef807a8e8b00e40e2814319bd1cd6a4d8b948e5f526c01c471d8efa3db235ac687199e334c576811300e2144c244468798264df45ad42e980720ba404783538bca48fc0e2835285d300e41748433ae5e15ac35a42e98072526c2ff82e9172a2bf460984331a2a02d43978d030b261a1c38e472fa65a00e2219c0390bca478a174c2e9007217948f189ef13e25902174c2e900724cb44f489e72c810ba63978433016a0ba2397c4330d0e1644174871d8a26119401c949b0f3a1c7441792d9275613bc2db934d0ade1d5c95c85b302262e3238ed68113fd1a1e28984650072526c3ce923d2c2e1ba427988b71066204cb30807116b616c45c34615816e1f022ffc5ff011e00e42d0972f007216849cb949b02861d7c3ca870b0fe101ee2c284430a16119403d45ffa49a00e22fac12105e60cf223dd01b04363fca231c0b528765a9c98c444b8ec21a543ca43cd879a456488081ff21850f361e690bb040e42621e6c201042643da19bcec705db538c80941afa82616b201cc039066e023c1e98337035e150c1e680510072023c25996dd25d61e7417685d50b06050c92580c71f12112c2318b5b181623cc561446383de118c555834b2025118e0f793e320260d2c5c6444b999630145c28cd1117e2bb21e6c039066e023cb6e92eb0f3a0bb40a192dd079a33644ee89df08f630121e6c039066e023cb6e82ed035e0ba41e6879d249617542c1843327c627ac4f69640886724fc49e9640866f0bb401c8735250a00e2070c50d27a900e617681af0baa03840a18a05140600e4047871d0ebe495468283370e562bfc484851d11b6237447392c50d22204c7d084431a1e0fe4113972d172e1e54038856d25525d1c68b43f98dd21bcca0c8d16866f1d7c0a192551a0a280c502878f2b66255cb968e87172e1bcc06383511a2e0acc28891588073101c2ea854302860fe466d833700722e5c0288433182a0ff4959944319d64c3c1f58d23069e4172219c039172e2bfc2a185d507f2336c08b814308661d5c3ac8e091a4633ac92a83ed02ce341428e93d48073150c2ea83f9066e336c5018a05028600e4a948c151a461d6457f8433886633acada86e90de6546c68b83f1268510ce08c85830a7217d41f6816727a64f5441685150a36232468b84631a1d0fe65018a05028648f43b583fb19d61f7c3ed86e90de6173c68b8aff0a2a02dc1fc8039182a0fbc9a143f9880e2e5c028891907f2305219bc543080e050c66d8337076e38247a495ab0eae348c02880c72a3a2bfc1a681c318290cde66d8a03140a33ac19b865b0caa10cc4ac8c14886704641f6816708665aac386443387da1ba43798d1701724d0c57f433799d6336c2a185d51406281419b8d230eaa575c31487210eca5b84a208d17182a02e45004337940628140a1875f113a248492a83dd07fa2e5c5778c14835f038419b8d1d035e154c69141af81c20cdc68e82ed0eda1fa404781af086633d422596b3182910ce17687e9011e1db40a1876b18da0fec3ef8f4b001210cc38082d2835f038419b82ed0fd2023c68e8a03140a06bc3a9869e835f038419b82ed0fd2023c3b68cf50bfe30541fe929f036e06bc3d494e919d6524406345ff866e1db467a80e105da3474225c7e9011e0f2c0048759140628140a18b4f018e2bfc5cb835703850cde17681430f3a112c19b87511a3627d44f987e9011e5b74607847b8be60f4c00487cd270210d219bc79d066e17ac941433788960bb468d87e9066d112e17681430ebe337437487450c2a56cc98789f513e62e442d28cff27fa49a468486870896344219bd3ef011d0bb607082ed1a410aa637586bc81c3050c3d780e1066e1cbc23d808f0bfe347c42980c706ae205c1548ce7247a1ea41fb91c719ae581437e81ef220a1edc87e42a9902e1ebc070833708f617fc68f872f011e031c1ab8afb00de16540a182a91822241e1fe8b1a902f1ebc070833708f617fc68f872f011e031c1ab8afb00de16547818eb70776339c15489591821) (q (ReplayFast.packedGroup 6 0x4e1445188bd098a1ecc2a3461585ae18544c4895511ae0edc4ae80b50b52059c1f1840706e614f421e89712a5627545508a15068a0afc1d388ee92ab185416b971d2e62262246bc61513620b5ca4d896a8c2b235c4aa87e706e618544cb89b692e316a44b849978b52101c4b8c53d087a1d7ca9596368c2b235c4aa87e707c6059c30a897127aa260e088954a92e310f429e85a92a561d7c2038373087658dc84f8a9892ab1f9c16b88d712d60edc21d89910c2a1d0c4c285830ebe1e74b5248d78fce0b5ca9c89910d970474aa542d78d961f9c16b812f080e54e430a8955143a154caa485d511ae29bcb4d89da92a3030c24b46cb876e0b5cb988955142a0d1c08b9731025e235c3658a6891af10ec21e85a50d4254cc25446cb92ba144c3654615876e1444284953b26b229ba2afc53326b10b5e1db89830fce0b5c4d8875f132a0acc1a888d70222179c9cb92e30a1224dc30a89a685af260c3f383b705ae157c284935914d2144c4ae455f93061f9c1db82d724ee20bc40792d9105a208441581670f3604bc20380210036157c53f80c112ba072405a89711ed614bc534455f8bee12c42ef88cd0abe4eea16bd277105e203c41688211056059c3cd85f70bce4e5c284895109620b5c4cb495192a225c44b792e314bd25464b78950932f15842a982a09307260c0b383e3080e265c942899893570edc010801b0a2a02d423183670182503c7b5852f14c9266609783b70042006c550858f018225a405a899889db143427649999542145421c846303922a14537852f1ed5265e4c19277105e203c4168821076e179c9cb8509250a25a44b892e314dd260e94289b692e3044c05a972292df168495c490f887610fc48749558806008400d812901865b62485c5e702e20d6a43ec76311ad0ede1db8a4912162a2c3f487e710fa2a32485c5e71216260c1db8a4912de2a343f28a912a4654e49718a2b135625548df8a6292df179c4858983076e29242d0875f2b0625bcb978111145626ac4aa9277105a20849718a63139e0d44969496fa47a4ea468c493f8a624e1a485c90b076e29243f487e7151a2a443af95390f3a54b4a91963490a705dc1ad43b7876e214c2598a9090a7214c546893f0fc62a2a49fc3b71223071417443b7876e2a444298a8d0fc62444545493d879610ec31a8369213e041406d4911876e2a444298a8d087644b4544872d0c6a188c3aa85e7038a004c315801b2936260c9da8a63139e1a8c044868900ea3d421dbc3b7142228ac4298a8d2dba26ac9e9882d10c250544e743b7876e4bac54843b7876e2a2c42987e315190ede1fd83b69217526c54548d78b42560a45fc0c31fa121f69428a9090a721f44294899a0ce482243ec3cb06d621f448389aa91230ff4217487d86e6493454583cb06d649f45448635004a059c3af887d14220b7c1f688912a5207045a884349123284408c81971a3216949ea8a630a3a255243ed24d151649f454485d50b060f2c1b583fb085e25541b3901914ed214e7a48a2a902f04a4ac147f98b8e15fa3f8d56d0c011f1e8ad877922ed1dfe3be91608e8b1b7c4884735834a57ca0e8c5f7096221f40e8472f9d823b141bc8ec88cff024cafc946a8c1f0f3caef45ff88ca110c2589679263e13ba084c10925bd16d676f8209212913ce100915a8857174426791dc87f31cf4ba843b7838a0f2cb5042e98bce56720e8c8a30995050e08e8fd0818f0d7c1db842a80a301c42c8811309121df43e040478b6623242da93da807301440a180390bfe0ba4023808f0cfe4b8c0e887c7293606e43a293e1018d050e01c85ff05d2011c047867f25c6050cb2a87f9016e1ba468184650a2613cc45b881329365d843a241d180724e74023808f007217fc17481432caa1fe405b86e903a21f94682851307f222dc41996810b5a336c91e8cea83a302dc68184650a2613cc45b88332d0216b466c923d19d1050e2ff8047011e0ba401c96550ff219fc97181430c1a181c2b785a30e8a01440e88d030a2601c40dc87c7016a1f042fe84172c41074601c85ff05d2011c047867f25c61f9468281430c0e168c3a283550c1a59543fc87c1037230520a1c0390bfe0ba4023808f0cfe4b8cb2a87f90a1214c4028860f0286181439a87e51a0a1cbc3a283550f8207423b9c4032ba11cd62ff80390e6a17fc023808f05d200e4b2a87f925c6340c232859300e21dcc22084431a36154407593c32e5e1f1a3b9c0710b2617fc023808f05d200e4b2a87f908ca121c44c92c5275606e43e341438bfe011c04782e9007259543fc85310c1e12c402885090cfe4b8c8fd8c6b0c1615bc2b88581151e1d140638d231a36340c674844308ca01c42b084870f8e226424b92c50162589a063c03923f6183c023808f05d2050c3f28355018d1d16023808f05d217fc5ca87e5172d19fe2f38038818f031c68e84431a09183e023808f05d217fc68687e51a1d0146023808f05d217fc57e87e515fd011e01c8051008e1bcc33f81c70c1d01463b98407007201440e388d715e501463b98039276e2bca023c773007206fc56184790ee6014401c81bf02861d142d181c72aba4ae41508af5008e110c062951b1f5d1d163bf8039038a17e423287450b221dcc174803923f64f8457f8aab05422bd408985390bb61cb403d96430ee24d3a3bfcaf70ee7) (ReplayFast.packedGroup 6 0x10e450a937112ba0f7c3f28aa12a720f6c4d889fd02ce02d41d282bd11dd10e621d8013087a006c2cf8533087117ae07087e9026912262d3952a81c3066409a85eb076e060c54e88a1131a122454a843b087e55342f9879d2a724d4c1ad89b3150205941f1811301c122862448a95153a17542c185a712ca145430088db23e65534a9e953914324f4c4d945eba73a060a244c489153a178497145b387c6059c05a88ee8913122421d909e891310ec21f898d0b1e55342f59353150213b4a9c88db136647cc93b4183826a06641db80130042006c0c185b312a20304244893f07b602ba244d49b114217bc86f80130036526c042843b12da25944d988e90a2601c408980b50a625cd4244496d86aa1f944b649518042006c0dc972f0ae225424b6c0130036526c042843b12d22a6446b87c1136e06e49f08ecb08862a12474c465150225944d9850b03d522864c687e51321206637180388b6725340cc8a6b030604d41db87e514de24fc27e83db14be269c01c850f07c6059c05a82bd2c350f361e6896c889b043cadb41bd87c256220c1c135033206f40c187e92a725bca0dec13503320edc0de8965076e066409a81bd0fd225720dec1bd0fd25bcc53489b10f3a1644232851307c6059c05a819d269a1d5c3b595450b6506f654e89b314d614541f184628307260454e413583320edc21d80130c56188c00d8a57138e252c0c1844d1482021c35185130d1201cc6388f451e7e2284998880511be04d45298819121104d621d853111d247ec2a681bd01d625f41ab8134889b060c0cc89710876004c21e801b0b3e14cc56884398106129216bc52f0dca11320c1c9a302ce252c0cc8a57076e004c29e82d714a61634aa6843903050b5e0cc8a57138e252c1db80b505ae22362ca83571119265e2eb93dc932b02e49fb4981aa7255324b8d5392a9a294a40cc5d92a72296a2f7c5972aa10b5ea4d897c83d7059c089954e830729141ed9349270e060c67c41b188060e2409496e683330b5c0d888190bde06640f58a5b0bb225f41db851524ca239c40989c700de18f605b958e83d70edc40c81990a2a06c41b9843b002618c4010862b0036250c04281eb12fe25b40398241018607e405b82b51d5e3a8474f8ea3051e1c2c75a41eb86e606c440c8199128607ac3af8013003602141db8021079a030c1b5862b003607e43188021048218d40128a7505be02dc7508ea71d3e3a94189828f0c7a26fa0f5c8190362004c00d8943010a0edc0cc85150ebe0dcc31880210c5615c44b8836b0f2a07ac37f8241018607e41e68ef524023c121e6c07100de272a0f5c3b70a2a25fc009801b010a18ac4b687010dfe01cc0fc81eb079925c6012801b27d21f7c1fe812c92871d7c2d289712b0513be2c7851502ce5a420ccc75f103206c427782d7076e10f452981992882250c2d287f912e3169421d8013087a495435096830951250e27788190ebe0b5c52983b7036206641fe94410b9e250c50a89890026008400d808514d201c406180b707d63aaa4a1c021003604a449ac0c3036506664c4875f1362059c05a8113033220b441089350dd24fa450a8d190b025a644ea4935936226240898167016a066441792d9126a5d64a028a68926b26244d8811302ce285468c83ed126917be3af8819036213bc16b83b7171233741ee86e90bde294c4c492eb24e628544d88d19022e059c49ac5a515f229a22f7ccdd0dd21e743af881903620b5c1db85ef0bae24d497592731a3216044a1897527c625aa4a1c5d700260094010801b2d5a266c4798994926b145466e86e912fa5b7c46d92c5016e51322f7c3b719ba1ba43ce875f126a29142f796ad2a4e0d6a49ac3b70a2a1e743af92eb24e634642c092d12d4a26a246bc99100e229ba45fd0692dfe414240cc81906d6206427781b1126a0edc010801b117e24dc466c3fd036e030ca9848bf92ba1d7c2c79255129a48ec05c817f88ca14440bf481985ae252a19dcfcb1f2a0cec7c3841f04ee3e8a19dcfa91f6e0c4c7c341b186760f2c0d845f5823a17d20d8c33b0362206408281c106de0dcc012863506220b7c0ac8307061653dc9098eec90330cec40c857d1451206619d81c12e4117d6010801b117d0cee0d884ef05ae0edc010801b12960cec4d1811d117d0cee52985150876059c08c83ed27aa427c52641b18b520b5c29e843d036254ac50641b186de16a4009801b0bea06c440c81210ec6501495d833b010e0bcc0af48198c56006c4df81fd103106c6010801b0376047406181b09033250c2778a15076e004c0128021003603044cd83ef016a14547d68f852d4e083410396208beb0dbc27783b700260094010801b07ba17d450a89430a2a552c2be811d24aa266c2318a0e8aaf175c25885150bee059c05a88190872155c46645f586de16a4009862b003604843b194052576021c0fc85f502bd13c60f7949689df526c16b84ef249a5cc44d144ef85ae0edc27788d72ac61424926897d129610ec3a18a4d0bb6044c25881670c2a13c43cc86e915e1235e92688d692ab142c4b848d794b6059c4be879b0bbe252c30ac1132c2913be16b896f249a291216bc6150b42255446b82d7076e265c277875f1a3113be0b383e310fa04444b7855f130225fc25884650a1602e427793a30341265ea4d861492e3177c29c84430b0a))) (q (ReplayFast.packedGroup 6 0xc142a8474385de0bc42aa45fd8fc62a122fac13501c2008400d87e90bfa28840bb84010be917f609a87e301c217f4b6e8a388bfb0fd40bb8021003617d69d4857d12690f0609a83c1136203844cf893f136212cc3f489a2878303844cf83c12a4626da1e0c3c113461f9409a43c181c224444cf43178b3e10ec009843d00364edc29984a5038e020a09ac3c101c204d42fa899e826b0c5c0f58134879b0f3449d455f8c6200842168d7b073d04d62af8135062e03849268a208abf0c5c09a80e1076e17f443e952d02221d0c4bc896f0abe289c51289c308ca142c2c980b906a201d499b4743a47a17f618b80e10bfa07ac50443c58bca0f122fec01b0c5607f401083c101920f9c20380e1076e02e42fa84051f0a07bc4e145f583d60c5e1e08317026a03841db8a310bea0ffc4d88a15023202e43d4875f07a629fc25893a50a12142c9ac8a688beb0c5c0708a31289204d2277c003208d0f0618b813501c20f04b988a3087835d2409a4317862e04d407083b70bea205c1e080b70e8613bc513899f0bae17f2277c6e9076e3d243af93a707ba4d0c27747438e86355c51c47438e86355c4cf47438bb2355c2fec515144e1d7c2fe88db2dbe214c4848979144228943508a288783006c01080c10bea17ec07083b7087610f448585350b4a1a8425480690e860f044cf474388761d0c1e08515144e28b4a0788e71026420a485c43b0e8614549ac890b016a3f3ca918a27145a110c512490baa46267a40bc1352e92205c07095391471205e40b80e12e92242a493c5a50951242e3f38a2091d30b0cb4645f581c2251c7a480e1128e252ca9185f491431f9c4a545f58fce25a21b7c6e9151d0c5e09a83d301c2251c1db8013003623a451288a114420c5c4bc808500e2205c0708947076e008400d80c1133e02d41b38e9a862f0edc07089470a2a10ec010801b06de17d484f81c10182267c51680b508c61754a968f63124e0c5c50448a1815a27844748a25057a214c4508a2d0baa242c4bc893d0d96267a49ec983124d228621d88a090a7145421d87e7281e214a485c8e7102602dc11848e98a5e4d62450c7430fce28e2429ca390e8628b2277c9b70fce268a1e9c7a9087e14f40b893d8826b04d40708a3503d71ea4485413592ca0edc05b80210036030c09a419980de5d3209ac1991366259409a898d153a0edc28a80e1146a548c55285d924ca236c96281eb0dd2513454085f10f52214a0f5c1770f521004a004199826a0edc0708a35153a25944c681710a2a1ea41ad85d324ca236c4a996a70dd249241f88a18826b25940708a35076e10ec09a89b3016a526c54e8515213e2a54a0788db23e6254c0cc8a192d02564c52b41998dd2492209ac0e1146a04740bb80210036100449a40e183d606641db80e109de2284474898d07a604d454e9349132e2a02474d445153a24f447492eb143123a6a228a9d02ce10ec1f6811927aa427c54a48a183d6066445089b289df07ac070819909de205c4d944ef83d606644748a9d01c20edc21d816709de263484f893d12d62a5450c83ed02324f52277c19903d62a944748a9d0bb20edc2c784ef14324f4c8f988db127a1802277c11303d606644748a9d076e03849f486e909de2592474d49b03d606644c6813581c207142f381eb03320edc09a92e327c223a4535493d8a2a259249bc35f085917be11688cc88733d747af828f1ee10d4e3f1896883d703840cc83b7126e24f41a98971038a4f84009802103d60b0c05741eb8c56179c0e289810c6a0f7430685090c4617bc3aa843927c20f2c21a83430d4626644c281eb12fe25340898c8083d71194344899b13222a140f5896893371cb484449858542261405a888c9333272c4e889cd2ce6276a4c0c5e7038a182c2b7860d0fbe1c0cb7c497186a625c4550879b127a262449b8167076e0fbc99c882b10da260453f85df0c2a25724c0c0ad262200e21a9c93701c225c449e816725d60d4c4c48a150eb20d3c8db89d492e324dc0cb8373076e18c4010801b001225c41ed823f0072032405c822d1ebd25c64b889370012163449e819701c20edc31886390fc6264450e83ed069e4f4c94d91f301d6236c1e584ed150a17c40ca89690b9e02d44d585152b8625024b8c9370012065c07083b70042006c1fd80c907de591a49ec0e1033207041b98635004a188c4b582df07960414967893d0be61e7496494f506d255ba4b6c0b51ee525ae1fd8e8a926f228449b80e112da26dca4d896a92db0f6c2f980130a7a4b443ce91dc926f22840708199002614f449b89b70be64b443ce83db23b924de3f189b1038a4f8449b89a892d71f8c4d849378f5e24dc4b5843b002618d4311801b087217bc4d38085135a1d5422180710e5a3d0a4a8c35f2b5924fe3f189b6919b07bc15690e49143038440bc021003623322f5c3fd2a610afe0db946e830744f48948251215504d60df80e1826a03843f481830bd610e415f81350332205c1f188a11361205e0c185eb08720afc0cc881711434d6cb7948178306205c2cc8a93026a26244ae89b12e82275240bc135131225740708355076e008400d876b102e560c4d881c901820f8c05a8f63064e3d9a2f5c2bf2c9e060a15fc0e1030604d40cc83b70bd62284a5e8a1513aa257415f85f513620d24b7983a3074a17ccb0189fc9143) (q (ReplayFast.packedGroup 6 0x95c1258e588a3f38940998e068973388c0998e0287ff0334261851e826b0694211813510fe4bd42028a8f0aea1ea446584f702e229c20d7c53b2b7904d61ff81a50846232c43f852b0a4e14a409a84f725ea1424a9b958703921db44f381af097224344e744b98fca2d5445c8d90835f319c3f28c3e831b006c01080be826b232c43f84f9034a4bd428484b9084602c409a87d9151e4964202852b0b8e0724908952b091216744d4818d035e36720c6c18d16a6363c6e885ad105e203c9918cc4831b1cd446d91f30b62486209ac8cb10fe13dc0d2850908460f74058856f0afa15d43ab875f264a1dac3e981710ba2063430185f10be6061c2f681c9026a0e8416389a90ba627745a98d5b2d020464416882f10c2203c18e8f8b2cc1277639a88db23e65a043f38d5e8e6b1f9ca078df8826b0694211887f0c06072446584f705560f74058873502be0d0c4d481350ba7369c6da8b2d1b72174c69f41358c0626a409a87e71bd237e45ab8d5f0ba7160ca0641358ba6180c4d48df51bf6356c6f296811056244c34889b9026a27462c2924093533104194cc650fce31a2193c32706521fe2486cd69165630fc6dd85ad121a56046d289a91b6506be6dc8c411b7a2cb46b585d9035d273e6cd8d9d001230da4e5c5190a2e2d4a4dccdd50fce3742485c5790fae13fa43fc1a50972108c465887f0b961f544e7487f921621fc1df9685058a1bcc3ec870d0ed21d943a2487f8de6223a43bc0932cad1e062218df88977146479e44b9919659540d288cb08461c1c385870113a2272cac383dd016227742e585cd097612e4af980bf0032017444781c90e16242c380868505560414ba283bf2ba60e8416a82dd151e21dcb70958b0ade1d5cb04815f06861e0443f8df51bee1f946d9487f854221fc4dc89df13c11e063c0887f1372279e00489e18fd21f8c62149b99372146c4ef8029180201cc62549b993722d5a4efc51b09e6035243fc87f19662d0462a81c31aa121fe00487e918711e063c08de51bce1f946d2478193c204d443f8781122e1a444d487e51b3521fe6e88cc516162d4a09ac13513be1ed443f49e19ba6331c5aa851900e600a24efcdbb0e5a36e243fc41910fe22048f986912d02351c6ad89a91ab927760d2870b0e02273c46549db8b821f624e8c4b5139f024caee49cd9b3e110c6db49cba8624c9493449c39aa634dc3f28d50937f1f946c049b39b4e36943f18da89173059c8fa488fac2e10121c9c3932a85147e4c2847f111e22e428f49ad8166301a4d5c025087e10f4010801b017e1bcc28349a98e5a590a4d3d655004911262408448933f024c27d805f01851fee01987fa8f03161c3c041398b2a04e2120c5df04811cd604e87349337071430749998c9a5d9a03dc5db00f50aa63d382a891e7175c47944638a26118a4cbc76b23512616324970a93071d7c5724981816a4d0a428c36910a125fe0da924e92f3193491649718382544a4b6c5e527e1242e21f890a813f171404f496b84e6528a051c0a32c5d1d36051874c92a717a45cd494daa6a00924a3c2b70562023a205d1fd0c4e102a49fc7a92ced24f62df963092771adcaff417b82f6565a49ac5db2609242eb4a802491bf1794a2545e18bc2515243ec10f2b2117f67b0955b204517d60b385ad0abf0fbcb9f44f39012203c8f988e1267d0f4ea4f890880f304cc03c43c18be217b490d43bb808648bc26e9475279d0ede862821121250d4e1a983b72176082c86d43b7840a07fc8b94353a23643dc10b909886770d4c19d9573040e083c85e435386a63f64109821b21f10d4e84990910442426a19dc1ff040a13ca0d6c5d10aee06b218bc1d7001a008404e91d28483143cad140818b4e02040ad41eb83d6407c13e900c83d70a0c13b9034833b41ec819828b203904d662f8c670e5a3192070cc3d0e5a3102064d2c70afa4a4a063c0b907d20672012c0e1004a0f4c01283c1026a07ac0049567019218d409a876d0c461d541e081eb0012065c1db802100360304063896d06a5031e1e082410036065c01080c1019218d409a876d0c461d540f580090b1a00941db843b018e17f427688df10420c5c4b48a991322287405a93090a8a3da218bc1350fc607ae0f58025077605c406483c1032e04d41db843f0a7a008400d8aa10f520fdc91e85d108aa157c50a80c112ba17b417380b507e22a4c3968fcc8483090401280c9026a1db4311947b03820eec0098021020a0da4057955504d210d2120c025038255aa070c0e1019204d43b696f303d707ac01240e1819204d43b6954c8193548c012c3c1026a03841db80251442032451887e514724cb42fa40c981c2009451087e9026900961e08197026a03841db8631004218ac00d8317146203044a38515016a00247b5802504821c0c0fc8438804b04d40708317146216341e08197076e18c431a8025004218ac00d87e31472032412081e525d61e7405c96a51ebe0f743eb8a0905be07f47b0827d06750c5e18b83c1026a03841db85f5a93628944a3851300a225e21e0c13501c2242c2fa8a310782179cb54893514421e7443e4935878203842fa890b037e28c2485c3c1121606dc959490b921617d4a9181350eda5bca485c3c12e76242a488c57d2751242e1e0840124d521f63f28a388beb17d41e048538eb2045c4634817a512) (ReplayFast.packedGroup 6 0x38dc1348e21006a39340008e370a7615d42b594f529ee480c30e86631cae394c72e87930a8a1dec660804d841e539471f4035800238dc17d8e5d05f2388401894f52406197c17a82e31ca639647278e4b0f762662018c00104d238da000c90d1c5600c401a8e570c8a00040298e4d02a2022c23c804d1c7e0814338946503b9013600080531c9a054448f40358002077c12180531c9a14ec24c8e53006a194445c8e21009a0bdc72e854524ba20f435487fd12f211e4045812f01f1013600080531c9a013472a849f03e6022a026c04d000214ec24c8e5300a639340ef81db0a7e045472482750396384406782a10a8a39743c386e30ea9072e000803700a639340f995d8822b077c12180010a76126472980350ca2497441f88ed1ca6090c1378e5909861b3c3808e5a80ef11e4045404d800214ec24c8e530ca6195472c8e5d00a639340ef82431c5605440c2808b1c4211e40e540018b8a15cc2de856b1c0201dc0e68e550582384406680010ca6195c72c84e11ca61294261847f1661000603b8e01009a080c71f867b03aa000472487070e025412026c1cd1caa38041608e11019a01342b985c50a02045401681dd15c62b9c41e85112c190b067008077000239244568e3f040600b40ee883f11da20f435481cd1caa077c12185c70b8a14fc29e853b0ae61c1c3808e591cb613fc35e864b130a1b3cb93958b1ca612fc8ff41cd80ee00043858e4880ef380472b86031cae3804016821d03ba20fc469864500ee39540e694cd1cb501de03b8e01005a08740ee883f11a619140008e4903be0334708826f1cb218fc16041cd8002073203bce01005a08740ee883d100e0c5472d838700ee01340278e110ace38fa1c3c6031c010c560298e4d1c0200b4322821d03ba20f4403883f11a60e1c72a866b06290e1e2418077009a013c70882c19c7e47f4334868e8003380401680531c9a08540ee883f11a60e1c72a80011cb60a0c71f82871ca253f472b864509065332000ce01070e3954068802d042a077441b8857107e234c41e88bb100e077c1218dfd0a6e135472b8483000218443f482c089ab38041c38e5501a200b410a81dd107a201c29d867509aa20d40ea80111c7e013c03b847908fe5c3472944d59c020e1c72a802d042a077441e86a903be14ec2b9856b1cb2261472986570086117c0569576870f38041c3860309a90e1e700838709ab395c37f8e570a42396a1c3c215005a077441e8807070e384441f88d30c8a148a08ace0109aa13d472b86031c02135427a8e570c8a392408a802d042a077441f88d3107a201c1c38e110a471a3c338866b1c7e267c72d44f59c92045427a852180a6393414182871c7e53f472844f58dfe396a08ac5bd0ad6181a000c0d1042a00b43228483070e1a3c308852100ee0004291866b0cde19b42ca84b1022a232445884f489ab1cd470043158b8e14fc29d85bd0d1e1a3418a847909021db472e8e530cc2219c3aa84d50f891cd6016887f1cae08740ee883f11da21fc72b87351cb2192c0ef824300a639342de856b0c0e1c0c72d94cb11ea393c3d982f71cb921fe2de856b0e16181a0eec1df04860772301c53b0c0521ae19294e28ba71ddc2418dd483bf171c2e981df108315d441dc6fd0fb11cd62de856b1e35174e01c85d300f2393a0f9c1511c55077e72480791c9e094401c405383b6014c71f81d500f2393c39a8e4904a2077c33d88ad1c220a2472d81f3106b14fc29e865327d50eb606580cf1c02395401b805929e1077e39a8e4900f2393c12881db03be07ce13a803883bf38ac29d922f075a380472b8e5300a638fc02c87351c92084c03c8e4f04a219140ef883b10d600dc0c28e21106a11e4042812f03e520d639a8e49042601e472782510c8a077c41e86a900a638fc0ea853f0a7a59f44bc8e5b1cba19f49f643ad9cae1cd472480791c9e094429d83ad090248bc729473580a638fc39a8e5b29aa380410c80791c9e104c37e88350ae615dc2b58b3529d520d672785c70b7a39643e687b719411cd637486738b8e5892301c4790902120c72996651ca90eb6016821303ba20f440380531c7e533c1c38e5b0ace38421c3c04d019601da1aec481195509b61ea803883e71df420b835c80f3062471540538a76273c71589a910fe014c1898e4b0a7e0c442a082df070e393c1b9883b10f201e4724841104a20eb203cc9a910fe014c1898e4b0a7e0c442a082df070e393c1b9883b10f2108c03c82c4839b1c0c7244079848609bc39a8e5880a726a403c8835108221fc10083430c06393c02981f31c0207343398e5b04da2784708426d93ba27a413692f493d3380472985730ad63954252847f01a22b7a0f9c1f31c920a0470895f704db069471541f3883a09b416240538aea15dc72b867103e607340298e011c221f4c8ca89bc8c07180c71549e78caa4dda301c3a3135220ec4358835108208042098359030a388430181331c021f4c7088053053607cc72d8e5713c30a044eec7011c9101e641f88d3107a201c100853b0086277472b84992e1a380423c802d009e01e448649dd8a76010c338868f0d1a11e43bd930d1cb926a64d4853b139f19443258e53245e39624d4d6e90062243671088b9830a38aa449c4991c0121fe2ba8b288fa700dc29e8541012659b239ac4131125180e1a192a68ba7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19560bb8401275219548e347d18e6e31443e88ddf13e7179c0dc84fd23ae378c3f28de08fa31fa43f389f91bc11cde3a08ddf0e6e1fa46f0473793e62f5c53d8a790b521f444fa8de31712592c39b91e91bae4c3c1908f7f1a9927d63a087e71bbd1f463a08ddf13ea29ec53c8cdd2c961f443748dd71b7e02e428891f693e71d046ef8a7b14f21fa46f087e71bc61f446df87411bbe1fa46f0811319ba592c3748dd7017214448fb961c8e8329ec53c89f31bc21684500875f272e0a844ab874113f928064f992611bc127ce4f989ffa9362f5a4fecbd72caa375c3e08dbf0a664e5a4fcd2851bc527d63f38de293e727cc3f48dde93e70fa415080b30fca47046f18071265a36fa4f8c2051ddd27be051839293db487440b49eb838a4f824f4c1d303aa129c46c89e19272272428e89d293bb1be419d49358b860e82486c2452289060e0c189350496243249ac9352199013e016804f0ce251424e8cf0f04963bf24e7c56d0ade1a0a4d4d14305123e320d3c02f034d267e072812c930b1ddc3fd49358306091c85d490da27a09148b348fd91fa24341258251204524367fb82471fe923f67fe9029048a40f247dc43d087e13fc01248f5807223b686888ed11ea091c12a90ae91eb42fc12790a291db4344a19825721c5216e2b6885a877b0ef49e648d38bb6274245fc8eb29721f3245dc8bb218244c41229152917722ec8908251214922ee125824721690d4e2868352917317dcb0748938502439a394c6590cbe51fa19ac335065e1ca4a7348678006419241fc83f10cd21fe001903290f308e4aad80a10355219e43390b890d319dc3514867a2e20934892485782ce59bc9e9483f907e43641229146907f0924a2c483d896224d241bc61d23f111ee41b847b202520de41b90630402401241bc205041e3fea41ad4ab040a084475e481ba0b63b24112906e866f01bc1a583368237057408d956e900f01c45fb47fd95d61f8c57447c5860e55bc0ca80172605148612f839e86eb22fc1ba852106ee40923a3c36901151cd608f92868da7172c3ea85068d9f0b7439446bd991e1f8c648468f91da206a346c7e718fd056e08e81b502b519beb6f811326fd19b6b33866d07d60fc4613466dac22306232bc63f23e2195a335d1370eee44ca32bc351068a2e9a32ac5752d6919462d2875f26bd121e2c9933110424ebc24344fb80aa13ec04ec09d0185192e32580cf01a23a6a325cec3019a3d8231fc63f16ea47c45c0463f8c7e31fc1a78c9e8c7f0d1c8f88c848c2349542d282f70f190786322821d03c1180e0eb8a872a0d06a602e81a88a7b4feca1485830b122fa229bd0710f6641d2291cf350f663cc2290c375209d13d63d287a724e251b226ac7e317fd12fe059888c89331f5438741df83be3bc224ac7e31b690e1e2cd83870e8e1e321d7c5112d350eb600b800f02ba57d40ac43878cae1954944435d8aba286a1acc5790fbd0c56007808683bf077c88742ff8fca356a17ac3e907c230d2160c28d052a444a0f9c27521a200e20f3c7e91b25077e10e909483bb0d840af41cd82a2022a0ddc1bb1d29072e7138e990a8a3a4a0ddce990ef639fa0b0c265007104563dd8e9681f307a401c407983ce00e2018c7bb1c0d000603c88b90396045472780311c92171c2de816101f2393420887cd006239240008e3703a632841108207043e395c71f8e010fa638441d68b2e81f338840b08e59006239247278255000238dc1718e4b05f6397401c800101f238da0b0c00112d638da08ac0011c6e25ac71080011c6e05841788e5d080e045472681cd03ba077c729854503a6171c29d85770b7a15ac3e78be702be55ec0dd87d318c60a840598e1083bf000471b82f11cba393c0188e490a7e14ec2a08049245e12fc72c82550c8e1b4c47d88fd10d221e41d7837305be0c441ac8221043e224c72b41dd9cba39340188e49000238dc0e985c70a7615d42de856b026638043e98e1103ba394c47c922f093212543e78e570f2639543bd80cf16ad07760998e01025e39740008e37008200c472485c70a7616f42a281dd0f9e020c6618059040e38fa0eec0311c92000471b81d3026638043e98e110a76151415080cf1caa04bc13984d929ee4e4c72b84790ef61fea0e6ce5d0f6a393a0b0c1610397393c0008e3712d61edc72c4161800238dc2e385bd12d61f3471081151c9a00c4724853f0a7615d42bb856b01b61e540b094e11c02057c10f94c482c3392c72680311c9215d42bb8e3f067a081ca174115800238dc17182fb1c9639740188e491c9e000471b896b1cb209543dd803901f314ec4cc8e53015a0122029c7b513310136103831318fd00d62bb856b02be06140b04031800238dc13480011c6e484c0188e5d006a000471b80451cba38042b985750ad6480c17c921f1ca6393432c8e570f2612a43bd822506b900d60008e37006a485472b40359c42000471b80351c9a480c729854500623804015853b0ae615ac3428481095233fc026812f12d63964171822f1c9501362b9856b00621a142548e010a7657c201ac0311c4215dc2b5834302be00c47008133000238dc29d92031ca615145be820d044a38fca888e56806300d472680011c6e171c2ba85bd0ad6014c1828e5d006253d4a7b82ff0c3a197c72b87931c9e1f3c72c877b0f76013466440538002) (ReplayFast.packedGroup 6 0x13da5b8c529004a562a4cfc6a30b5657c440386770222067c8f988db281e30422a8c1c103a633fc0e081c5036e1964198855109ef2b04573800915d10cc6198852901890cc6351934b0b5614d465395f10cf213dc18583310ba21d0e7488e830a8a3892198c5c70ff20cc402e899e8aa319643a1848d0aa24d2c40385710b020cf45b88c0f00e200246554b7196f22dc4a068b7e9a273c0413b8ef09a230104b1c80af1a22074c64b871301ea326c1ed8ca09937271c64d972d193d326e3f18c9d0a5614cc8968c99192a2c6c64d4d11882e45fc87e828f2261343e0658ec894c7298c5ab87e916a9298e3f28a629a172cbc59687e3165534267e08fbb1eb23f147d387b3133134166828f2f043e45ea682c22304423c72680c2751a021c3a681c7e50fd2331a680c0412c7222b413e4cff8d420f34b9649a99f5609ec898427d935209f413d8fc299fb44fc13d8fbe81e3016401b80f099f333e476f8223219d33e610b82151e5d16d62da821503fe3bc267bc29b1f8133a605680388fa317c40b1445d887a1f42143c47908b909d638782750e250a0606880cb1f7909d6143828104ea398c67b81f285030a1c1408ce899eb40f4675c18b02fa17423d6c1d70f5a573a674c03919d6094c674440b8a6a0304a5a85e70372065213ac1f30502398c8b6829b1f360a648b1827520790a06205828305023f0a675c283235533a614190d2881707cc1418e8f04fe464c13a9072851304ccb68428783e60a1c67490b721a6425420582891ef133a6143803903e633a467c803903e6102c67a8cea99f3398c67bc097207a062c0b14cf58072094c14491aa99d73e6c1298fc099d343c41299110850f0a1c67490f122260a247c14ce983e653ec04b93fe850f07cc45690f11c86444c1439109202a09d646584f7031605f41c9827499b71adc66cc25f19c5335e02a8086865b0cb42bf40f1ad06021c248849d01e1335601b94f099a7197c13594f499a319749e24ccf9a7a07bc64e4ccb848602ba609cc13181f01bc6074c81806e5762046c5a5011931ce5a3850b166d28d63798a34817b4f1c05e891301f616fcaaf4c5f8bca4eb2628cb1500ea2b6a5accab1177601cc5ba4807900e2d8c0398b58983302e455b480780de201a60acc15016602e45934c15959202dc61d4c13966e01d45734c1196fe303e0388ca8981b01d459b4c0b957601cc5e74c0981722cf2537cc5514de3182576caed1b1d301e0b3961284eb09d4a9f8d55246d0676001819c980b53bc61c4bd780063fa25cdcd671ad61cb46b64b97800641c20f1c62103c52e56145912297232e4456e807516452e46038806f19292e3e05b8ac2971b41cc147902885c304a4201876b05c12e2e3f295ea970f1f94633422f806608ba5c2c77b22d108a6344807304512d6e15b82b315cd0b861708a4c818f031c05c8afd95fa20ba49ec07100e62dca1e9c51d07a51eae2eb90188caf548cb2046438b9a24f2224c4070cad0ffe01783fe83c3190c224402d805a0782367c7ab0d9d03d602180f496a31bbc37586f3004a18ea41cccdd0dd61bbcb25802510712cfe0db8b3e8ddb12d43764b4f88f25b5a59ac8fb2e5524f62e2893c90a71654429409b8b9a026a594c0691fa52c6e285967296171f9455f4aff88c20c0c63c4afda5b22b0a0eec12103b92bee05980b718b52bde56193172eb923be05988ee95eb1f9c6f44ac389622b0a579cbed068e357a577c43d087e1f42576c22d1a3d2b968bf9131052a3eaa568c59b0f192b0e28593889557145cb4d4a959aa607bc65a4a939a9e07bc6584a91868e0d446414a8d8dca00e22ffc5850a1617fa4f1c5f713c528362e192ac8e331c645064a8b88ca142cafe4a898a32379a543cb83057200e2540c1ef1cc257a48774a7f8afe0e3cb824a7b96da0d446014a7988ca142c962936894ef1bcc1c64a75a02a0a348144a6f8886312a506c2b9141929ae43c902894cb1194285933c94c71f9c5a94a5f91ba13b2170c2e1068129363b584032a4929267f2906b0a8a41d2522c7a72d8128d636987d8945b3e6c94a9122945710048e34a29a75210042be8c72906b20d480a4a25944a416a47ac27511e915762ae952d1241289eb55894c944b105c81e4a1d8fce2dfa4c4c7e71311286608b942c82ff02e40bf80c6930f261c3f3898e8ecf0d8c3c786950d3649fc94c87669423594c5d74a0fa96e07ca506c3450831282694c8af0940b16943c643c5878a00e2501c0710a26035a500d2f701a527fe417880f01a527f61af95a889eb13d4aac49f9a9722bc24fac22d10fd27ce20184f5071124b616194f291d31b5cb8b47d18a0e00923a0c92d0f1d0f261e488e8892b1d043f384948e8337e43f48db68e6f1d046ef87d118a21cdc6d189f51afa3d2425989f31bc127d64fa8de113f22f5c53d8a79124127e63e88c510e6e368c4fa8de10ebe1d046ef89f91bc6176453d8a7906d6472c92a856d1b7e246428885091bae1bcc8f049f593ea27e653d8a792c811f463e88da314f629e44ac49f58e82377c4f9c7e31bc5244648892c68cab1ea432a47758bce06e430647418e8231443ba81bf1b451dd63a089f318a11d064ff82a10e8259546eb47418e82368c3ba84591b7d1dd605a81130bf2164c038851308ca4e644fa8de10eea011a4fac741249a368a028c51300a1)) (q (ReplayFast.packedGroup 6 0x33d24a9cdc11b861f8c6e2494183a6075c0f9460583e61adc507427fa95a09fa27bc4f703fe082c86744f7a12a085c88744cfa42a487c1b5941a890b02e42868940887f4434261910a8477090c11d43cd812e075c11f96cf090909fe07a843f079a1bcc01286ef0dd602b40558039081223b427b81d310d21c5c26784d7243e24ec4a987670f1e53ac17c836b0c0a1f544a382a11fe209fc64d464983922e5a302cceb172d180e3af865105f64952205cabf0fce2aea1e6c43f01ea1bcc37586ef004a0f349268f49141e102ca57869b0e4d102e49d8650879b03d43798025087e1bbc37589a90e2e1a6c35093c50c06074c4f69215127649fc94c80a512421d9cb44853f29d612f404582ef05c633ac3028a2515ba0f3420546038d361bac37981f3296e075c04b86492e921ea40c580c50c061e1c5128c151ec926a637980250dde1bac4d481d3149226a437f86f3004a1bbc375893b2e3252ba4d4c6f3004a1bbc37581f303ae26a4524d2790ca126a637586f303ae1bfc01286ef295e267693c97189277074c93c48938ec60d8c92a4831a6ea125a2d5c3630f1d06ce9ba81b28927133490d443f81ea10fc0568039081223b440b80ad0072102427b86f3092623b426b852f028e16ac1fe88f1018a17822d5c4f713d623b40e980250be210c427a81c1036e061433180c50aaa16ac4a895e90bc1051e2f88435085a1f540a34493815a00e447684930a62205e434871689270ac4347443f81ea10fc24986f32c52205c33f895129d6178240bc43f01ea124c0f4872780821bcc01286ef03a62d4494c921f0a7e029425e8ceb0e4e10d204ac18b0129180e37980250dde1bac972860309e9124e07a843f02a6179c971848d0e2e526c2f392e30116123490e86f3004a074cb14881709260bec17c82e306e25a2468481b103d2581c60a48178082179c379802503a64bd4049867f02d606e44ce82ef03d20c14b44472785c60becb4446498de6009437786488d1f298c685464996a24a6427a853f13de24ea04ac09519d517862f08f8d04ee3e0a2f0c27b11251546754827b1e0113de74682490001124e68289a919fa105c3be8c9e891b19d432c86a2887f03d40f986b7012e10fc37984092a7e12f41fb8e090f5205c4218857514e10a061408f2d019e3aa221fc1f30d6e054ca4d843f06e248f4a9f840888bb343c7b2443f82a6179c971949b011607cc04b86b70de61024a9f84bd247a1ea40b894eb0ba216d431f8e78866347ec13ac1850bc106361cb872705bd054e0a982b30aa1054e68582b51a01051e02080ad02fa10aa07ac0f504ea0634387869522da074c90a826322465cb421f845d23fa344a07ac2750e1e21a40a382750e2606348b580f50a66071490e8153086903d613a870f0e2606348b580f510620cc21ebc2fb22dd0cc690e8153a2ca0be427b8fee81eb09d40c687130e1e051c32c916b03a6454c19887af0f920c141788041242a03d47f791512c72054c12191650066448c787864905121a3c8de4331831a1c3c389827522da051c21a81c1036e0f5c24f8f0f0926126c2168659008205f40c581852c72205c1989123052a3e6a1ebc70f0cb21a8c3158a48828f1c3c13a886904ea1c3c389818d22d6123417c8fef07ae051c299949b243a022c8b2854d05f63c3caf8854522dd051e32c82f91cc6074cb7a84f5028e20c617c8fef0926459427bc64900660bec171916f09ee45420a3c6a3269620c429a86790b82173c51a81470329123638786590e26123429986a30cf645b487880412c7233fa246d1530e1e1964389916d03a612342f987cd242a1e7c3d0826316e2448c351867b1a270a3c878448d8e1e1c4c8b596f5091a2922688c5511a0332742a88ca10fc6327a246c65903a61a5c24992990fb2585c3b28d0122de0c1424687549a031de43d98dbd19920d146af4a498e1e19640e9871322da1a8c9a585350cf219ec52490f119ff0a3c8914cd78aa623e2072c0e505bd06360c682750e1e21a605692148e8f15b42b781c78d064fe20a2c0572d06020c0a2843482a7127c66b8aef0e8e021c045843500b6015c0a981c70a6a5b2c28385c52aae1d7443449ed8b3617b44f64c9ba22a442c2a28fec828f13e40a3875098232b8c55b80751665292627a87d9146a2a3c522499f8b12176c4ccc071063106360c6870e8f17526c22c808a831b063413a94f704c61e2c389487d810e022c2d495568f17335402a827c831b340413a818d0f1621f4797820b1de121f61118209221d1e2e13a8d01031a010430293150e2518163028ef11e56081c78e82fb05f20b8c2918f351d72266478c46058412087c888910b21fa00bc32482fb05f20b8c88a8fed21f613de2a287b3245506360209639031a09f21ebc2fb0f9106360c6870e879b0344836418d87ae024c0e9865905f60be443e9207079a06343e485371492330a0c6c421036e063427a43cd8f92102c38983cd09ed102e75c85231e6a3cac2a28cc2879b0f3429585332936102caf8806100ba1d0c52486050afe1e0c43443cd8aa21a843c5836d079a5d523a8c1a5039115466818cc50fce332227bcc97193632821ebc70f0082024cb1c8d111a26010404980af085a0f7421a818b030a05f40e081c5036e196405881d30e26142407a85510f920f5c93a879f0ea21e842e38b71133e) (q (ReplayFast.packedGroup 6 0x236046815106350236041808b011a07224fcd015040a41ba4f6cfd5129e0a2c4d48205130a1f546759014938752b4380812b1a221c0c4a686ef0de61bac66d82c50486029425e89c32e4e49e24edcffd1a221db414849c3825634443b6894f051626143ea89a919d60a424d4c0011c320a347214291a0de3b2480a867100590a2e1488f8305163e32148c2970522439a4cecedf1e62093478049859f7244241469138929f429c84a828d1ef11c9e3938606813752b404d47818f0246824a0c941219e3b7c11290c09283250410c821b1e5d25068bd821d1e3922d68d3913f052a3efa3b0d139219209348c84727841e0814860443f83ee07d430e800b243d0b06160843f0799026e04d80f504d20104ae99517015e024c90f861d03f20b0214ec2690589077e8698f79053a4322095c12b03bd13366ab8a4515e1124e0fa81f7002a540a248c7d9151e52e2229d1c729721f721e0cd5713f109fe13f91108283433c126913e8257133410282111dbd026e1e080f50256026c24940bd88522e5a04dc09b0e1a545cb6696cf007202f433993e90e4e1d8422980370106127424880af239a070404c8ab9083e25040c88141116925060ca933513b521a60e08b9688a75b34b678039172e108c21481850fbe520c2b785790952114cb1f4761836e17aa393c09b0e1a14d407993ca8af706cc7e040bdaa2e00e405e95ec892703d409582c483673de41268f8c805b191410e9463005904ae07a83c101361c34095857b0582029405482c30366538c908891e83672bbc57897131aae1c9c2e78535036616944348404836716940ea81b326ea21a40fd81f703ea12a430e8761092521a63b183250f2920d67808f33052a3aa22bdc0a52e2615ec21f481b851e3bc221fc135087d13368678f2f0406443a21fcb8d20290f361e6843f22260a2c8a143cda272464c14791088257029405480f505860f0404d870d1a225bd433983cd058207543938535099a1dac095881b093a29fa266c67303ee07d4af4861d0c521da403184cd0b4e1d54547837125a9206e29481d50ce61dcc3b5812b064a29fc2d381c910351c9e29481d50ce61c9cb0b876b02561b4c2b68a7e8e4f07ec0fb8769146914a633995d10fbe15bcaf443cd81ea0b0c68880a501520f0404d870d079a04d42bd88352aea14a4b6d4607a21e425410d90fc8af753a43b99656879b5744a7483cd2aea14a4b7543cd9dd20f3421fc2990526439a1e6d18f2212084479443c18af603d204ed3e929f5026e04d91ab013a45041e0828f22210f0645682951f81027604d870b2356025c12f95d32a2e10fc16894ff0e9a444404e8cf681370f342bd809b058600e43ee80f388462e5a05ec1b7172d026e162857b079a1c2c47d80a915e2585c3ec87dd1a2253ec2b7857d0af20b0404d813501e61a7480a81ef07825b6cafb95d9017a284cb618a16878302a4252957707825592079d4fb1a2203cc80a81ef0e4e270a2bdc25f087e11ceada94fe813b027405f84ff036e15ec958443f84be0b121e6c70b0b9610fc678869d0d2e0f3423981d50a075c9c160c2c12226439c14a8f8288e723ec94c43cd8b9e172c2e086b904be0f3221fc70b01e611cc0ea81d7087e29f44a78a5d0a3a21a221fc727087d11ce07985cb0e1623ec74387a90f4e16e423982c327d200e430394fb0f021ecc281827f098618144a98a930a222cf2239c70b11f63a1c34787a90f4e16e42e785cb0b8223ec16280a9014a21a430284ff0a0615e423987df004e04d407f819490d3468c89e8295051e3ef4456910c858321a4160828f1f8524ee8d1913d051e4432434d14305363e323d9d0cb049a44ea3c0d13d049a4332393c72709864674147913a8e4f468c147913c8c0b53443024607aa2e172c2e0946b012602fc27f857b167d18164a9852b8a3a144c6ec427fa12a093487340f581ea317c0a341f382fa474404a40f5828e03d430381f312821bac38b852b004a1bbc4ce41f381ea051c30387170a5614c4299827f22d21bbc37580251cc645ac4a085e703e6487439391650f0245bc3318a6283e707cc302817113de58f23c0c7770f6621a43c08de890d31ddc3d98dd48e4f487489646759bd237546fc85ff1be5181e0a3827f01ea1bcc37f8e630bce4e5c97186070ade12340f9860508124e9c05689ee828f19d407a827f028e1bcc012875f0dde1bac8b489a922d6180c49d8cd722de1e3c3c691650f6616a40458f0f05f212044c28fee8ceb09fc07a86ff22ce45ac0a389a90d42335c8b284c3128221a44f687370dfe2534375869b0cea24ec8b7968905de463227dc0b3100d0f5e1018f0e828f03d413f83d709f6398c8b58a0f22d21c5ca5686f3144a3e6c0a3916f0eee1ecc5388b56828f198c17d81470e4d29c63bb87b3016e37ca512c717144a4bd2507c0f504fe0f5c27d865910d21c9a27dce6303e6181435b8409015a1bcc1fb87a9012a10c21ebc27f01ea26a453891690e2e52b43798d110d1e0f5c89184fb1f360a9c14880b722c6283c478877d22a513ee2b396db16e10f5e68884fb1f3602dc507877d0eee0f5c8a944fb8ace13ec5b8d0f104223c3a538c9a91cc6250433a86ff0cb221a437586f3129a298e94c8095207929260668f9a944b06dc81e4a0f9be636bc3f38dee93531bcc73181f30c0a10243d480ad0146) (ReplayFast.packedGroup 6 0x429a281c50324b10fe633e94eb07f2535a27cd59b136502fe05f85170a1a365a0f0c7e31b3900be01781e0879b5c5450442c18ada15e4a5d4061809e018437983cd05821b7c36e867e8583018437983cd009e1becb9386fd27ce253427a88cb058113de287851b1b590f36030804f27ce1bf4153436586ca56b2160d015207a09dc814426797860d3c69e424d8ebe28120e3d19f1e5a12048cb403d8b4a00f4251413f968a44c202dc08b26aa169402d84a280c3013c0308267009e018404b813e8353005498e414589fe242c23893f880c3013c4b58060817f366c2858dac811b4b940e3406185820514046804f00c202fc36f86732e2616d43af83fd13560a9c49d80930c0e04dc06284f903521d1c2bf40bf811a05141608061009e00e466e85b515e2060c35684d90dce0dacb8a4061809e093401c86e30db21b7c1eb82a7079a1a74339809307fa57cc05f81a9135604dc3938061294e15fc06886070e8d093612683fd0799093602782a70d3a024cac382b128460f5a0efcced24b1054e05380fb256d05160468153049a00dc0a281df254657da0efc2a702a7013c046870703bd023630281530119113e22785e1138902360278649011a3444153869d15e2355c2da87991276181c26c84f70dbe191415b8b5b0fce2baa322c3dd0c8a06940f544f789ee00e2324c04f0dc21b5437186db2d9e5b3466e844e89ef251c1578adc889f4b942274153809e181427b870511f6192434e82b302a60ad44a4972c8d3b43c4891828f22d91926027860509ee1c1447d824d0dc21b5437180372d9a545c043958b0eca4962322c75f193a271464b89c715ba32245fa8a090aae1a0c2388c988c0f1c1449d45b595e21e94284871511f61a844f0927e89ef13dc87894b122d1093612685b521e11816027826f058917864e987e913ad13462688ec88af753ac13ec27d1459154667c90b71e1e08748b4451f8eee36f2237c5511e1d0a06140846f1e1d00b610e802d0eda113c68885038ed63e22268cf65019a41b225bcfc104923e32249c0711d9111ce3ec84b725c911be524916688bb117481e445780ae3aea153c5e1054d113e92c8d1087af1ff4573439d965e01cc6cf424d8b6a0f5c85b41df8c0e10a44fc41418cfa05020a3d4d527d2538a095c5d91231039e66d95b501cd03ce28f8e78813b44c48be824d2181026e2148898811b5c4c688404f809e0754046809b0a5e243c322809d0e1a19f4a6a94eb094e113c677409d811a026c297804f03aa243c322869d0d2e33bca7d404f811a026c29781470c8a02b401c80ab0be2013c90a92030e1a129c270860519b6172c23784a30ade03cc3ed404f811a191405680a7009e3dec239404f811a051c32280ad007202ac027809d129e576204ec8f10515013e04680ad0072027404d852f0e1a1e044878645094e04ac268844f009e244c37780c52e4e4a6494f409d811a026c0a3870108ae1a7429780ad0072243c322850301e613d204dc1470c8a023405685f110d2026c21f920327d21c0c270876b07f65c0a04dc08d028e191443480ad013a026ca7f849307e60b541ce409b815a029c01c80ab2b32192404a809b0e0619f4a7585670f0207e4636857b090603340ef8b3301722b2a0efc4b52981026e04a870d0a4e135c05e809b0af612044a98941043a107c0ef4953994a02dc56f409d828e19144348701013921a60a38645011a02ac05685f110d2074c901921f238a187c311895919b2031401c80f3051521a60a38645011a02b401c80a710d21c043818cdb0de602543c08953025619242418ca9194a145456f4869828e191404680ad2b6a53fc05688690071254e045894f83822262434c869113123c6211889890d3108c1e6481b830a2262393cf0110363cca303c6070e4e45ec10090ce8f6726e43f487e51ba5192670387d1133919160468147015a0b122cdd0d3049a450a148cae1194601c45bc40f58c3a07e205ec05f28d5026e3d9919a811b03d404d87030e0252b404680bd0586166a13fc27f0521166e9018cdb0082545c05784cf243e024c30e81f90c0a166c886913d051a3ef2302c083010e169c4b884a28b37129c2cd913b22160a347dd459b84fe254c26191411f820a348884291a332120c795428b8516261213fc47d08fe3cba05ec08d053a03d2046c0f501360234161951729a60b0c01c870319b61e0438080bd04fe1bcc33f804e84ff545c01c803710d2020a0d3c5190a3632a205ec03919b6025405e8726811b03d4046809a828353ac0fc8015247a470a04ac1412349013e13f857b1faa253c14686451e020334241804e811b52b438087030de61bbc04694d50ace53ac0fc81b100ca0254688876d2422154c255934703923d94764906f20d653740d34095811a1bbc0fc806529d61dac2b394d50de652b43808703128223c43ed85c7012a06c41b1868f0c0a12240e48ec9019a3d9204ad19f219a0874796408da95a1c0404689a91a221d7c328878d0ad615c42d4859b268e199c0458703129a1bbc37986eb0e020a4433f972704864a6404a89da85231bcc3758cdb0e02253c14589850faa025424b8d110eda192414849a98de6336c380812b2db60b1405284bd13d902363798cdb295a1c044e180372db60b1405284bd141e34444d4875f011a29d47b24a0f99b627b24fcc9f91ff9)))) (q (q (ReplayFast.packedGroup 6 0xa9605b85f71016213c3ff80d509ce0a92408c18925f91dd607083bf1ad21e6c12183a30d92177c116894704b62134425881112521dd43de8d9b0e561cb4b2e8db28f031f943f183cb01c21a3c1df8d690bea30fa3aec6f306b2242c547467f845a0fbc33f43fd87da059c05983fd26211b6e11682ad291e448410090e48d3b0fbc988455f82ce157c91d467f904640aa324c7e3157917a62f4965e86b31bcc1ac92a88bc3376c9ca8dc28b6715ac0b194b923d9103e34e8d9e87fb4d14b5d40e187aa00e42f3875d0312182c2c091d723f64b8cb2a83bf07aa0f2ca4d86db081e177c1fe80e11b6a36bc6ce8bc513322cb2255c0710e750386364818926d614248fd85e725c659541df83cb074603841508b2316262c9c396844310690386364818926d614242f391d723f64b8cb2a83bf0796526c48785e101c223ec46340e181c24e8461e43fd8bbe179c8eb91fb25c65954a4d84ab032e17e43f283fd120a0a844788b1e8957177c2f392e32caa1f942f3860b0b02475c8fd949b0b6629bc6258b6b18b612ac39d45b38bce182c2b8867e881f1d740c491fb07b20f2ca4d840f165e1e045e3440f8eba06249b585090bce475c8fd92e32caa0efc1ec83cb29361b6c1d1890f0c9259542078b3b11562d2a207d6550b6622d4207490f8bce062430585712caa0f5436d867f8cfe125a41ac79b096220d2482c2bd120a2edc2b08bde920b1dd440491f3258a49dc9d58d8487fb2ce41fe8d9c91f71f9436480512b7236aa2f0c5df164635845dd879b0bc123c65a48abd0a72059c3cd96c524ed231e5d58bbf0ffa2f0234ecb2f0d3a2f1a45ac8ab275602d498b948a91572c840b380c68b6716cc5e9464996da2b5c6268c6900e21922207cdb117c22d2c038840e9047525422945ff80e617fa141c0b71d45035e05b850f069e11a440e882310ba4b144078489289a0a0c06b475d8db606241e583d907aa0efc3ae85e723ae4edca4d88ab164a231c6ca48ab916a1f944558b40916b2d0c45a8dc48ebb179c305857123ae4edc1df83d507b20f2ca4d86db23f61cdc1d188f10eba2c946ca8bbd011e358c61c8da700e24bf40d488790e5a34dc1a7822d1dfe0bdc785475d8bce475ca4d88fb0eba00e43f28b4118aa2f6c15e92fd0d0235423aed3b729362cc4622803917921d746e148fba93635fc6158b17175e33843aec3550eb923c66d48b4318ae360401c8bdd1b8a4bf415e86811aa523965a087e51685231ea4d88c7177a369c02896551b41231ea4d88b5115722ac3f285f51afd22d66f48da91b0246fc5ee48ab811e1f94686488594f2228a262cca106963502144c4b108ca142c46388a3098900ae01582888633161418c4869816a5a4c404948a90a74b14aed48358bbe22ac26245e19ac2365c2f08c368f03179c9718d9f0b2601c43c047278bee1c9a3fec4b112a91e066db85e7063236c40c493f08eeb01c4b11475d857a5cbc3ae8571101e49ac44283dd08311d763ba972f037214242b8849701620352023c4650b2217e408c8759008e4e62393c46510a51b6e0c493e08d3f2f4c3f28bd0881f37cc2078d868b670af4b2a85b30fca17d46bb45b39baa372c6bc83550b651a766de8db100a2310a340c347022e0f7c7884669a58a5d2a120cda7048236ba1ebc5dd07ad022602c80888c93318c6268c5718ba161c18c41a98352006cbaf41a9aebe06a4005801900aa20c2303c0b31ec117860b386148b6b059c6b04551825e23941a58d3e8a530f5404745039d86411410e8ff689a3543ca2d44ab989601c456a44898eb24d720d6cb0b1579027e0b587a9080203240d6809f2a6111be03889471df90c662ed8318889f08b477e43fd989635dc6e185611b910fe67619041090241121ebc5df0e6d0eee472863e84e33b1c1389062871b0fa48e0427f84fe3ac2196cb2d1b3a14646d34285852a0a6c775427f9d3e081474e427d80063b42135c26b00de01cc5e8426b967201d455e4261ad462e020e3cadf071a2b8a0a3c4790d45050609a87da80c3146c56f402d80c200b402f81d523fa53a430e862b13e657b2027c5d7155500f613f81c6805b0184027802d00b2051ca6a8cd329ca0a14a7194df15de18743408141058a1c24130803d089e16d445a852904360c94572403da422022c01e8082828f00b403094e529c619f4340827d0ce64ffcb7684892ddd05060308147005904ae05291cd030a51ca016c061009e050419685290e1204ac02783f9005a0cb40308707028214a41eb868f05864fa420f843f128100b60a08061009e0cb43848529005a04ae13782c508461342016c061009e0cb40a083f91aae241457887a50e0e2bbc0ea812b058a090c1358745106a16d445a8669005904ae0278af10d5a355c29487070e120754161911d27d2107c1fe81fb087e19244a08ac107762b7c5758ae715b62aa413f812a86cb18742f0432d8282181c027414187f201840ea804f0cfa53ac0fc801b02821bf437c86fb05020f5c34785510cbe1a7a0a0c04f0dfa018433e81f900ca53ac1fc804f0df21bec908828109560d942818141036211bc1968483039241b2281cb3716461f9c59d43f9809e1b5436d806107f2140a196ccfd22d10cae195832c8c935c543ae92548c8b2ce44e58b408c0f4f9c13e4605817e36922f0c6270dcd16d68698f79052a) (q (ReplayFast.packedGroup 6 0xe8c1a38419110221240c4825a853f2cec03a8aea84b708b4001825a82bf0f54b03808e81df0db43af830302bd023e1e5829f011e1574151408f853e0f541df808f01de16a41b6875f2e3a4d9422596352b66171c18096fb08de26ac1e0840512425c4c4e287010db511be50f8a211241057e3af836d24aa16a408e86cb02be248400c8011010d0e062c194da86070c0cad9429f87960384237829f1b762f0c1c08d69102230fc1ea855f011d0e0691e846e853f11bc3b583d5077e023c077836324aa204414f8bc717562d845dd85d9054a21c4471890915610a7e1ea808f01de11bc40889ab098a1d2439c876b06c649542a983bf053e322450f8d671ac2309c5a880752c2e28242e58381281e142428886f11ac90e06473881307010a7e23783d5011e03bc40889ab098a1d2439c83a3053e29646218b5102ce08b491d83ef2c2e20ac3cc9686853f0f54047855f0f36176440889ab098a1d2439c872b07aa265c3b5836324aa154c0478bf5134230f461b889d239649fc5a8822d055a0f743a381ed0992213c46e829f281e59440588511187252fc61d44c981c20e8c49287bd0392000a262c3630ed61d9c637919488df0384151846f1a7a132461f83d5077e023c6b483ed080a333c1e084c52e251326070846f05461324ba48d68899303842378bc3193a0a8c3af8373089a366c03a808b07aa023c1e084c889c707bc262c22d29d643a2237c2a308de0efc5d58b7507aa023c3af844d17760f04558808b058a01cc227446f8546154c3af844d08de13146a08db71b3e045c2ea942d165d11be151875f089a0efc2ec846f1a4a32246b08117069650b4589446f85461d7c22683d5077e0f04237808f1722022c264c2c5089f0ab4227446f87aa023c64a822d15ba022c162846e878352541e04467896a1d72226c6a10c210d263a58ad0854b059c34e42a381de14a212cc0ef04d90906201923883e30f541df8ce681df090407783cb077e364c070824303e2096408e81b5028621e497e822d089a357a12cc3cb01de09046de8b57057a0efc6c98c6902ce0f8c11680b30b5a138c41586e910da06f43cc932683e3090407783cb077e364c6de8b5704b20f840b58bed057a03846fd8aa515460e8c4088af31abe106434088870f66238cb6f8de90be207c457f8df30e6637e212ccbed1b7a2d5c0708d93048631a40e4927702ce20ac417886d067219fc0de80ed0f321ba4447424184821fa40778241055e096412183cb01c22d541df8d91045a0a94633811d036a050c43c92fd01c235741df82a31b210a9607083bf1b220f841d18349016616b46ae876b02420a9212cc24104b20efc07783cb01c20e8c3f4868f17d6364415e83e10b2a0d5420c8883104220446ae837f1a050e163b985670361096612080ef079603841d183bf0fd21a3c5f58d9118ce0af41f4835502ce23ba120c25901de0f2c1df8d6d0486038412081b502864bf417b8d41054708b4226424181c20f2c0778b2f04b205ac1df8d6d1b76163452d8a5904862f1c1168947054635041a78117070a36c41208da90be207c2120c5d70a360b84a1680b104810e161e580ef01c236ec12c8b2f077e35b42c6822d0486251c1518515016e0b846d48b2f016e2f1c6a0834f128e32841b882c5101a45642978d9e85c3175c3f842a381c236ec17081b10ee607b405886e90de60a8c6d888550a2a238c401948884b303bc07083cb1b76310c5978009077e35b412183a304b22f1c11683ef128e02cc2d6867f264a1014a1282a586c259aa12ccc431ada059c121822d24760fbc4a380b30cfe20ac271932510da1ba43ec87990709090653b8d9e81df096415283bf0312090407783cb01c2090c08e887902864bf43f38d5b15da1132152c241077e09640c492fd01de090c1e580e10fce0bdc6ad8be915da0d1c1b89026848303bc1e5825904820efc0a180b103120a92226c24308ce3442152c243165a251c6b5822d058a17f2120c0e1079603bc6dc8b2d178a0efc6b5825902d6295c52a8189048609042f882f7045a251c0f889f5204636bc3848515205d096612c87e707960efc0778d6b188217d4596425981c203bc63280e1079603bc1df8d8f1b720f8c3cd818904860e8c12c8d5b15da215a12cc0e11b1e059c6dc83e30f36090c1d18aed132e0e14157800313ea21bc43690230e0e212c440903104b2106410d8d1084830efc07783cb1ad61e6c0708db9074626cc28d96df11ba229449284c904820a9422084f90e5611346da42419b7226cc120851b122612bcb4b4467a9d20b144664381962635844a380b32cc50bdea4a88790afa1242133c4032cfe27ca077c0e107961a3c3f187e5077e35a412180ef04ce17d461f81b5023a050c43c80b113ea08b44a390370bfa0bdc3838796854b1b242ef87bc84cf1cac39695691b6503be07083cb0d1e1f8c3f283bf1ad22944b7a824317861e040b587751b4a17c44a381f11b5a02dc1338db30bba03ba133c0e114a2043c57f85e91b3627cc0388a031a7a4bc423440ef84861f9407087e3128e2f0c52783a3102234f413380ee83e3090c379835913f64aa4965955b0ea211c43d288e913e903be08b872d23b603bc1f587590a7208b42ca85f7054a2124436869104b60e042a386c50d860b2c27388d108ce07c444b88650911139e08b87590c11) (ReplayFast.packedGroup 6 0x219442e8825122a5aec90580b101722cdc53b8b468de32aec55a85e727e24edcb9e8ab70a062aca362cb490a062ce2308c02d0bce4fc43c580c508b9140e3fe82a0829f5054059814e821b041c08686c4895b0b0c290834306d20d7c25681c5084218440f485028c231cc43a544ad8e661c942568d8f163e4edc37844ad8e4a18445638c3100de4edc4f591fb185230ac61786890e5a12b2308c7250c22179c9f893b713d647ec30685090bfa2c5458c8b1700fb01f41504725976e2ed42f393f1276e27ac8fd8bb1175a284439247338fc61ccc6198b1f0af634c23a5cbb700122d7a378c9eb23f61e2c03786f11b1501f6232868900f91cce5578bb716be17a45cc47318fc630cc58f8113020216146bf4725975e1194344807d17651c662ad81c28de335dc5a78d7e8db71a2403a83de8d8b3f1c8e6468781721a1a361c3eb07de308234ecab3156e01ec55a448b97522fb43ac848a8d270dfc2ad91b68d032174a0a467f8f6e3d4a308cbb5186217f458e4503945e28c427a42158a06085475e8223200917f603782b501663b0c2fe8f608beb1edc7684047816a011a2a5c5890a9514861fb85f503160ee429045f587ee17d22fed6ed2be517d60b883b90f5238243ee8575015a1bccb1e45bb838210a45bf8abb16d216ec5d24297852e403a2c2c5d70b09148629084308bd31d640e145bb83de0fc415a80b321e653a47ce4265a23e09948504521883e05c41dc87a90a41161628d95468afb0ad456a457b8b1e15469c6839b06fd08562818217042a3b3a11ad67b046914a646d885d06ba07bc60145118f562c4227cc1f1005913c60f889fc89d735fca068d30862b005c18a44e38dd24efa114c34d056a07bc11444d1856a2a02267c9b5136e147428a8c4d272a3172264c2c32b59122e5d491b7170512265c091b7174d11ceb28869311a511be039863c889f145405b82b50fe111364a589211659112e9cd948682bb07640e982b8821304240ac815d002e0efca7a862105be023a20cd6c103d64a320aec15d0b4e021c007803b077d0f9e0ec862503a618dc3aa82b885af1b9463c82d70e7e1d4c2e58d5516a211ca133c129247a1dac0f4826687c715ec15341e983e2187c0f486df2a7d0f86a7594fb0e1d0b8628d82e081930324268973685ef5afc17b43df8bb6122a1ecc50f10d10f5602084ce879707c496a43bf83e255ba1d1c1f126810dce0f8932086bb0d3c244433786a2154219ac1f112a10c3e0f8881e861b07c4b46430b83e21c92184c0e1273d0c1e07088de86070384931430183e20c3217ac1f106150b160f8830e857307c418442af83e20c1a152c4dd19a10a8e0f892a684db0c4419b425bacb21f1212cc33529f5046e422811a81b714244f4408f811e036a0f8c3d9011d06f63ce888f265105fe28a8da082bf19f438a40ef823214e40b3858508ca23242dd882d09d65aea047c08f102205fa047c0e102be03bc12c8a9f154224845f5808f077e36441ea80390746319c1ef8cc682ff03840af80ef1aba096454f8aa112422fac04783bf1b220f5401c875f07460abc2268dd30d022d52077c2590ebe057c04780e1074603bc0bf83bf0aa628bc5188d8912422ed42c481bd1862323c08982b906a2096c44983e903e1096e0708bb5191e0d4408983a31a5e11341f381f1854635d20dec0e1077e28c45178921176a05fc3af83a3102234bc15783e5022e0d1c2268d751e222c720bfc0e103e103be12c815f011e101c070837307aa03bc0bf81bd0782096c2ae8b6902ce0a9443888252b1a2aea12dc3730ebe038433684052e2653ac12d836d2b660c6c18087010df220fa12dcb7f09e22e920decfc9172505fe1b983d501c20e8c09783c102fe0d8c4498039037a0d441ef8c4900ea08b40458efe837b157c5ff417f81c2581c1b9840707462a4401c866d080a5d0cb898c2109c62ffa077c25907aa0dcc3af815f011e101c07080ef078211340bf8b9316fe0b140458c0b089d05fe07784070ebe113407083d52c0e0dcc1e0826d058a022c1168c131df9057e04783a304b21d7c1ea83bf0aa6057c3f3803902fe28dc6c68c351472160c4908c9317720ae41a8811305ea1064441882104b604f20bfc3d5011e09643f380390aa60e8c18183e302ce06f40bf83cb124227641f0835c8797552c08883ca82ff059c1f180390ebe263c4c88be70b062e0c54383e117520d8c44991cb113a2f4c2b68571045a05fc5f08a35016259ac2d843e187c61c6494541bd8606023c1ea87e700720e8c1ef89d9011e0f5412c815f0fce00e418183bf0aa60f8c0b38113079649dc415886d07c21d9c39c8749037a2d443cc8af087c3059c3af84072c6a1e640de43df87c60ae41a897428797289c54c430387aa023c12c815f0fce00e42a9875f080e038463189b5136e160c4908a7b18060ae41818363132e08b40e4902686072db46018a7b0746309422683df022e3134151c41900ea495a0afc259077e0f543af808f07465c7440887e70072057c5dc8d330b1e0f941578117068e10644418821027a324c12dc44d00ea35e20afc3d5011e09643f380392e3a057c15788111752154c5f383e10ebe0e8c5c1844d068a2f4c398851d157d057e1d1808f04b2154c1df83d5078220443f383e10ebe057c226825b1ab2352464383510e621474588425b8072))) (q (ReplayFast.packedGroup 6 0x2e9416195a10ded0ee609c80ef079e01f401683b9069e11a46338ad30f6a0b0c5ff822909a2166462444698772045c03e83cf005a04e4077810f054613ac16195a1135619bc2dd882d104211a46728cc7191e303c3d88167272a11842568cb889d701f41e7813916aa0b0cad08b1d0e4a2b9a1dcc07d079e04e418a86e282730c541e781390de2140a09cc3b90fc6163436d813915ae30d41f5852900d602b462b4139879e002428140ef862a14f41e7807d120e04e436280ef161e308c5d382c30c1e56840808d310f563542077c07d079e241c09c86c5062a03bc5ab8c6917da15ec66440ef80fa0f3c483831502721b1401687b70e3e03bc1f3c2c318022b542be88f3069645743728c5481df01f41e7890702721b1418a871f0d7a5a7c1f3853d058656844d580ef020213ac9e991f311b6180403589090a2a1782077c3cf00fa0b0cad08b1f015a03ba38fc53d157a2daca0680ad17b504e603e83cf062a04e4161860f2b421bc45868c21174a1bde69780b3111a320a378c7e3099f00246124139862a14f426786f102722d54633938d06bb20b4410837f198d04e618a84cf0de20d3c03e83cf005a14f43dc87b70f6a0ee433786bd058604e45698bff056a01bc0f78f0d29c643ba09cc07d13560b0c0f4892d022e0d3c3ac83e70b7620ac4168691119e208443094a9027211a41ae831d0d0a03ac0348211058e023c17a8cbf15ce18a4317871f0f4a151c60780b32dc21f6422084a711961bec7da46f180fa0f3c371cabb16d20b0cad08bb5029e2dfa267c3150fc61b6c1dc86bd00122b5c6318c350586133c1f58529281d1b6e3f1807d16da002430746c5862a2fa45a9853d18ca356c9c6882d10420dfc66245bba9f216ec0cf46c3974e4e3455e46bd80fa183a18ad2cf020a07041e7807d2b2610d403e826902360efc2d383148a23309469985111aa51a1e6f48c6916ae1eac6c945f98bf2301ca7c4681858a038c15c4611869624ac3da8f1c87730ee4308466f8d8630c436183f11a5d184603e8d4a8bfb107401645038586140a2ddcb1d016630c22abc0e1085d14863ac834d0385140e03e843489ab0d340f783f121fd122eaf182b887a331ec1ae407d879e01f42f983d10dc61f243d082c30a420beca9f42bf8aae2f6a141d45d207101f61e782c3057e0dac141807d0a420d0c6648aeb1926300c1b4835f170659a4643859527a620b48f9882111b64b4c6568459198e01ac0568cb4850701f41b482c30a420d0c14181c50bce4fc49db89eb0f165cf4b7c934707ba03142458ac117f62fdc4038bf917fa02dc2218eac8917122c0b3879b07ae1354089850329f220b441092d319461854652450395c22b8c2818ade89ab2de45bd8b770ffa2df2245cb7315b632343e08c8a85070a0c1b4835f05860f3c29083430d7a1e6c0b3848b1906274c4ea8b7f15ce04649e9802d105a20849698ca9272a32e405684ad99621ee430a448b82ce0da405687e315d232cc5c080b30cdd1226004874b163e163c275428389aa300203ec36b00f90746089850f2d2658cc40e8559027901f61a1807d03a207040e2828318d22d5c5f68dfb022604042c28de88507074403e852105062b5c0e08b6d00de071463382c3015a133c62b88f32dbe309447393e910261bcc31e8c5c850707140e080091b222d5425f8bea83a301f416183cf0486101c0e88b570fd612b430841d185860f3cadd807d0686090c20381d115ae3094308836916da02b408b83b518ae21ec2c2828283a30b0c1e7843107ba56ec03e85210686074424481670336122a256c92f10ea0ed2245c16705860f3cadd834306d2122a244c5e91a650a0e46a87ec83a30d0c5888fdd164101f6256807d079e071401687b9084207041a180ad091207441418b6b15aa31541af86808507074414185ba83a30b0c2908a9d15360742141c16706860d7c14145bb85862af44b280ee8913071421082c30a421f8c24489b1135e0742244c421038a122425f8421038a0d7c2dd4489858614844ad895d03a307a427a407d895a0da41e782c3015a0d0c1af807d03a2308c5b58ad518aa01bc47982b518ca179c9f8878b018a2bec75141d19356059c0e884890bce4fc49db878b018a02cc13582b51d45122614185fd17d10a0e1418681174e12242ad940c8d0350442c2439b93164e545ef42839aa215ec5ed41d1957a2d042ef80ef0bce4fc49db973d0d8903be4b08b4116a62464322850d272a2d2203ec43107ba1f8c077807d0c221ee43da87b703a2179c9f893b70c1a1e2cb9e80c5100e14241cd82832742307c114d20b123a210c11442838506311a1cdcc4f05070ad414141d19356314c6108b69135e07bc1ae885f10c62294421822918924e54a8c8c5880fb2b3456985e727e24edc306973d159e2b2c284807c81df1f8c21883dd0f36059c34386110f721ed43db819b0db6179c9f893b70c1a5cf428480ef173e2e749d08ba281df059c0cd875901de07449058681122907465e68bcb0a720742077c11902ce17e439b8bc917aa03bc57c419b822633941cd819a8db72e9408c94150166515a343c7e30f361bc439285e727e24edc306973d0a120f5c150872d0d0e2c1c58287fd16111a1e29c81130eb21bdc36d85f90d0e2cca37bc1670bf22cf46048b3108ca03bc37b47258fc600b458687b5282a) (q (ReplayFast.packedGroup 6 0x357466381a11ba50d061ed83a500710cce1e3833282531dac0ea81d9080604a41a043ed8f525a12199c7a32d0902960528038810b02d44ff8332804b179c07081b928a5006e3d194b88027269c042801b00265bd2010c77b22f1004e03e8025002610f401092a9015d07ae1af82de810b54e44d5401b804a10f495483ed091207ac21d847314a6250c534844b0026006c04280250c6a18e431184ad27922d443d48aef2e2628c43a883a703e2124a256c1eb08e6004c0108aa11df602ba239c47300490fb60f5802508e625720f5c3ed0bb217ec225801b1286122421d86350c7218ac311894d16a214245779713016213341ee87511142499446d88e723e6204cb4787e71346290497e823103fa07aa1f6c02507da592c4b443ed895a12242c785fb128610ec22586350c72188c2608a5b11ae2a141f68b5100d62bbc47380b110265982260d64b004912b6012843d2551122622580250912592c4c84489889610ec4be8025131211ce2f3926688d311f479d443b80fa004c010843b015d0d761ae8b96887717c421d8469238a0092234d40900fa0094318843d0c464aa43734467882a00b2225c6cb1355101e89290f3051a3e7214bcf61052e40fa1f6caa10a362a121f3c7a902e2115498d83a0879f17b40f89564823f047c084411b9e920dac0f8810503824b3c2d4898329ea046a1e4c1b526750ee607081b90802032209fc255049204fa1dac52708cd0cae6b483ef187d041e083955e80cb019419543b18762423c14a8f7487630a6c1478f7687472ca4b4592531dc50e6e2258604872b093c7bb435d89de091c43f435ba9fe52ca18ac31504a2095c82343159fee095480343098e9a0e548ef42dda2de4354a7f890c85b753fc47642d7a076088c763407d87b601f2161c7c70eee1dfa11ac7ef061105e628d87f0827b4af41e54139820237a2056c5ed015206140bc407d879e02b403e84c8815b01f44cd80ac821b04344dd40ef8e325032056c0ef079e01f47a4890705ae04e40568a13184228545868ba501660c546a38071058607a48e58c83056a022c16d8ea2815b03bc7a4807d079e241c09c866f05ae154c0568b5518ce2fac6fb81190b120d742dd40ad9e9201f41e7890705ae02b45b4813d189206845ff413d936226bc56985a52c32158c5ff80c518b20d2c0f780b71f0102b67a4807d079e241c33782d70aa60464056813d0b7620ac41686911042218411a83151e9201f4654808b181e32fc4e989d5005a02cc16181e923960b6c3db87b51d66234c3728cb085b70314a7486f32e5a1d1a11ac34b06fe156c414413d815a3d2403e83cf120e0b5c09e8b3715ce06861a5807503de022c777890329d653a4792413d92b625742d296190ac62b9c0628b47069607bc05c8f80815b04647a4807d079e241c33782d70aa62ed455d8be302ce02cc0d0882b0d2200b43da9367179e234c0568bd8827303bc7a482d700fa0f3c483813d02722ea45888c250b1e08d42884139827a03bc7a482d70aa601f41e789070ebe04e460f8b5d158a00b43db87b50586495460d807108e62fc40458c1d056a1b9478b41398bb23d2416b855300fa0f3c483875f05b6163c16e802d0f6a0f24aef925507ba04041cd860111b647cc09c94f906b50e6e28d851d1a850d6e69384731a510b762c785d916020a843cd83ef29f2246429c85f9105600b43da86910a8e13040568b0685b73d245d18973155a2e644ba83ef0b5a530c8f98ba111b658644848b9c827b03bc1e7876d0486101c09e802d076a21ec46a87ea827b03bc7a482d70aa601f41e789070bb20b6c01687b70f621ed409e835b26ce0b745fb8bfd08e602b45fc42dd822e0d2c2c2806f011650b416e8c4486b7163c1e783150af6140c080938d281a47cc46d890919450c563af807d24a904f67a482d70aa601f41e7890705424d9c09e8acb08e62b040458acd069601d416ec6e51e4504f67a482d700fa0f3c48385530542022c09e8adf08e602b4570413d8aa60a8429c81170b1e17641a581ef125603ac15189ab239615b416e847300ea0ebc09e8eef015a2074a758b172b3e2cf216ec3f10a72163c58a93d3123217e44158691015a151c2608b3085b717647a482d70aa601f41e789070ebe00b43da82db05ba2d9c92a8b6308e602b45b242dd80fa4e348f988db12124d9c5e68583281a02b45e442db80fa0a8492a8ab308e602b455a42d7879e01f40e085a9020a3bb4134811a857f1d7c7a492551ae508d608095de8273307c91d8d2c81df03bcb598315027203bc11a82bf1b1e2d4c6ad8be918ca059c9e9882d104233141a58692857f03bc11a8139062a0afc5f6858f015a1a1a15fc0ef046a0f3c0168315027217643d882bf0b1e0b5c5878c231a621eac28181011aa10b5e18a80ef027208d42ec83cf005a1ec415f87b700fa0f9c09c831501de08d42ec83cf005a1ec415f86bd0b1e043c03e82a30bda0b0c4d581e905ae4f4c41691f31042236c9328509015a0e8c39f8b510e261c5436c958b0c8a01ac1d88cb285af2c7c0808488857f043c03e82a3174e263455e8b6b0d862edc8f983ed0586236c4848bd107360b5c15f4235821e01f415185ed0a760f3c0b893e50f520fdcaf080ad01520b7416d835b046e0e8cb1e82350ea6529caca413981de5acc18a83cf00fa04e41dc8c21161a) (ReplayFast.packedGroup 6 0x103c1d28c351642364c5dc8d8700a235e240ec3ab075235946b58c27162635840288baa84a7094c71c8e3d04aa38ea129c25304a2095c73342539d1a094c731467f9c8a391c3dd8e42822b171c2e2881d022a3a22325c0970f8e15ac95c45238a461ed433f44bb8c96410c7b580cb1d990e766cf8da9139a2cbc650839d097520ae27586ce8c0f0adc303482784a23a72412c10b01fe009a411c12506e10b3e4118825059e3b6a412c25304aa3b7a411cf171dce094479846198bce07149f842cf84ae3c3a166cebf1d8607fc75e423385be0c02003d20f104e0b3416780070c3208ca40fc09300be009a40ece950ba1032620080c8902335ac6b48009184d15668f988db105e4b6427685592c890a3621c828d053640d2406d1c327fd201e2668a8e88fb120423e8f1e9007145c2868b3287ff40248008f5b1d7a0ffc801465d8fe6197437347ff957a4f2460c47979226172c9e4475b8de61dca338c75b0ce20c7a372c5831172297a371c6e30dca45c412391468dcb095437246e3a32244e412491628db31e5cb9b43f58be607c49d642bf836e0fd415f424384861b621f3c2430dc502be12180ae8037090c00d430f84860c3a08dc2430235078e12181e28773090c1f3431b84860c6a08fc243023d0c261218308815b090c1dc4039815a00e21adc24306b50b7612182dc8917122c01c426584ca00e2084c243021101f603e803886cb090c1b247fd84864ef20f4c1e900710f0612183c084cf099c01c40c9848603222d9c2430b651fbe121882285ef090c17b412b825600e2229c24308a51fb612195168923090c24847eb8486483221fc243087d1f461218aec8f8f090c3e843d584860f52349c2430d251f161218a6a8f7b090c45f47ad848653fa318c631007110ae121842a8f47090ca7a43db87b600e23d0c243132d0f0e1e180388f2f090cb5f47818486573a3bfc24329711dee121955a8e9b090c3a6477584865b323b3c24319e50c1e18380388ebb090c8f54753848623aa3a7c2432b911d2e121950c8e8f090ca4a474584863dea3a0c2432725102612184088e67090c44f42d184860b42398c24323a909ce139803884c7098c01c426984d200e2137c26f007102a6054803884bf097c01c4237846e00e2392c243243d08e612182388dcf090c373423f848608fa11ec24304791b7e36f803882c7090c0b1471f83b2074c082836d055d04c628584430bb614e418c84c71146229c63a88c1026215220a9c0ab02a505d60ba80268e33000438c8247048a38ea38cce63049638e236cc2f90db11c4e5db83a917d91bde6fd83a91b1d07ae0b8816d03d50b5616a82b884d701f4910826a8deb1d2c5da46f1955e2dcc0398bac84d725aca42426184d60982376d17d0ef64692372c24f22491b6e37286db22e91b9612382552291008601086e5049e4fd45c291528dcb44bc890877b22551b8e182866329ea056236dc24f225502beb7680ae8db317cc0ca896b241a198c99946cb8322579218ac31520e23ff4129903c821b2334662401380260432362c0132901131600984c484cf004c133412b802604aa1e6c01307990236009808c828b004c0a241df8026077a0a9c01302a51b0e00987468d7b004ca41469380261eb2343c013106119160098a088c83004cb44463b802623a231cc0130e8118d600989f289eb004c27a463180261d12315c0130e9d188e00993748c23004c743460f80265cb2302c01312ad180600989588bfb004c3764173802605ca2fdc0132dc117e6009958a8bc3004cb26446b802611aa2ddc013127d162600996408afb004c9ab457b80264e52093c013024d156e00991d28a8f004c44e4529802633b2288c0130de9140e009892089df004c8e544eb802649e207dc01301f51346009927e899b004c97244c980264a62260c013124512b600991cc8913004c31d40278026009a239c4b111a6110c364937a889f091cac24021a2ea00848ae444b8896437412591488897095c12790ac887b0e2c15c443b848e3b621fec07d19c50c6e1b293d6861f07dc1b283e085b701f416d803880bb004c2bb805d248e479401342bf814e02ac00993752371089e2ba8790834307c421a830f002610d43af81a10636214474341a1844e10d41fd88910ebe495403e83c1249a0f7401c85fd03420ea444c822d0dfa569404587070e12489427f83fd057e56c476043fd957e2db45e9846317c10afe06290271d8240c48178f5f0696120c4a9422780fa10d41fd88910782493401c82270342226437e82bf192634cc5908c350af62ee2113c75f044e1c0418d42bf80fa00e43d7924d005a0ea4448843507f61d7c3ec87a70f4a49549b6807d07820f7401c82270bfa06842ec88990f6a5c5438386e70c82489453983fd08761a0c0fa8017077e03ac15f82a1155e24ac58042bf87ba10d43af925526da089c0d0807d00720f0444c8707244a1f643d397150dce29cc21d93650b02176415f844f1859089e0098851044d0afe21a83fb0ebe49549b6807d07820f7401c81a101162264383847b0c8207d400b83bf01d610f415f94c31ae110f62ec846300e634ac6c18611176110ee5f98adb1916118c64643fd802623a40fb847b137a24e44ec89c107fa264a0d0c3fb083e01f401c85fd26ce06841e3d5cb17d506861e383a91a5e323c0d08d74878f))))) (q (q (q (ReplayFast.packedGroup 6 0xa2603e815f038a4edc05081bf0c32524c8fd878b288e4dac28482a1047a01ec07087c916761cb48d683a905d22c5203dc0e10f9201ec59d86c9166101ee07087c900f62ad45a180750a4501ee34485390d922afc5a58ad700ea01ec089876f0ad108f629c80e115522b7c5718ae11582110c2ed8113047a1afc36487c915d508f623284b102df226c3b88288814307140af807d01c2179c9b5816f014208f438480f6877b0ef4aa08b79195e01445fc43bd96fa2ff40288cb6847b3bdc9d9416fa47e15bc0e291fb0bce057c17d876d00fa0384aeb823d27660bf4b2d85cf02de08fcaea88f4847b078cae040a1900225b42f2815f01c2028c1de823d0f7e02848ef45f7968a45ec3bb918085d71d343bf82eb047108f6358823c8bbb00740078cca8b232e548b145878b0e093c12590d88b0f42a412b9146803717cc00d87cc87ff0ffc80345659d82092c75e4549838a10d21dec07d077a1ef22a1c4ad032914de2d293de89fb1e742f988390f95139e0ca803f0e9d0b069e485cb0de62cd427f82c10289067e258850d07d202e42ac819f267e159449844c7882600b21cbc7ed26a90a3631b882a83db07b4146403999d200e2184c397061111be289846e808f144c02344ab81663062249c7e9171511260ae8638888b52dc47a43e785f60f9a08dc11b00f90f561ea807c886704a431a433383aa207a083c5ed020d0cb61998656847b08f403e431d83b21c8c24442898bee0a220f9c18b03e5096e0f8825a825702a40954145828a1af2165c50f08860c640658885098d0b2605c81a995fa5a3a0b4c2a1156a110c559413b95f62d2405c8ad48263170449a409f8c4a074c31986e711d901b60df806d004a03ac0dc85e723f6182c3068c6b0ae2142424b80b1013e04c4150813b03521f940b441a980e20d54500416982be13f45f3413b837247ec09882a1013e057c012803f0bce182c2b884970ffa4f4463581bf00da2f343f2813a8263027c0dc85e70c1615c40af8025007e125c3fe81bf00da4f44098816908661f9459d41698fca179c0dc8c6b27a2057c09d84fd17a504ee0dc85e70c1615c424b80b10c1a14242c0802501d64f441ed971f1a920adca1092f101a904c604f81b90bce182c2b8815f004a00fc24b87fd01624f4463581a927e206fc03680eb026205a42a488bd258a2b0c3f2813b07b62f820b4c5390fca179c0dc8c6b27e2057c1ed971f17ba37742738d528263027c0af81bf00da04c43f284fd168504c604f81b90bce182c2b88497016200949f881bf00da03ac2a488bd258a2b0c21987e51695027e0af8025007e06e42f3860b0ae2125c3fe80b127a231ac0d4860d0a1216049f891fb037e01b407591d701c2027c16482cb02d22d0455e8b4912be258c221813114ca20f4ba7938f0e3623da0b4c16917b601c424980d308264bda165c15f27a2179c0dc91d7037e01b49f882c909fa3752164c1b923f6179c635860b0ae2125c058809f0352183428485810ade009407580e107ae0b246e18b391b9212c4165880b2c550b2e45286910996509c35f872b0f7614da164c2c916822a2c5a442c982d22f6c24983a7275235fa0b4c549117a4b145618bdf027701c45a7409f85422f946e6873715ee37aa036c5e70372475c9e885fd00da367409d809f1b7904ee0af8da7251e25b48fd8bc51b5e267c6da409f813e47ec6da409f8bce06e48eb815f00da369c2ef93d11b3a0cb401280eb0a92110c46188a9098e4fc46d7406d804a03ac25585fd0b2231f445e853927a2057c0368d952caa526cb8f8da1177a1c9c69b406da7a217f425585910e5a01b404f954108864f440af8025007e17f425585910a86116c0dc80e12caa526c22481a90f6e3caa04fd6551b2d01b601280eb0b2231f43488917118a201445e885d0e5a17742c3853927a206e42f3815f0a1e2c6c258938f147e28ec51e9379088a027ca4d971f024e1b046b08bbb1a6a0f743cd834f022e1d6418e94a913c604ec33882cb059205a40364591837247ec01280eb27a2057c39b8d992caa526cb8f85911b562f0469d8b8f00e20d3c08b95c7116112ae25581b902be13f48fd8db6895717f49e8815f0b0e18fc2198da92caa526c2ed84431b6212ac5e3463f89fa367a2fec15f0bfa13f459745fd8bce06e48eb8b2d27a22c8c2fe91fb054117f60af8b251636595459345e381fe1b12224cd9700e22efa1ddc9d11db50cde1dd8449066e18fa2cfc8271d4514c600085018a02091c1278e668a03398c1248e8c85273ba41498ee11e760a661028ef285270a641498eea866f0cdc5e244df8116031460a881d1d35117e4d6950a851718dc3aa830080cf019c013415fa572168c0af423581c222620afcce913d600149f081b92572165c2cf85710ada15ac2f1896f0a6208d407080a7015606140be864b02be117c47a828b0dba137c0ea84c888bf25ac40b428b81c208d4298896f0bc627ac95c856d0ae2167c2cb93e10372029c0558185000a192c0af817d0ad623d426993d709be1c54145965501890a2e28087a90faa103c145415f800a022c30e86290c5a20dc392845f0bfa03140af8067004e208c162415f8cf6057a421cc8b195a0e9c64a483f999220d65c18c0300a232f2418cf23049e3bfa40ecb9116b1027604e881d214a095c89a481d8496093c863440f903a) (ReplayFast.packedGroup 6 0xad4589427b855625ac28081d30fa6090c0e987d3079a09ec13b8e4084f701f42b985750aee15ac1bc827b1c360aa4ab843cd83a600ec2a080590607029401342a988220884644424384f63862119c29103ca15ac2b984a509520aac0f8823304861c14298424383e2381c17d8e79043e03cc2bb91cf00fa105c5ba42338002091c0f2856b0ae61294254866303a609cc11941f38b9216f40ca41e583ca07cc14880011cd207c4748824704e603e40e985730ad6090c0f281f30522000473481d30fa609ec70f41e58522000402081f1030211e42e485730b7a15ac90b82690952334c057819506060544016824f03c907ce148800108f207cc73282a903e225ac29842a99c4625e435488ff0c9a07c4731827324a2399a0f9c1f103e61d0c0f881d30a7615cc2b582a10552129474287d3019e3862154c53b05420a44158800103e2074c2b9856b04e603e413d82331c321f4c25441f38522000412381f285230604b1441f383a609cc13180f905220aa424f81f306d30164a69870e83e715cc2ba81f30d065412154c5c50a7e15cc2b584a3055217e2148c5730ad6090e25484a504671bfc34b950483cb3a4c74c81bb1c4e1ed43fd41818a5e17142de896b09c104f65748b81198a040460041099bd2110c6ea40f7827a03dc214842512d601f4084856b0b7a172491f84e70521042603e8233027a03dc2148425083e25ac1b4803f03020644ae987f30e0e079432e86e70dfa1c24253865b26d600b403e97130576090c2b281090f6a174a0f2c13d03ca03da1b4c13d01ee0da40f2c41f03c90da609e80f70852109420f93e7286e04f407b807d03c617743ba841f12d60f34128c65b09e908ce09e807d06d20e5a07bc233030a01f49f380f682db0eec128816c84674f9c11943cb83de3572169ccc70752323a119c96b00fa0b4c2ee8189027a10840c583cb0876078c1af95e1046510ee94e87cb0f3e0f361af823287970b4c0be818b00fa062438c87f3027a196c67d86e686cb07c447e42d383e201f44b588fc82db10ec76d413d83e24f9c09e81c50bce3d3a09ec96b00fa04f40f1816d03e20b140c295a92b560f2a09ec07d0fda05b40f885f3253a1f2c3cf844912d60b1409e82b9030a00fc0828435085e020c3838709065e00b463b810905a6090c2b2847b090632aa0efc779229505b603e865b03be05b43ba81f38a7e2d420b6c1df00fa07c432d816d0f7e0d9421a877503e61cf426041df82da01f43ba81de86cb05b437e836508464ca21b2c6fd02da0d9415181de86cb01f4182803f03e205b49f387bf0be61c24a4c936f05230a44016416d8cb607c403e81e30dce1ac4356816d030a00fc0c8937723ae1244a4c416d8cb601f437383652bae1ab4357896b0a7607c40d78ceb02da05c421783fb077d0d96355863300fa0d941e644918ad615d401680010f2a091c125870712d638e223ec3a9162511ce37385ed0fe5090e121906e88a7117c4d68ad6889720c478e43f39df23bc41278eea87c73d34797824f1e0d0f5e241847d23090c5e8dd83170c450ef6327813b1edd0426817906d0496400a072c2f501ca04221cad003210a095c83640678aee15cc2a080668723161c3b041b39efa06cc12b839087273b641278ee687230e547be430f8006421a174c89900f90aee81b824b20150a46000824b1c510a2632f80450e49090e818824b12d6401211ec743049e072a11ac23500f907468a691ab04964382012c127004905ee22987ef0fb61d142ba817a82d31d341c982ea81433e4c1278257216501ee03e80e102be071403d842f086a179c91f936b0e161c240508169013a1df404ac44b012905a627383910b6502860e280e100f610d49b5870b24260b4a03dc0a1038a47ec9db815f01c206fc30c85e729264dac3c5807b02d207443858709047a03143e4883508be01cc3448eb083a301f414481d1057601cc3448f150e0a111c16741d180fa20d412187c9141a1afc38284e703a10a26284807d07ae0a24291807300e257c41488b7b0e5a11ca144c70500fa1ebc1b2835f0d7e07dc9f3896b11b20746a598777077905a603d81c523f61e2c9b594930c3206fc0508343276e057c03e80e103a21ebc11e843107ba0a24291870506ca0ba41d4816907e603140fb896b0b3e23644a942e99e5e1ddc79a428980fa57c439680c509f60ac47d2423d8e12031429184fb2be21cb47e287b71fad07460e2936b247e15bc0e8841f25fd07460e293b723f606fca49807b01c210c4050944703a24a741f98cad17a631342a88d4883a303840e2843107ba01ec91f856f2926179c30c81bf01420d0c9db815f00fa05a4a1f95bb0b6632b418785ef1a9105a66148bad1ade322c6b8806f03a101ee0e2936b0a1247ec9db9493288e1e2c30c81bf0142057c03e80e1054208f403d86bf0e121c140b48289257e2cea144c0e100fa057c0e291fb276e028430c94930f164dac28481bf288e0a8411e807b0d7e1c2438281690df648fc2b782e92b76124458a80c507520f8a0b4c2a1288e1a240b48f510e5a0a220b4c2a100ea304455a8169096211942ed889a85134d1c79f8f2f1e2a55fc12882431dc901ee03e815f038a4edc8fd80a1037e1864a49944726d61424150823d0f1603849a387c900f60a242b48abf2afe01d47a045698d121cb429180750d39)) (q (ReplayFast.packedGroup 6 0x12e35b86ab11e90116628893d2d5d00ce5e980731705008e3af85a101c25954a4d85e72e5e4e5c8eb92e300660064316802308ee0114381870b15e21f7c9b287f9064e04b2022c1d703a6008c00c875f11ea061497382a30ff20d8c0964033808a168492693972e5e00cc30297190e92101427a404581c21ea4b4280448093022c0628c15103a3aa2022c75f1aae1bbc37584eb051a1344b8c403386c613ba017cad70fca2b52015c02f00560114558402b806600bc0159731157500ae01587e7157d00ce017802b157e2af40198ab1037e1f8c55d40459266180201ac1f12e6e100406480a9062d00be017807d156200d42f38aa702be59549718ab5156e12ac5598ac3018e22dc0b38833155e3dfc0244035805e01f4558802b081500be01782ad155100be01a80451562012c926802e809701145588aa700961074213804d155e1fbca46404d957600ac55f8f490c91012e0228ab100562afc01683a9155e05c43d495b507ee336c1cf404580562afc0f883ab005a00ac55f83ab154e07c4b2a815f0fca12ac0628ab5157a1b249cb87091f8100d6553802b157e00d455783ef045a0ea40228ab103e21f9c8b191231cc62aec2f38168808b00ac55f8aaf075213e40158abf155e0ea411680e100f6448c1e08abc806b00d40228ab0809348f455640459e9200be55e802b157e1f8c01740358f522a9c0158abf03e20eac019876d005a2bc49cb92f50ffe3e6a019c02b035900be03d8aba805724cc2c440018a76001c47c85c70b8a15d42de8045008209a400096ef1996502c2704001805e06240158035005e09a490b804103a6171c2ba8185009200cc127800104ba025c66d8067026a1f82019c02f030a485c0228033005614ec00388f91d2639fc74a8e0b1c4e12040998bcc809300cc015853b000e23e47418e0701e63a242408bcc805f09a4022804d031e0c14177804b009200bc001404d83e207ca019c033008b171c420403380660bbc0f8853b000e23e401982f10e86171c022857504d2093c0008cdb005e0e2c3f04045806614ec00388f905de0bc40e5403380560114019804b8b92171c0c7950107410116134802f000201140c783050092093c0c781ce809315d42b5802b242e1e4c2e385bd0f9e00bc0008e7503763a3474c83790f6a364a022c02b0067484c17a402f84d201040e9825d012e16e43bd861f0f46019a015c53b000e23e4020896b04d207c4909872505f20b8c30f802b0476000411e85bd03e2172417c81950b8e15d40a080070b7a07c42e4826905f206540e680410e4a187c171802b0476000490b896b0a7623e40198e931c4e39d474a8e1d1c160374017403384d20104392861f03e20b8c015823b00020be490992170a76001c47c824f0e863a447368e251d12386406e8e83045e00bc097808b1c0d00be21b8033005e185c445402b8b92171c66c83a0800f001c42c802a806335041a78bc6805714ec0038ce90091001e2e485c703e200ac17c830505de011403e804b012201340b080311cc6397cba9826300020e841bc8d6d19260ecc1a2800710e500c60f8802b05f20c1417780450096024402681610d7e17242de80af019e088410f8207022a19fc33d94e500623832067c091008a01f401582ef060a0be40f885c90b8e14ec2ba80cf04c6184c00083a12a2a322474883791ced033e0f8802b05f20c1417780450096024402681e502c102be0c081f100560be418282ef008a012c048804d02c201f41318001015e079465040af80fa088410f81e51b5202bc0678e6f1ce63814261849f1ce102be74180af1c0e130c24f8e8483cb10440e7c1851c65058673c8e611d0239ac3dd80cf04c60002067c07d0b92171c1158379074235b41598c9281230114015830503e2171c2de82730f9d0136025804500fa00ac177830505f207c429d85750aee013419e8091000205847468e991cce39fc20886132a2a088410f8e9529c2382a048c02b05f20bbc02683110096011418281f1019e02441398e7e819f39a47318e5f06f2001ca6c409180560bbc0f8804d008a02441398e8c815f3a4429d85750ad61e4c0578e8881230c4404882731ce902be1109514812310441bc800724850136025804501f201f401582ef060a0be40f881d30b92171c29d804d00020e841398e8d1d32399c73f8e7508220de41548b9b1ada349474a869906265414a75867e809b012c022807d00560bbc17c81f102c23a347338e7f1cea1044048804d1c8902462b9856b29f6538c254404b84d201160f8818100960114b148530808b00ac02281810ae615ac90b84a9020a02ba025c2890057079433187eb019e07c4119807d03ca0bec2bb804b239e033c17881f10b92171c148921300020e847308e231cbe380c25c837917562dcc1a282430055012e025827303ca198c3d1404b83ca198c3d1804b05220002025c1f103ca033c119803b05e2074c2a081cf24261f4c7118e651cbe399c70980dd006610dc1bc80912dfa211c3fa804b0605090e0038814846709a473140cf83ca0bec17881f103a617242e38233052200041d087d312d609ec24f824303e20004155850100fa0bec1788181079a0de47378e751c2a39c473584c3019e104459243cd83e20004155850100fa171c2e482f107420bec0c083cd082239ec73e8e171cfe130c58b43cd9912) (q (ReplayFast.packedGroup 6 0x26c340409583e2060400a809329be06cc1d8829b052a095c875400d83e2050407380950f9201ec01682a901420054006801d003e024c04c87770f6a06cc6648b57016602dc6348df30522021c6ea807304850aa60f880e70f9202540a0802d055202843bb87b515463324184831505d6095c102824b21d50bae0f88cc9005a0d2412782eb21390d2666482eb211d0c560f8891f00b207040a942eb83e223d410782ea814307c4050430983e2090c47a8095044a0bae04d809c855307c407388f51996089e01f809b0589039e07382a8832307c41628185087a10ba0a0c141044e064438b42d59b762cbc28e8d9e8573170c2e4817105d5089e113813382661e3a0a0c2b9044e050215cc1f1032223d4154c4090e1d09760f88314832304cc1138190847f07c444c422786d60012066c25d019a0e5210ec32107160b7c317823e832307c422388f504a606441548314832307c422388f50d2a1a6c04b869304a606fc09987830d9e122435d8ceb062906360b1818b062904ce22382c50d02087415c81330e9a1eb40c681910d960c24113413383e204ca10ec1f1058a1d8c3c8856b0322061416a82eb1131037606e8f21043a27c476e421d843a0eda19eca2925b628aa186c4d700861d3a128c0030779077e31d80f680b707c41a997130de61d7c1288023289200b40ef830d00961c0c38083870c4a0754008834919d2486c38f805b2d3a0cf4206839b0746271219ec1d5067a037c4e44387ae2609440ef86ef16de1acc2758b6f0b821d7c27a83872e265124186804b0e0219443338ce9268d0c360e980f909e9077e011802d06a65c4c379875f04a22dbc3d285c70b822e24a2482eb061a0d1427a850309a2198c1a485ab0ca200140ef86e3064e10343da8dbb1b6e20745e38d41194217548f3435384a201f40f883d506890c3612881d303e20d12128c25103e201f45b787a52e26008c37e86f9151a1bcc37d83c1003207540e981d728d60c345238a5114860d4c4e2430d805a08cc20a840684a32dbc2e385c11712008ca249713061a07c401686fd0de61bec175825103a60e4c0e3818284a351245c4830d00462dbc0f8802d0b8e170417597130df61bcc37e86f904a2093427a865f03be060a186c30d2e250f3636e84f487831bbc318430d8dfa0c321a2d71328921d1c47a834500090e4e50f83a914b10d161b5842f030a0a8c2a3433d867a3ce48d7848123650cf619e8f37090646c219ec47f08d10ca680e8255201d0c9e194832681cb1fac08283e70c420392010c8f50fd6111c3318020827f091c784402180420ca409f844f0dd90c9e9fa832722f10ca69fa8255048e453a193c24f225d03d607a87ea84f70c9c194824704f50ca67d28f9f0a8a3d5a193cf911f2e15147aa42e5981601bc60641eb85ca01f4b2c8195047618bc0f5428b851636ea10dc4f71b490376790821b01b90c5e37080f686275b6c0ac430ba2ae456c2408f0c85e30ca43f48b86856707c4a3042ad812e058a154c0970e661e0467542998e621d3467541bf83a6075c47a418986020c2c16f40df837e062201ac7af165600d43478b250bb22c0c4a485530a0600ac08b829901be2c8a14cc9490a0600ac581804f15b9037e4a4850300561d7c59286510b4a1a843cb92550e721d248ec8b2706862d44286864515b201a4236403589f21ebc06f80351a15037e3d782a901be0a62154cb2b12922b240e480090899037e15484f8806b2c0c4a482a9162600d46ab83b501bd0aa61d48ce885332c4cba4868e81bf30540628add29d65bda02ec05d01be4b1a148c6c5272101763d48401258e0174a9841a7834e018428b8ae682d307c40b441e783ce3642145c00918850a2690987c884f73f147dd85451eb1074602087fc830307440c0824f04ae42c2066c3ff04ae422c80e907f019a3dba030cca900c2328a12ecebd1d92095c7684243933a0e4c12b824b1e1108f66d080b5187108d66ca850f1b2d08ce206802c845f13ac3c7422b831610aa108c8110752310c6de80091b7507ce2678d5e83cb15bc2bc84a52695077e0e3812d08fa2cba0e3c3a507562c846c385151b210336066847f09d2080c0e341cf83b20a2a0e5c3a5075628da0ddc5a5037506fe0df911704063cea0dfc21d053106ee3c695af09d506b677c82051e99063eb76808b0b4a496c91784a28313435c84b82111dc106062cd81d082d3057c016416183e2131a0a0c70b0f1d04ce40d82c4825b5bc408ac51d28f9038676f81891d79037610782251dad033e84e90dd04223b9a057c0232936103a03dc00100f60be40af81d3008201f407087ed0bce07142a1407b819201f401180e100f602bc0678037059e526c22c8260815f02bc00040cf82be032403e80e10e9e23d2057c0c900fa038421480e71131000635a8001015d024609d81b280030374048861f019e03242118235293601040488663257e0374000842323f6032407081bf00fa008c2f3923f08b215b40af94990ffa1d04369807b02760984291867481e717dc063824f03be19aa06ec0e10a91033e704823b00f9032607b81c509b24daa048c15f01ee595403d8e09037e01f401180e1027603143d680910365031e063918b0eee4622063c77d0ef246d2057c1c50aad02463f5807c808b0114378406781c2317a025c04b088901368af841522fd) (ReplayFast.packedGroup 6 0x2f5c83f908d00a6415a072c10d02f6485c02081a107ea01f442c921307aa07cc967973901ca57dc97d85a7010e1fb42f891c504a107ce1ea921300fa216490b804103a607cc1cb96ed190217c48e2868704a107ce1ea9213242e07c4016807d018e04f4433830f044a09f20bdc1a102f504fe0f9813f1e2d07ce12782551df9043603e87ad03e208ec21a842d07ea006c03e88f5005a04341ea809183e200b40db81c100fa0fec0f987e307521c4c58f80911866163c080940d1afd07ce0f9824700120d3c5b642478e262d5c634858f020250346f4423b83e201f412382fb0e9608ec1ae424783e20b6a11dc1f1084206fc03e800b0e9602ba10ec8892dbd07966348b6d06ae300a0cec1f103a61fbc01686f509ea163c32c8663018e2c7c61980b302020b846bf40919a62002460b40218c4e191200dc1f1005a079403e80210036024421f874b242e484c0638429083e06720f2c1f10036008403e828909f20f5437b40218122006c10e8020821b0794127824722b900860f8807d07c21d2c01083d50fa204346ad421d83e2006c0e9858900fa0bec1b5874b064e111c01687b50db61ddc6fd401b83e2024403e801b034223d4214841f00160e4417e866f28c21dd430041a18f5a01f200dc09100fa006c3d681f1043a068421742279aba0ea4697401b83e201f4048801b113208760f888f500fa108c0db866f0721006e0f8807d0016006c0f5c7330efe08ec15c813a82f707c4174409187f607c41af8e8b085e07ac04881f100fa1d2c42c828903161fac223861d03e201f49f492d70e06172c27087ed072e07e401684a705a60b9422583f3041e0f8a048c1f103d60d7c7458c6d00fa1eb404e802d00b617849f49351078e0b4c380817b06ae02420f5c1f1126d079689082552269077e38e8f62838f07c483641b383e2136447a41a983b20c020c8d2910765018e23a857f00c61a0a0bdc0bd2db603720b7c1f107ba0e64336401f80f6007a017c3e90591007e00f949b005e008cb2a85e725c601b40af817b0fca114c0c8402f8046595401786bf003e179c971949b005601b40af8949164a2cb45938ac916461654089816f0542165c98584f507ba071a017c01f0bce4b8ca4d802b00da057cb2a8023005e2c945938ac91646026c0d483ef07e22c4c91e8b02805f008c00f815f11ca008c00f806d005e008cb2a801f0bce4b8ca4d806d02be06cc5a5949b0056179c971801f02be01b4b2a8023009206cc59d840d038f026c0d441b38fca05ea00fc1f10bce007c9d6416f8a1612c423285390bb6110c0b7401f865a01b400f41af83e21644878413b835e575a024c13b03e201ecb2a806d2936179c9718048827707c42f392e3295a526c036965502be04ec3f2808b018a114c0c88ea90066069e038806f195904ee2f392e3293601b4b2a802303e2031409d808b04c23aa20bdc13b00562ce45a08ad502f62d220c8c02b16862b5c5a58b3b02f70fa40d4409983e213e42f3806d02f6008cb2a93ad018a02620bdc1f109f201b40bd9655018a30547e0409981323f020c6c4d700861ff20c4c44704c5061e01d94ed0c3a1c920bdc1f100f600b2093c1f10db103ce0f887a902f5007e0f882790dc2206436a85f30f3a06f43e586fd0dde18ac0f886f30f3a007c0e984bd0e3233ac1b24061834e0184570851d196102be0f884f50c42187402d865f0cc6196433287c9064e1c3c37980af00f610b4218802d05f206dc0c586db0f6a1554079877708a609ec6fc40af83e213d432f86590e1e1bcc38b8663064e1f24371805b024e057c29981d1004a02bc04d813783e212dc7cd412783e200b411986db0f6a147a06dc7a50f3a1fbc04f81df0c7607c43f7879d013e13d432f865306b6196c2e0805b0fda036c012949b25c65954a64840f05ba1ddc09d8f9b1f1a09147bc40db83e21fbc04f84f50cbe1774329865b00b600b434782b1294a10344d980db0df657443ef866d024e062206dc1f103061c5437984f6813f07c402d80190c4a074c04f815f06b2137426c802d030604dc06d88510df24d540f287de826f071c1c940db803221449aa80da81e707c409b80c509ea077c39488f4818f07c407980c70efa093c335413d83e20aac03e813d030e09ac25983170be61ef444c413d95d233140db81c1027a30045c08cb30166163c170418783e2331466485d915d20aac03e802d07523244ab38cc10b06061c65982e1016202cc2f58c00830f05c44eb85f1057e300405987f10a3a1454655846b197506060498824828307c483740cd83e20d72061c6b92bae1b2c162400b83e2002c47a809704a60632005c00b000902860f885e711ea094c156409b982a026622987e5027502560f88454803b19cc17b81870eb9003e11c823b003a5b52006ca891ba5002e0f88095012e002c129800d0f8e1d3a006c1f10016094c04a803f06020b140f88097001e087414c8430801707c404a8097001a05043858cdb0f5a33643a687312afa33c40c8842926e602640058043006e0b44061802d03e2033204cc1f1083e10a4ae992230be207aa04ac1f111ea026404a809b02b902660f8822711e902560f8800d11ea1c2c38087c900f600b405087b5012a332c04c81810c464a8a0c0c1f101ce06ccadf845281cf064c25a80c4813307c400688f50e0201ec0168095004e)))) (q (q (ReplayFast.packedGroup 6 0x1f6000807d065a367c3d48049059e28f43f18d9d0a064f240e484de80fb000451e8589000230dc5918d610b5a47cc46d8049059e28f46cf87e31b3a154c02d85031b3210140e4940f098a137c284807c82cb28f43f185891b3d0126011800100da30dca4d8bbb02be3654b2a8247164608d451e8113096202d40248d9f01470fd43ce8529274901260009655048e01b461b8b23016a057c11a949b177636542588113147a177c16d93a50eca1da405184510c2a228c3d896970c620122051c00129362eec6ce815f1b2a01b461b81132caa091c2588b23016a08d42ef82db274a1dac69a834f0eae15d42f3816502ce17446b082270146014c1ee82c728790b6e0009655048e057c6ca806d186e526c5dd87990f5216d430a42d381f2199a07dc7e31b3d02ee0a1897f03ca02ec07d42d1859e13e40b082d305b65d2416842db8fd21f9c16d8d791baa0e9402d84031a920b746748dc485bb0004536850317a6045c59d858510850b4e16787e904661f9c27c82d305b635e46ea8c4d14da0e9428181670aa62f4c6e7811327aa142467482c11b8a143412342db87b60e9451182951aed0b4e16787e7065a313416787e90fce1ea41968dd515e24f243af86e9048e5ab459d42d1865a1eca167c00105a2366c16787b285a30b446ba82d32e923122169c001166e366c1688d75247a351c1f280b3271a20bc19c8d570dd24efc65442d18002366c167813b1ba50b3e5338588857702a418142898fca312c3f380231891091e0008d970512372c12387e51b910a265308588848f091c0118dc6848f00046cb87e71b96298414a41c1a9a2200ca688c7280630004018418383060704241816d0079078e0f1865b08e6570210dc3a302ff000410d851b02fd08fe6ab81f18ca2051637786eb09d504ee1d384f88203040464389bd0b1104060008101190631fc01187e519090406000868c81ef526c0af8bdc81e7044c96940c984fa05848aa40c38002101203ec7490e72144457885cb0289018e3af80630c8901ee44a854a800717042e7810c800301ec001800100fa0fdc20491c68003032400080f300fa04e4214823e8003030c000800307ee0982061c00100fa03dc06180970e620402061c07d01e6032400082bb0e9a03dc0f88cd9027616f42f680c2827703cc064800100060aec211817100fa04ec14440f7800212cc00140c9819203dc09dc0030be2091a080d51f030a000c0b8810101e6505c0f8807d058a33643a6813a8577025c03e82530532337a123c07d07ee091a0e2cdfb09b631a2079c2bb038a000c130807d038a000c15d82cf031603ca0e2c1c5059f01f43f5861f07fa0b3c16882bb2a3d0b4620f82e3008a01ec00142cf80fa0afe4b580cc857701ec1fb800283e33d24001403d83e200f2119c1f1046506fe0f881be809707c402542ad83e20eea0b6c1f102d9094e0f88252809b07c4026415383e2054a154c1f10a610a9e0f89244852b07c427e429383e2148a140c1f105010a460f882ce851307c4273413183e204c213ec1f108cd09ee0f883ec84e307c41dc426d83e2517a009c1f10025041e0f8810684d707c4245426183e2578212dc1f108b9095e0f887c4830707c40c1425183e20dd2127c1f10e5d092e0f882a6848f07c43b3424383e259ea11dc1f12a11089e0f8864283e707c42be41e583e2557a0e0c1f1296506de0f89478834307c48f7419d83e23eea0cac1f11e55063e0f8916482f707c4835413d83e23ff209cc1f111e9047e0f88e62823707c4742410d83e20652080c1f1073d039e0f8916881cb07c48b340c783e2405204fc1f1207902760f88ec8812307c4787405383e20e82022c1f1073100b60f8913c803707c4780401183e23aa2001c00312d6000c008801b005a01f407b92a106ca108404f83cc805b07c400d801100fa00b400180f709a6137438c81b32542337c21688bb038206147938ceb05460b1415786dd0e420c7419a87d5077e1c5400b84d126aa1a5c048816d05ca0b4a00dc07d0ea6000a008c00300fa1d4c0f8800301ee4a8402280110c02006c016807d09a6136405386fd01ce57742298f5b04963d7a008c01903aa0044428898f13b21bf4383808312ce0374037841f052501160f8809d003600b4001807d07521f8c2788045003207540088851138225dc5038a330e0e0d2c1b5808304e101160f8801b09e200b43da807d0752000c07b92a1018e107c02985f10dba1b5c38486fd0e0e0aec26687d90156173c390825b079e03fc9bb818f277201142b2409d83e2006c016800301ee4a8403e82d3013a0ea40f88a2f005a000c07b92a100fa13c411380c7083e014c1e381ef04da2c72063c3cd01ed02760f8807d000603dc950802d05a6006c6c88a9f09e235741e684f1000603dc950807d083e08b402983c70696409a029c1f100fa04140a9811b023d006e21484230006061415182c50cb61bf435e400383e201f400d83f5021a06840018423018e0d140f8807d005a10a404e81b70382014c1d487e30dea30cc58f813d020201bc1cb824280a707c401681b703820aac03e81e5001204f40298712818f043400181a107ea006c0f8802d242e06dc0e0842908460aac03e921307aa031c09e871300a60ea40ce405396ae31a4037821d0271000e0d0807d02f6039417182fb05f221640f8802d0006) (q (ReplayFast.packedGroup 6 0x1a9c0c841458a22141a09ec3a106e504ee15f836480570474015412f8902063a089c14b04dd012609e8217028101060208097057204342f88cca807b129c01e803e806b0a241d4824280574d840ba401f803e0cb4015401f803e13e40158049068200d2024c02b06d6162201ac02b128a00d414a83bc806b0c7400f87e9163900ae01a829f078e00ac01a829f004604ec3f38b1c80570f543af827b02e22a3c0a2802b025e012408983cf2aa60722015c1b90055044e01a829f0fce1f941de875f004604ec58e895b09f2558411f8a8f0b760eac67484d1268e0f041694035803e0e4c011811300920c541b5829f006a48f4281831d0056157c674411386d60a7c18b81130a120a8419a80230636143416082f685431f8c187411382260a84187c01f06350a861de87e3053d044e18883270aba012418a923d063a059c2a982a100460c6c015811327aa0f74187431180460c42024c351003e0124188c311006a0a7a1a8c01f053e0d441e6840104f600941874049875e5cc414f8049064e1f9c58643af80920c9c1e3829e86a31f9c14fc01f16aa0e4c2a982a10baa0174015829f1622259c5758021007e5a6c1d7850905822d2a187c05b07250a7e024830f003e2bac1eb83bd037200ac0e4835106c6224c14f8b4c83730f5c02e83bc80934bf40dc804907250f5e3b683d5803e0e4a1e6c13b16390f1e3f283bc878b4b8401f43bd803e0ef201cc59d25de123c01c43bd877a0f6c1c943bd872613e419a83a5065a2c7a0c8c6470f76064436643bb87ae461a1dcc31700e20ab20e6c995032d008635086510ebe16942b181f10e9200840dd40a38116073465380a2876f4e7401f400180021d4214ec0010539026e000809a82df00040b742d580020b52145c001051508f6000823c825b00040964035800200d2108c00104210ece00084de866f000419b439d80020e721d8c00110450e86000881c86570004195439b80020e6a1c0c00107010e7e00089cc873300044d94397800234421cac001199d0e4e000868e87230004602438d800212521c5c0010cd90e1e000888e86eb0004a4e4371800229621b5c00112910d7e00089c486bb000452a435b800229420e4c00103910d5e000897a86a700046a0434f8002282a1a5c0011b410d260008c38868b0004521433580022cb2193c00116050c760008b1286370004595431780022c9218ac00115910c3e0008b2e861300046d74307800236aa181c001177d0c060008d6485fb000461d42f780022c9a175c0011a710ba60008dac85cb00045e042dd800236ca16dc00114950b460008db0859f00046dd42c7800236da162c0011b790ade0008da8855b00045de42a980022f12144c001178d095e0008bc2848f00045ba4245800235aa121c001175508d60008d688457000462041f3800230fa0f2c001187907860008c26839f000462141cb80022d820dec00106e1069e0008d3e833300046dc4197800235b20c1c0011a7905b632c86a3091a19e428240e1855a05b407082450035059643b89ce820700040e58392800f14ec00388f88103060c253803e800b05ac0da971b000a00dc04087fc800b06d40b5971b0ef6059400280818be20a9a002c001020e001409c922f036a05acb8d811d0ffa040c04081e502b6279401f85c10be616a418d92e7030505960a5844712d61c5c3a5896b02960aa40208447019a05f4115849903a602ba0a5c0010009045631281d3039d03ee0008125021a0aec0e483610e6903b62c585d7252d02fe8309183026a3ec2056ce9b1ed212047b640a382960b12024c40300b500fe01f804900da0b42024c049134a028c2c48c4c81470124144803e809300fc02482d080bb1c7c2814049acaa091c011815f009200fc00f80b500ba288c6b78d77293612c42878bad0fca044c0518d7880bb007cb2a82470046057c01f805d015a15843f28dc2815b00fcb2a8247016a16c4417880f02be3714a4d850f17a60664656405d800200fc00f9655048e02d42d8882f0672065c024879d037a0c1c37480ec809300fc168815f009200fcb2a8023065a02b4123801f00ba0a24626405d807e02fc3f2805d1b8502fe01f8dc500bb0fa41ec4049807e0b44024802301f5012600f805d017e012401f8115189a59544d681a7071904563f2803e81f7007c0af80bf007e312c6e19655048e2bec1f4850f056e5a4cb0f4049807e0124a4d802307b61a7a05fc401007e090c01282d080fb0fa44fb405d807e0f14168404985a200fe0008049059e00fc0b28d9c807f000451e803f052a367a01fc001017e03ec03e8a3d02d6043401f805d1ac204546ca8ce9014e0ea4116862304ad0456000807d01f64bf469a8049059e28f42818bbb164623cc64a40bf8002012416785ed0be20e046ca8115048e02fc27688db258a0784374944d016e2c8a0f0c00100920b3c2f98d9f0fc61a2c6ce4115800217cc6cf8049059e17043f193c91b3903ee0008a3d01f604546cf85f303e504560008049059e04540f040fb800204546ce8049059e091c07d800100920b3c03e81b51776163c59192a107b636541588227816e0b8208ac00100920b3c03e81b517762c8c51e82951b3e17641138247022a49944738813192a207431e4227800201241678a3d052a367c2ec807d164606d45dd875b058234d4284854f1929) (ReplayFast.packedGroup 6 0xad40108f5d02960a7412f81ed1eb61c041028f6c8017002c01b8001072e007c0ab836102a2003402a805900fe004c0a5811304be00ac1ba855b071600a4b2482f08057000403f805900aa007c99d802905e202cc1308e0f08721f5c22b4029803e13e4014843903da02cc80e87b7039d00a600f80010de61c0c04d812d1ed5004e00f8001056a004c99d80219ec251c4379809a80270dd414b400d82a20d84005800d006e021c03494e300265b6cafb89130b7e02ea009c01f00020e5c15a84f9005629dc04d8153002610347b08f670296030c07e82ba8027000404d801f02fe004a00cc7e303e5004e0008f5d072a33341c6400d806e021c0a88013001700dc000801903b2075c9aa8087029a0d840a881152ace0f3c08385cd12265324000816f06ea026c7b3400180ba00049aa801901190006014801f0aa6017c1b1805d09f200042d286a10a6e093417d800b0042158c13d8103037e5c9c67491d92d3a1c0c774800d00de261c1ab400d83ae0182005c113245e23640fd8926800300a400f805f06c6016c3af803f00e60004089896b00161a6c34a8787011200cc0d481850599002e4b5811311b207eca75871509b20332000c01f005200fc039805f09f2003400081d3053a0b8c48084d1295e540409f8ce88003017400f8029007e01cc006829300be0d8c0058ce90002013c3088080809f2a0c54f8a1b009e263a019c1d529d61912000c00d001633a402f836300b61d7c42d800129d653a43868a350a6900060068553001633a49a38667295e216c3af878d00ba007c014803f00e60a4c02d80790e0614d43618a3515062a5c0008b4e801b007c014803f00e6017c1b1805b09f21e1c3c482fb0ac623640a5825f19d200cc3db800d07461c0c5788ee90b82173c9d9813500c30a1413f4033835a033a014c01f00be0d8c02e805b09f201d404680d100520aac0a581130c220084674803f0066018406c880f11c203743db82931e8e382c76887890e920b9c38181c90346018c09540dd998e03b465a40d180ba017c27c8075011a0d8c080801f0aa60d0c17d896b0c0600fc0198293198e2e0c66185d5143100a602e805f09f201d40468081005102363af808b26aa16940f8867308ad02063af869b0c1e1e1c04485bb009501d613d80748053154c04686eb0dde07c42758033005252bc0058ce8805348bc37d93e7010233a436f8061005102362a9805f06c6016c3af870f0e2a48bc26c808d03f6249c066c53529d228d2046c70f0e2a13643af8a8f04f22bc43d387a5037600cc29a80e10dbe18c4238808c81131be430740298df600a4320407580ea0d7a019c03f003e01740388033143a0e8203cc03f00e60e8c149800c80bf017c02e807901ba034437784ef139e1e3c2b6816104fa1d7c92a803f00b6033408580ff07060224185814b19d203941998a3481cb007c01f853501ca070429540e587760682006c03f0a3a0032066caf10b9e1704086878f0da21d7c92a93130e92033401f808b03920c2c219814b04d207d400b83be81bb01e4277805f02c209f43af925500b613e434d860f0d2a1e14308860509921bac37986f9098a09648b090ef22b204cc3da81c119d22a5203cc05f02c20174066875f24aa00fc27c80190546528403a8099030a3b1a03ac9c1074e276202fc05d019a1d7c92a803f0da213e402f801903aa074c081815d05460d6c1ab82db0e5601d41af94a101b901d6342835f00ea33a41a2851707bd017e02e80cd0ebe4954277856b00be183c3c286110c0a1be4379804b026601e4674887d073604f202fc78f0e92039421980d10dde2bc42e785c109de273c2b880cd00be06140738017077e484c3f582730e1d039e27780e501a21bbc4e7878f0e9210cc0fa405f8356043402f818081cb03443778af109de1e3c3a4873900ba1d7c92a80e503920eca072c5cb0dde15b40b2814481a31e3c3a4822f0dd61912066c27b1aae1bbc3af86eb051a134411740cb874a0eac6c840c181f21b7c09c409d859e0ea411a409980e6007a048ca8f01861f7a016c0ed007d006e04f809d04460502003c14b000d0046299803e800f00b4003801100360a9201ec4a9007d0046008802d803e0a0427c809302be595403687ed018100460038705003e0044073803f003714cc27c40078132032c048844701ce00fc016803d0122001c00d87ed01e9032e42c809081330244223802d003e00440c684d7061a04dc0658168800f024400f811f000e039200dc0d1019a0344048801b01322164048802d01ce00fc12581af03a214944654099888e024200dc09900360244016801f019604dc0c680e5888e0042068c091012e1f1cb1440918272025c129829904b900f629684f8805b007c1408093005a02440c5803d04a6058c09c403d888e216401e4091813a034404f402d803e0a04049809901ca046c0e38249053200b200dc0910492006a0b4c09905220924b14801a80230af401e816909f206540af96550a6601b43f6803f2992096c0088275047a0e4422180b5060d05a606582bd007a05a43f684f92caa14cca4d806d007e0cc4a6480710772067422182e4825f02740a0848102f5039e048812f01cd08ce11981611bf635741e58759049e070c178424f867a100487f423f8bae50b401f41b98926364a0c7c09d1d82093c76a8ed102eb))) (q (ReplayFast.packedGroup 6 0x13c02a857b007e007c2c5940c8043000401082f1002e1f9c3f48aa3000a09f40b0903b003e07240598f99018a561c674857b2b02116c1c6810922ad008600080170fce1fa4551800504fa058481d84f9081a032413381a5036a357c7cc801f17da02dc08b8df319d215ec11f804e802f001400084f9004200e402f801700f6103413e816100560324133903b1bf62a7c6ae81a5036a3e6400f8beb016e045c6f886f30af6013401f829b07a24b4a03dc03909f2008402f80170002099c0c1819906b608d40f483eb09ea0e5c03d81f703f60f84a748769151a050c51a804f00c60ba400f806f01ad01ee0008199007213e4010805f002e099c0c18397069a0e5400290ef00f30ad400f405f8196027200bc039000a005c019c3851499005e0008397003e00e427c8021000a005c2068161005637ec1e58d5d006601cc5f5859500bd01ce0da82ed02b1017e1e8837e806703ac08781050a7a00ca00bc001072e007c27c8021000a06641678183072a1edc3dc87b5069a08a401f805f002e03ac087810505ba018c29e811700de01ea00bc0170a761664af4826f2209017e31487a50eca07dc41d9104802f023c16f801703ea441cae091048073008402f8235003200e40c180010332007c0a783968073007c00083970042017c1958001059e13e409282350032059c3da87b7075206641ad80050336018c67482bb020a00e4027873505ba550401f405f89f200840028001081a0584015807505e237ec0b3805f0ed60e5c03c801f016616b40cd882d105e2fac998880f024201fc03995d1067e159c7d6407f820a4bec7b181590b4e55d2039c001004200ac54f84f9019600e40828397024a0584002813500e61cd415d4073803e37ec01f80730d1231c49918ea71f6637c4284816d014501e600082f100be0e5c010802b153e37ec27c80cb00ea058413e800500f200e400f8df7016616b47cc882d018a4cc4674857b009e246c01f4079800a09f40b081c92075017e0008021005637ec27c82f100ea05842068d5d27a604643ac882d10c20c7c1e583968043000402f802105e207ca010c001072e48f4002807900420b3a03cc1270f5205dc11d840109ea1b7c91e833d00f200041cb800509f21edc03f9119220a10341a6819880f300041cb923d03de01fc1e5405f80020e5c91e805f00fe0fc400f80b3271a01e441787570672138c547407f85fe060a03cd38d105a2184a0a882902c2066202fc001247a00141678397004308cc00f400b8f52014c3208237100d00160008005247a007c1a184f9072e017c005840d05e200843f287e71ab604640f7938d105a20bc4308339063e13943ab836e8043000402f800b05e20e5c002923d003e00846ae85211bf50086000805f00160bc4002923d037a0e5c00f83430fd25c940108d5e8017017c0008397000a48f400f83430032002c16285e906a5002e02f801900020e5c002923d003e002c0cc85210305002e005805f003200041cb8005247a007c1a187e309b6069c010c0ef009d002e0008005003e017c91e81bd020a09ec07e8397056a002c4f29301151e1bcca7580c52af20aec0a5802080bf0004002923d079206f2002c01f0016000427c805f000a103413e802b00ea0e940b5839719d2013c03c81b50286041408382a70162056c4f285c10b02169c3ec82e1007e1bcc6f885ff1bed01e605481bd07621dcc2198267080606c4199870101f2037a019cd5d1bf62fac1e89420800b017c01980050066052c000839700be007c00584f900c606f4037877308060e243d0813f0dde036a019c05f006605ac1b8800b00fe33a40548079036a041408382a713ca056c2e085a70fb24d8c381839c80f300041cb803306e2017c00f800b00fe33a4054824102860414083804f06a607a4a74815b24360ad40f785a7073e43d2019c05f09f21ed4019807906b608d41d4807f815233a400f800b00020e5c0de83b10ee610cc13381b10d8a0ccc381870101f2086a03cc0010332007c0058241020a060c1cb815b045201ae2d3803e8067000427c87b90f6e017c00f800b0fc6016c0198143020a33a4058839702b6013c15a858102f100ce000801f0686018c2c78ce9009e146c03588dd114a132c25784b106121bcc4898773007e01c40194019800200640e74075800200ac0f340618fc6091200cc0190455017e000801f0016017c1c580c3072e106c15a806102960a74052825f01be1c0438580910fba15e42e584ff0326026c7c78fcb051e3e12030c8b303a6540405780c109e9017e000801f09f2017c67480a5009e0184089839700ea0d8403c840d00560bc40dc816723ea146c6fd819b17d501e600f800b000213e4031806f1da21edc1628197097e073a03ac00b030a07240aa81dc80d30a2c1624061803e002c0008361072e072415a8ec300de018c17880610c0e531c9ff406380020a2412b87e30551018600084f9081a00ac81f81b9064209b202fc7a106c2052c0e4813a80ab1fa402a405d84562464154405b848a0ea41624055833e37ca027c399009e379c3f28de4809f1fa457a40138512004c167403380020b140068198805713e43f287e7074e363a014c18b0f5228ac32a84012581004e5f78352801b13e43dc87e3034e2fbc154400b801600041cb801f037a022c9aa8c810362016453b81c90136) (q (ReplayFast.packedGroup 6 0x30d2017c02d0fca002e000800b00da30ca005c02d001600946988347000259546c283b70f82007a012c001004a00bc619802d07d2002c0048d7f2caa0edc1648d84805f00042f08009004a00b4b2a83b7005e00b42f087e5186900be00589bf0fca00bc6c34025880604a40128000805b0914005802d000201b4b2a81e10602014400f402d876e0002015c0110789002e00580010486008c2f08bb70fca2ee2014c5db0595008623c8086803b11e422d4019894200fa00bc49b007d004e24f803e801f127401f400d8b4a00fa005d49b000100260af8000800b3b54a1a904a8003178427c8001002e007400787e700120c240028019001a016c0058ce9009d003600b800f0fce001400c801f0002007400483090a2a02dc91e81a707e24e349c584630ab20e3401f804f0a7617b463c846119d20bcc1384005803e005c000801d001e1f9c00483090a2a13e43dc80050066013400640098de6005c00787e709f21ee400080050026002400f814b19d2013c28d80210ee60034082811d036a25fc1d682ba8043005c004801f0a36052c0008397001e1f9c00e8019006a005c00787e709f21ee400e8001000a004c91e9617048a17042e7805d00960a9a007c01d0002007c00b8005058a05840108d5f00521bcc0078ce9072e013c0f788f317da04140398c6901221d5c0e1400f80521bcc27c8001003a0b14206801f002e003c51583b518d2013c059851b09e6569a014c001003a0b14004816109f21034002801f1be602dc00b8515017e00846af839703de00a401f852f009e23cc02a8bed05e204140394029816e11bc1e988090b5e19a2010c001003a0b140b084f9081a007c00b8005247a06e4007803318d202cc2d691f311b60084b0b85cb0052031402a8f6306ce013a014c017000233a4489802d009d008637486f3130237ca00ec005003a00e40108a4d017a06c2010c02b002e1fa400080050012007401c801f0fc60b4428a804d00c602dc15583530062045c010804f00a600fc29780bf07d600a40cb4053a5a64bc41184021802e1fa40048039003e1f8c16880b70b1a0082015c0170fd20004002801d0072007c3f182d10a2a013403180b725fa0d4c0188759022e38bc8308609007e00ac297804e809b06d40a18105062500e600b87e30fd20074379877306a616340048001007206d40318031009a013c4fd813506b1013608b8009003e0aac00b85d7285a00fc53b80b105c100e600e86f30ee6005c3f487e300020014009801f0072013c2eb802b0162050c53b849700c600c401f8111285900e615980ab0bc627ea015c0170b1a002400f802185560b8200ec0170b1a1fa43f180010012007c0028069003202cc00e86f30056013c3d5940d032e48f41a9401d803e031416881df0a2a1c2c7b540138c4a18dc0ae93770545003e27c83a500e9002e05c855927ee01840e64009801600041cb802100260064007801719d2013c00e8009006b069c1f8801f01660ad44ef401d800200840098019001e005c002839700160074674804f2ace0e342c1801f006a50340d3400b80160764009800f0042005c91e803905b207a43f18b5109ea0e1c19787a700961064a38404ba47a00040268244801700041cb80210026003c00b84f9001648f401c87e3048a0d74025804d8032005c0008ce902fa06140c5804f003e072407d87ab2c760e02025d23d014a007c40682b5050500e6010800f002600640008017032e0b142c68ce9009e1eac00f400b80020e5c01080130032003c002801d012a002c30e86210dbe03e40fb82af04d6279c19d400b8f5205c402982370002006400b8ce9009e09ec403800b099a1bcc5a8873f071a160c01a8485061100d600b87e3003e50341a9401d818607a427a841b069e13541ae40138042000400b8005003a013c2eb8013276200d431b801f0a3600340da8105028605cc0ac40358026000400e804f0042007c00b851b000a4ec42eb8035020a003201ac0052762005c2eb8001011e007c083851b0019004e0078035002e000400e804f0bae008400280390806012c3e182df0246007c28d800d036a0eb2006c001072e005c031833700de0034009404b801e00d401c84030f4a1d943ec94eb0f4a1d943ec8005006a0004026804b13ba0e5a026c7a50eca1f640ec8629001e00d40f4862f0bf61c8c00280390806000400e804f0042005c27c81db05de57141cb801f071a0ad428d804d048a0b1418481a70f6e1ed40f7805f04ca44ba02fc37d06f61b92026c7e305860d4c37f834d22b100e60ec81e909e900d60148910803b33a4007c0210002005c00284f900be00e4093805b0fc6065c116801f056200d402682d500f605ac09387a10efe003c3a381eb003a0bd203dd12122521de40d99763225d01362bd852f05a2029c28a8239225100d6000801f0562008401c8127002e13e402d87e3032e08b42c6805f009e00d42bd822705a100d601f804d020e00d4038821c809b4d1c1cf87ad224d00e627c805f0072013202fc27b020501360108019002e007c00082b1016613e40628f61001208441b38309247a013c2ac938d034d00e60108019002e007c00082b101661bcc2bd803f0b160b84027802b896a149c05395dc8043000400b800509f2103413e81610fce1fa4064903b154600841d28075247a10046af82f1038a) (ReplayFast.packedGroup 6 0x100da5954002800b000e000c2f08c5c800f00240058005000259542f08ddc8007002c00181850002179c01580070a9a0014a4d806d2caa007c28c85e117c237b416880710886008c6f98355090e20b422f83e92d1d002e00181850002179c01580070a9a0014a4d801f0a26003c05a800d00164eac03888b71026035401485e117cd0036004800f000a00042f3802b003e178407b800d056d003e00480050002179c015949b00da003c00885e118ad004600f831900e217845b6400f8006061400085e70056001c2a6800500da178463140078012010c00e82870cc21fda002c0090006061400085e7005601b4b2a801f000a01c42c98007001e0bf41a483190bbe0794af3873a801f002400380010bce00ac00f800500e201b4b2a800f047a0d2cbae8513010a119440485b710a5003e00f80010bce00ac00280710016146400396550166034c40491f3004a48ec00982ea801b01c400640078012007c00085e700561f94002859300e2000c0c2806d2caa008c0038c5518b6177c18c873b2bce3182003c0090002008c00f80712caa001c6ed800d8a260214232800d0b6e576a003c01f00e21464007882d105e20844078006801f01f400f400d80e222c445b88211026001e079841701b1001600181850002179c015949b00da595400f8005000d002e9d593172105001e00482ad03960c0c2ef93ab115e2294b16844108861534172400580121f9400085e70056526c0369655003e008c5ef8b6b17b64eac2b080b5116e004c4199681174d000e00085e70056526c9b591fb000e006400180050e1601dc0974005800600042f3802b293601b4b2a801f018a01dc12d4003801200042f38007014a5954006947726d61bec38285e10056526c00f8077001e47ec00c860b0ad648cc03680c500161ed400295c10e421b2c001400d801e00042f3802b00da595400f85e1000248cca4d800d107e003403b87b70bea411c0388415048d003e00085e7005647ec003801926d601b4b2a801f0e161c240338001293601dc00587b70d8e17d2005c0c508be02b2001c0010bce182c2b780030fb1001e00085e70056526c00780070296002a007c0090021002e00480010bce00ac8fd923326d6142430585810bc2002c00b856b2936007c3da83a9003604340858ccb002a024c30d8005001e0c14050401780120004b2a801f002e0adc16382c505a21de4a01400b801200042f3860b0ad6595400f82bd013e0e942068413004240fc81d82f900160d92012c3f12dc5002e4f7800a8043596c005401b82e2002a00cc04319d2007200bd65505a2526c03682890f82073a009d23d0015004601b861b002a332a007c5e103c5003600780170276003400c801100260824063900d12d60bec80e82e3204200e48084013801a006400882f9002e04ec009800b05c604c41e14013802e0044006801905c609b2008c00d001e0044104821f20250046006800f201e083481d400d801a4dac000400d802e003437f8705027200840098cd500ae01dc008801b25f100460ab86730021008600b800f1d823afc1478ed2802f003c006801703120b3400cc019040608247fb4019801e341c8074017801e003400b8021004a0064013802d2025009e00680250032005c013802d82ae01da013c021260e3fea012d205000100860078021201e084c7f94021840e08047fb401b801a006400085a300ed005e0c4800c802300ec008814900ae186a008c03b0cb219dc0a3878306da115c30d400f801a5384006867b23fa003400780170cb219ec00080112466051a00bc00d0cf601e47fb801720760864a728ec2802f01e4716800d0cf622b4a7d94e503f23b0c00780650132005a007c4bb003d0036007800d003608540108dff004a00dc02c81d50272025c013854129a600ba012c00d003600846ff8215001e4f9c09d8025042e38a401b805903aa0aec2568083029a03a40ab8149064657ea012c01b0276085400680211bfe01640ea8049001e40c4435802d004a0ddc15d800b01c606dc1e14021841607fc802401b92d600c40108033001e006c131886b0059006e0188033001a003c00d826305f6063c11190872112415401c90308063003c17c804102750086006802112d600c412a83290416421a018c00f001a00cc4b582fb0062008401a820b2022407401c8263201900e61bc8174806b406c1318277206100ce171800e8063408410590888043031c1058140801b003c822800d201e08147fb896b040a3fdca80902302760bec825809f208e1a9c171826d03210036716800f00420034192802d2a02085402c94d327ce00be0788710801b008404f800f29c653ac10a9049001a25aca8082fb208e09b482586a503210086007832305c6538c10a400d83f6061c42c83f9007a003403581bc801f54bc4b5800f208a40ec1128ec3041e0da4807400faa5e003c11082d70076082c80980591c62020c010806b005e003c110952f05ae082c80980590076020c010806b03fa048497c400faa5e418c10f82071d9e406c02c81f9007619f438880591c6a020c010800f005f0e3c09094e2805b0944022800a804b41e47ff8217207d002e0008023005a009400085e7005e002c3f285e1003e00acb2a80471b0d00960058025005a1f942f08d32805f0004036802f0bc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39593 : (runProg 6 (evenMask 217) (s39593,get4 s39593 0) p39593).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h64 h70 h72 h78 h84 h87 h90 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s39593 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3328,(R Z7300 u16 16),(R u1 Z3 1)⟩,⟨Z991,Z4360,Z991,Z991⟩,⟨(R u127 Z1614 127),(R Z5205 u84 84),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R Z2457 u16 16),Z5978,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z182,Z3615,(R Z7381 u16 16),Z182⟩,⟨(R u23 Z1154 23),Z4640,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1853,(R Z5357 u84 84),Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6562,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3817,Z7525,(R u78 Z492 78)⟩,⟨(R u90 Z1351 90),(R Z4838 u72 72),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R Z2044 u111 111),Z5476,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨(R u120 Z2873 120),Z6809,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4092,Z7739,(R u78 (R u70 Z702 70) 78)⟩,⟨Z1487,(R Z4949 u84 84),Z1487,Z1487⟩,⟨Z2242,Z5730,Z2242,Z2242⟩,⟨Z3076,Z7085,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3434,(R Z7318 u16 16),(R u65 Z30 65)⟩,⟨Z1007,Z4516,Z1007,Z1007⟩,⟨Z1657,Z5253,Z1657,Z1657⟩,⟨(R u113 Z2508 113),Z6182,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3660,Z7409,(R u65 Z237 65)⟩,⟨(R u23 Z1170 23),Z4704,(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1883,(R Z5380 u84 84),Z1883,Z1883⟩,⟨(R u120 Z2671 120),Z6735,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u107 Z548 107),Z3866,Z7568,(R u107 Z548 107)⟩,⟨Z1387,(R Z4857 u72 72),Z1387,Z1387⟩,⟨(R Z2074 u56 56),Z5501,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u113 Z2924 113),Z6843,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z750,Z4214,Z7783,Z750⟩,⟨Z1517,Z4995,Z1517,Z1517⟩,⟨(R u107 Z2274 107),Z5761,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u109 Z3139 109),Z7112,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3498,(R Z7336 u16 16),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1094 u87 87),Z4556,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1731,Z5274,Z1731,Z1731⟩,⟨(R u49 Z2524 49),Z6358,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3710,Z7444,(R Z348 u72 72)⟩,⟨(R Z1227 u56 56),(R (R Z4768 u72 72) u84 84),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1944,(R Z5405 u84 84),Z1944,Z1944⟩,⟨Z2742,(R Z6766 u16 16),Z2742,Z2742⟩⟩,⟨⟨Z593,(R Z4002 u72 72),Z7601,Z593⟩,⟨Z1412,(R Z4880 u72 72),Z1412,Z1412⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5670,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2983,Z6865,Z2983,Z2983⟩⟩,⟨⟨(R u78 Z815 78),(R Z4270 u84 84),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u90 Z1552 90),Z5015,(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u109 Z2316 109),Z5791,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3191,Z7141,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R Z7356 u16 16),(R u65 Z127 65)⟩,⟨Z1125,Z4594,Z1125,Z1125⟩,⟨Z1782,Z5300,Z1782,Z1782⟩,⟨(R u113 Z2556 113),Z6454,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3761,Z7483,(R u65 Z437 65)⟩,⟨(R u90 Z1334 90),(R (R Z4791 u72 72) u84 84),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z1990,Z5456,Z1990,Z1990⟩,⟨(R u120 Z2774 120),Z6785,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z616,(R Z4038 u72 72),Z7650,Z616⟩,⟨(R u90 Z1442 90),Z4927,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u43 Z2218 43),Z5708,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3033 107),(R Z7056 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z906,Z4328,Z906,Z906⟩,⟨(R u23 Z1574 23),Z5040,(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2356 109),Z5825,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7177 u16 16),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3392,(R Z7304 u16 16),(R u1 Z18 1)⟩,⟨Z995,Z4472,Z995,Z995⟩,⟨Z1626,Z5213,Z1626,Z1626⟩,⟨(R Z2483 u111 111),Z6006,(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨(R Z191 u84 84),Z3620,(R Z7390 u16 16),(R Z191 u84 84)⟩,⟨(R u23 Z1158 23),Z4652,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1862,(R Z5363 u84 84),Z1862,Z1862⟩,⟨Z2648,Z6582,Z2648,Z2648⟩⟩,⟨⟨(R u90 Z501 90),Z3843,Z7531,(R u90 Z501 90)⟩,⟨(R u90 Z1355 90),(R Z4842 u72 72),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2049,Z5482,Z2049,Z2049⟩,⟨(R u120 Z2882 120),Z6814,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u78 (R u70 Z711 70) 78),Z4104,Z7759,(R u78 (R u70 Z711 70) 78)⟩,⟨Z1497,Z4956,Z1497,Z1497⟩,⟨(R u43 Z2246 43),Z5738,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3094,Z7095,Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z35,Z3460,(R Z7323 u16 16),Z35⟩,⟨Z1014,Z4526,Z1014,Z1014⟩,⟨Z1668,Z5259,Z1668,Z1668⟩,⟨(R u113 Z2512 113),(R Z6234 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3675,Z7415,(R u78 (R u70 Z290 70) 78)⟩,⟨(R u23 Z1174 23),(R (R Z4735 u72 72) u84 84),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z1887,(R Z5385 u84 84),Z1887,Z1887⟩,⟨(R u49 Z2694 49),Z6739,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3877,Z7572,(R u107 Z557 107)⟩,⟨Z1393,(R Z4862 u72 72),Z1393,Z1393⟩,⟨(R u120 Z2081 120),Z5655,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2942,Z6848,Z2942,Z2942⟩⟩,⟨⟨Z767,Z4224,Z7789,Z767⟩,⟨Z1528,Z5000,Z1528,Z1528⟩,⟨(R u107 Z2278 107),Z5766,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u127 (R u109 Z3147 109) 127),Z7125,(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3528,(R Z7340 u16 16),(R u65 Z71 65)⟩,⟨Z1099,Z4564,Z1099,Z1099⟩,⟨Z1755,Z5280,Z1755,Z1755⟩,⟨(R u49 Z2528 49),Z6402,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3718,Z7453,(R Z352 u87 87)⟩,⟨Z1266,(R Z4774 u72 72),Z1266,Z1266⟩,⟨(R Z1966 u6 6),(R Z5415 u84 84),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2754,(R Z6770 u16 16),Z2754,Z2754⟩⟩,⟨⟨Z599,(R Z4010 u72 72),Z7623,Z599⟩,⟨Z1420,(R Z4886 u72 72),Z1420,Z1420⟩,⟨Z2177,Z5678,Z2177,Z2177⟩,⟨(R u90 Z2987 90),Z6871,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z828 u72 72),(R Z4278 u84 84),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u90 Z1556 90),Z5021,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2324 109),Z5799,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3206 u128 128),Z7147,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3583,(R Z7362 u16 16),Z141⟩,⟨(R u70 Z1133 70),Z4604,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1807,Z5310,Z1807,Z1807⟩,⟨Z2575,Z6486,Z2575,Z2575⟩⟩,⟨⟨Z455,Z3765,Z7493,Z455⟩,⟨(R u90 Z1338 90),(R (R Z4796 u72 72) u84 84),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨Z2006,Z5461,Z2006,Z2006⟩,⟨Z2787,Z6790,Z2787,Z2787⟩⟩,⟨⟨(R u45 Z638 45),(R Z4044 u72 72),Z7655,(R u45 Z638 45)⟩,⟨(R u90 Z1451 90),Z4932,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2225 43),Z5712,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7061 u16 16),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩,⟨⟨(R u90 Z927 90),Z4336,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u23 Z1580 23),Z5048,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2360 109),Z5835,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3283 64),(R Z7184 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,(R Z7309 u16 16),(R u65 Z22 65)⟩,⟨Z999,Z4488,Z999,Z999⟩,⟨Z1636,Z5217,Z1636,Z1636⟩,⟨(R u49 Z2490 49),Z6118,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3637,Z7399,(R u1 Z206 1)⟩,⟨(R u23 Z1162 23),Z4668,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z1870,(R Z5370 u84 84),Z1870,Z1870⟩,⟨(R Z2653 u56 56),Z6594,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z512,Z3849,Z7535,Z512⟩,⟨Z1360,(R Z4847 u72 72),Z1360,Z1360⟩,⟨Z2054,Z5488,Z2054,Z2054⟩,⟨(R u120 Z2889 120),Z6821,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4116,Z7772,(R u78 (R u70 Z715 70) 78)⟩,⟨Z1506,Z4960,Z1506,Z1506⟩,⟨(R u43 Z2250 43),Z5745,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3101 u128 128),Z7100,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,(R Z7327 u16 16),(R u1 Z43 1)⟩,⟨(R u23 Z1056 23),Z4536,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R Z1675 u128 128),Z5263,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2516 113),(R Z6254 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z300,Z3683,Z7420,Z300⟩,⟨(R u23 Z1204 23),(R Z4741 u72 72),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨(R u45 Z1892 45),(R Z5392 u84 84),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),Z6743,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z567,Z3892,Z7588,Z567⟩,⟨Z1398,(R Z4868 u72 72),Z1398,Z1398⟩,⟨(R u120 Z2089 120),Z5660,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R Z2970 u26 26),Z6852,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R Z775 u111 111),Z4236,Z7798,(R Z775 u111 111)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5005,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2301 45),Z5772,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3162 64),Z7131,(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3539,(R Z7345 u16 16),(R u1 Z92 1)⟩,⟨Z1106,Z4570,Z1106,Z1106⟩,⟨Z1770,Z5286,Z1770,Z1770⟩,⟨(R u49 Z2532 49),Z6418,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z372,Z3724,Z7457,Z372⟩,⟨(R Z1278 u26 26),(R Z4778 u72 72),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u70 Z1976 70),Z5446,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2759,(R Z6775 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z608,(R Z4020 u72 72),Z7634,Z608⟩,⟨Z1430,(R Z4892 u72 72),Z1430,Z1430⟩,⟨Z2203,Z5684,Z2203,Z2203⟩,⟨(R u90 Z2991 90),Z6876,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4292 u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1560,Z5026,Z1560,Z1560⟩,⟨(R (R u109 Z2328 109) u111 111),Z5808,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R Z3210 u128 128),Z7155,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨Z159,Z3595,(R Z7366 u16 16),Z159⟩,⟨(R u70 Z1138 70),Z4621,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨(R u107 Z1827 107),(R Z5318 u84 84),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),Z6510,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3797,Z7503,(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1342 90),(R Z4803 u72 72),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2020,Z5466,Z2020,Z2020⟩,⟨(R u120 Z2819 120),Z6797,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4064,Z7663,(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1464 u84 84),(R Z4940 u84 84),(R Z1464 u84 84),(R Z1464 u84 84)⟩,⟨(R u107 Z2230 107),Z5718,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 Z3057 64),(R Z7065 u16 16),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u23 Z954 23),Z4344,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R u23 Z1589 23),(R Z5196 u84 84),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5845,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3318,Z7257,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,(R Z7314 u16 16),(R u65 Z26 65)⟩,⟨Z1003,Z4504,Z1003,Z1003⟩,⟨(R Z1646 u16 16),Z5248,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2499 49),Z6134,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3652,Z7405,(R u70 (R u65 Z227 65) 70)⟩,⟨(R u23 Z1166 23),Z4688,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z1879,(R Z5375 u84 84),Z1879,Z1879⟩,⟨Z2662,Z6694,Z2662,Z2662⟩⟩,⟨⟨(R u43 Z531 43),Z3860,Z7542,(R u43 Z531 43)⟩,⟨Z1381,(R Z4852 u72 72),Z1381,Z1381⟩,⟨Z2062,Z5494,Z2062,Z2062⟩,⟨Z2893,Z6830,Z2893,Z2893⟩⟩,⟨⟨(R Z746 u16 16),Z4196,Z7777,(R Z746 u16 16)⟩,⟨Z1513,Z4991,Z1513,Z1513⟩,⟨(R u107 Z2270 107),Z5755,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3105,Z7108,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3491,(R Z7332 u16 16),(R u65 Z63 65)⟩,⟨(R Z1089 u87 87),Z4548,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5269,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2520 113),Z6302,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3691,Z7426,(R u23 Z320 23)⟩,⟨Z1212,(R Z4745 u72 72),Z1212,Z1212⟩,⟨(R u109 Z1930 109),(R Z5398 u84 84),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2725 113),Z6755,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z3986 u72 72) u84 84),Z7597,(R Z588 u16 16)⟩,⟨Z1408,(R Z4873 u72 72),Z1408,Z1408⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5665,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u90 Z2976 90),Z6857,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4254 u84 84),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1547,Z5010,Z1547,Z1547⟩,⟨(R u45 Z2311 45),Z5780,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 Z3174 64),Z7137,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3553,(R Z7351 u16 16),(R u65 Z117 65)⟩,⟨Z1117,Z4582,Z1117,Z1117⟩,⟨Z1778,Z5293,Z1778,Z1778⟩,⟨(R u113 Z2552 113),Z6434,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z3756,Z7464,(R (R Z379 u6 6) u16 16)⟩,⟨(R u90 Z1284 90),(R (R Z4784 u72 72) u84 84),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u70 Z1985 70),Z5451,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2764 120),Z6780,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z612,(R Z4028 u72 72),Z7646,Z612⟩,⟨(R Z1434 u26 26),(R Z4921 u84 84),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2212 43),Z5696,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3009 43),Z7044,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4306 u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u90 (R u78 Z1564 78) 90),Z5031,(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u45 Z2332 45),Z5818,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),(R Z7173 u16 16),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z165,Z3602,(R Z7372 u16 16),Z165⟩,⟨(R u23 Z1150 23),Z4626,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1837,(R Z5322 u84 84),Z1837,Z1837⟩,⟨(R u113 Z2604 113),Z6534,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3811,Z7507,(R (R Z485 u14 14) u26 26)⟩,⟨(R u90 Z1347 90),(R Z4807 u72 72),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2029,Z5471,Z2029,Z2029⟩,⟨(R u120 Z2867 120),Z6802,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u109 Z663 109),Z4080,Z7683,(R u109 Z663 109)⟩,⟨Z1471,(R Z4944 u84 84),Z1471,Z1471⟩,⟨(R u107 Z2238 107),Z5723,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3065 64),Z7073,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4350,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1604,(R Z5200 u84 84),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5860,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3323,(R Z7296 u16 16),Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3337,(R Z7301 u16 16),(R u1 Z5 1)⟩,⟨Z992,Z4362,Z992,Z992⟩,⟨(R u127 Z1617 127),(R Z5206 u84 84),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2476,Z5982,Z2476,Z2476⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),Z3616,(R Z7383 u16 16),(R (R Z188 u72 72) u84 84)⟩,⟨(R u23 Z1155 23),Z4642,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1856,(R Z5358 u84 84),Z1856,Z1856⟩,⟨Z2626,Z6574,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z496 78),Z3823,Z7526,(R u78 Z496 78)⟩,⟨(R u90 Z1352 90),(R Z4839 u72 72),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R Z2046 u111 111),Z5478,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u120 Z2876 120),Z6810,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4096,Z7742,(R u78 (R u70 Z705 70) 78)⟩,⟨Z1488,(R Z4950 u84 84),Z1488,Z1488⟩,⟨(R u43 Z2243 43),Z5732,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3087,Z7086,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3436,(R Z7320 u16 16),(R u65 Z31 65)⟩,⟨Z1008,Z4518,Z1008,Z1008⟩,⟨Z1659,Z5255,Z1659,Z1659⟩,⟨(R u113 Z2509 113),Z6186,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3671,Z7411,(R u65 Z239 65)⟩,⟨(R u23 Z1171 23),Z4722,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z1884,(R Z5382 u84 84),Z1884,Z1884⟩,⟨(R Z2678 u84 84),Z6736,(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u107 Z551 107),Z3868,Z7569,(R u107 Z551 107)⟩,⟨Z1388,(R Z4859 u72 72),Z1388,Z1388⟩,⟨(R Z2075 u56 56),Z5506,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u113 Z2928 113),Z6844,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z756,Z4216,Z7784,Z756⟩,⟨Z1519,Z4996,Z1519,Z1519⟩,⟨(R u107 Z2275 107),Z5762,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3141 109),Z7115,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3512,(R Z7337 u16 16),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1095,Z4558,Z1095,Z1095⟩,⟨Z1742,Z5275,Z1742,Z1742⟩,⟨(R u49 Z2525 49),Z6366,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3712,Z7447,(R (R Z349 u72 72) u87 87)⟩,⟨(R u120 Z1242 120),(R Z4769 u72 72),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z1955,(R Z5406 u84 84),Z1955,Z1955⟩,⟨Z2743,(R Z6767 u16 16),Z2743,Z2743⟩⟩,⟨⟨Z594,(R Z4004 u72 72),Z7602,Z594⟩,⟨Z1413,(R Z4881 u72 72),Z1413,Z1413⟩,⟨Z2155,Z5672,Z2155,Z2155⟩,⟨Z2984,Z6867,Z2984,Z2984⟩⟩,⟨⟨(R u78 Z816 78),(R Z4272 u84 84),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u78 Z1553 78),Z5016,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2317 109),Z5793,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3201,Z7142,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3577,(R Z7357 u16 16),(R u65 Z128 65)⟩,⟨(R u70 Z1127 70),Z4596,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1784,Z5301,Z1784,Z1784⟩,⟨(R u113 Z2557 113),Z6458,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3762,Z7484,(R u65 Z440 65)⟩,⟨(R u90 Z1335 90),(R (R Z4792 u72 72) u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z1996,Z5457,Z1996,Z1996⟩,⟨(R u120 Z2775 120),Z6787,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z617,(R Z4039 u72 72),Z7652,Z617⟩,⟨(R u90 Z1443 90),Z4928,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u43 Z2222 43),Z5709,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3035 107),(R Z7058 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z907 u26 26),Z4330,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1575,Z5042,Z1575,Z1575⟩,⟨(R u109 Z2357 109),Z5826,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3276 64),(R Z7178 u16 16),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3393,(R Z7305 u16 16),(R u65 Z19 65)⟩,⟨Z996,Z4474,Z996,Z996⟩,⟨Z1627,Z5214,Z1627,Z1627⟩,⟨(R (R Z2484 u111 111) u128 128),Z6014,(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),Z3632,(R Z7392 u16 16),(R (R Z192 u72 72) u84 84)⟩,⟨(R u23 Z1159 23),Z4656,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z1863,(R Z5364 u84 84),Z1863,Z1863⟩,⟨(R Z2649 u56 56),Z6585,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3845,Z7532,(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1356 90),(R Z4843 u72 72),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2050,Z5483,Z2050,Z2050⟩,⟨(R u120 Z2885 120),Z6816,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4110,Z7764,(R u78 (R u70 Z712 70) 78)⟩,⟨Z1503,Z4957,Z1503,Z1503⟩,⟨(R u43 Z2247 43),Z5740,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3098,Z7097,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R Z7324 u16 16),(R u1 Z37 1)⟩,⟨Z1042,Z4528,Z1042,Z1042⟩,⟨Z1672,Z5260,Z1672,Z1672⟩,⟨(R u113 Z2513 113),(R Z6242 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3677,Z7417,(R u78 (R u70 Z291 70) 78)⟩,⟨Z1201,(R Z4736 u72 72),Z1201,Z1201⟩,⟨Z1888,(R Z5387 u84 84),Z1888,Z1888⟩,⟨(R u113 Z2708 113),Z6740,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3878,Z7573,(R u107 Z558 107)⟩,⟨Z1394,(R Z4863 u72 72),Z1394,Z1394⟩,⟨(R u120 Z2083 120),Z5656,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2946,Z6849,Z2946,Z2946⟩⟩,⟨⟨(R Z772 u111 111),Z4228,Z7791,(R Z772 u111 111)⟩,⟨Z1534,Z5002,Z1534,Z1534⟩,⟨Z2294,Z5768,Z2294,Z2294⟩,⟨(R u109 Z3150 109),Z7128,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨Z88,Z3531,(R Z7341 u16 16),Z88⟩,⟨Z1100,Z4566,Z1100,Z1100⟩,⟨Z1756,Z5282,Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z6406,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z359,Z3719,Z7454,Z359⟩,⟨Z1267,(R Z4775 u72 72),Z1267,Z1267⟩,⟨(R Z1967 u6 6),Z5443,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2755 u56 56),(R Z6772 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z602,(R Z4012 u72 72),Z7625,Z602⟩,⟨Z1421,(R Z4887 u72 72),Z1421,Z1421⟩,⟨Z2178,Z5680,Z2178,Z2178⟩,⟨(R u90 Z2988 90),Z6872,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4280 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u90 (R u78 Z1557 78) 90),Z5022,(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 Z2325 109),Z5800,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3207 u128 128),Z7149,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z146,Z3585,(R Z7363 u16 16),Z146⟩,⟨Z1134,Z4612,Z1134,Z1134⟩,⟨(R u107 Z1815 107),(R Z5315 u84 84),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),Z6494,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z459,Z3773,Z7497,Z459⟩,⟨(R u90 Z1339 90),(R (R Z4797 u72 72) u84 84),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2012,Z5462,Z2012,Z2012⟩,⟨(R u127 (R u120 Z2815 120) 127),Z6793,(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4056,Z7656,(R u109 (R u78 Z648 78) 109)⟩,⟨(R u90 Z1452 90),Z4934,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u107 Z2226 107),Z5714,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7062 u16 16),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩,⟨⟨(R Z932 u84 84),Z4338,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u23 Z1583 23),Z5049,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u109 Z2361 109),Z5840,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 (R (R Z3286 u56 56) u63 63) 64),(R Z7186 u16 16),(R u64 (R (R Z3286 u56 56) u63 63) 64),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3399,(R Z7310 u16 16),(R u65 Z23 65)⟩,⟨Z1000,Z4494,Z1000,Z1000⟩,⟨(R u64 Z1638 64),Z5219,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2491 49),Z6122,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3639,Z7401,(R u70 (R u65 Z221 65) 70)⟩,⟨(R u23 Z1163 23),Z4676,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z1875,(R Z5371 u84 84),Z1875,Z1875⟩,⟨(R Z2654 u56 56),Z6638,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u43 Z519 43),Z3854,Z7536,(R u43 Z519 43)⟩,⟨Z1362,(R Z4849 u72 72),Z1362,Z1362⟩,⟨Z2056,Z5489,Z2056,Z2056⟩,⟨(R (R u120 Z2890 120) u128 128),Z6823,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z4190 u84 84),Z7773,(R u78 (R u70 Z717 70) 78)⟩,⟨Z1507,Z4961,Z1507,Z1507⟩,⟨(R u43 Z2251 43),Z5750,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3102,Z7103,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3467,(R Z7328 u16 16),(R u1 Z44 1)⟩,⟨Z1067,Z4542,Z1067,Z1067⟩,⟨(R Z1676 u128 128),Z5265,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2517 113),(R Z6258 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3684,Z7421,(R u23 Z308 23)⟩,⟨(R u23 Z1206 23),(R Z4742 u72 72),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u45 Z1905 45),(R Z5394 u84 84),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2718 113),Z6744,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z579,(R Z3974 u72 72),Z7592,Z579⟩,⟨Z1399,(R Z4869 u72 72),Z1399,Z1399⟩,⟨(R u120 Z2092 120),Z5661,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R Z2971 u26 26),Z6853,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z776 u111 111),Z4244,Z7803,(R Z776 u111 111)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5006,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2306 45),Z5774,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3169 64),Z7132,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3540,(R Z7346 u16 16),(R u1 Z100 1)⟩,⟨Z1108,Z4572,Z1108,Z1108⟩,⟨Z1771,Z5287,Z1771,Z1771⟩,⟨(R u113 Z2549 113),Z6422,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3733,Z7458,(R (R Z375 u6 6) u16 16)⟩,⟨(R Z1279 u26 26),(R Z4779 u72 72),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u70 Z1979 70),Z5447,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2760 u56 56),(R Z6776 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z609,(R Z4022 u72 72),Z7643,Z609⟩,⟨Z1431,(R Z4895 u72 72),Z1431,Z1431⟩,⟨Z2204,Z5685,Z2204,Z2204⟩,⟨(R u90 Z2992 90),Z6879,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4294 u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u78 Z1561 78),Z5027,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨Z2329,Z5809,Z2329,Z2329⟩,⟨(R u127 Z3250 127),Z7158,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨Z160,Z3598,(R Z7367 u16 16),Z160⟩,⟨(R u70 Z1140 70),Z4622,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u107 Z1828 107),(R Z5319 u84 84),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),Z6514,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z481 u14 14),Z3799,Z7504,(R Z481 u14 14)⟩,⟨(R u90 Z1343 90),(R Z4804 u72 72),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2021,Z5467,Z2021,Z2021⟩,⟨(R u127 (R u120 Z2821 120) 127),Z6798,(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨(R u109 Z657 109),Z4074,Z7673,(R u109 Z657 109)⟩,⟨Z1466,(R Z4941 u84 84),Z1466,Z1466⟩,⟨(R u107 Z2232 107),Z5719,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u64 Z3059 64),(R Z7066 u16 16),(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z960,Z4346,Z960,Z960⟩,⟨Z1599,(R Z5197 u84 84),Z1599,Z1599⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5850,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3320,(R Z7293 u16 16),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3420,(R Z7315 u16 16),(R u65 Z27 65)⟩,⟨Z1004,Z4506,Z1004,Z1004⟩,⟨Z1652,Z5249,Z1652,Z1652⟩,⟨(R u49 Z2505 49),Z6150,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3653,Z7406,(R u65 Z231 65)⟩,⟨(R u23 Z1167 23),Z4698,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1880,(R Z5376 u84 84),Z1880,Z1880⟩,⟨(R u120 Z2665 120),(R Z6732 u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u107 Z542 107),Z3861,Z7552,(R u107 Z542 107)⟩,⟨Z1382,(R Z4853 u72 72),Z1382,Z1382⟩,⟨Z2064,Z5496,Z2064,Z2064⟩,⟨(R u49 Z2895 49),Z6833,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z747 u16 16),Z4206,Z7778,(R Z747 u16 16)⟩,⟨Z1514,Z4992,Z1514,Z1514⟩,⟨(R u107 Z2271 107),Z5756,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 Z3115 45),Z7109,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3493,(R Z7333 u16 16),(R u65 Z64 65)⟩,⟨(R Z1090 u87 87),Z4553,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5270,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),Z6314,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z341,Z3694,Z7428,Z341⟩,⟨Z1213,(R Z4746 u72 72),Z1213,Z1213⟩,⟨(R u109 Z1931 109),(R Z5400 u84 84),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2726 113),Z6758,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z589,(R (R Z3988 u72 72) u84 84),Z7598,Z589⟩,⟨Z1409,(R Z4874 u72 72),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5666,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2978,Z6858,Z2978,Z2978⟩⟩,⟨⟨Z809,(R Z4256 u84 84),Z809,Z809⟩,⟨(R u78 Z1548 78),Z5012,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2312 45),Z5781,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3176,Z7138,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3560,(R Z7353 u16 16),(R u65 Z118 65)⟩,⟨(R Z1119 u6 6),Z4584,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1779,Z5295,Z1779,Z1779⟩,⟨(R u113 Z2553 113),Z6438,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z406,Z3758,Z7474,Z406⟩,⟨(R u90 Z1286 90),(R (R Z4788 u72 72) u84 84),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u70 Z1987 70),Z5452,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u120 Z2771 120),Z6781,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z613,(R Z4030 u72 72),Z7647,Z613⟩,⟨(R Z1435 u26 26),Z4922,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2213 43),Z5699,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3019 43),(R Z7053 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z883,(R Z4308 u84 84),Z883,Z883⟩,⟨(R u78 Z1565 78),Z5033,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2334 45),Z5820,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u127 (R Z3260 u111 111) 127) u128 128),(R Z7174 u16 16),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R (R u127 (R Z3260 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z166,Z3604,(R Z7373 u16 16),Z166⟩,⟨(R u23 Z1151 23),Z4628,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1840,(R Z5324 u84 84),Z1840,Z1840⟩,⟨(R u113 Z2605 113),Z6542,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3813,Z7513,(R u78 Z486 78)⟩,⟨(R u90 Z1348 90),(R Z4808 u72 72),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2032,Z5473,Z2032,Z2032⟩,⟨(R u120 Z2869 120),Z6803,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u109 Z664 109),Z4082,Z7736,(R u109 Z664 109)⟩,⟨Z1474,(R Z4945 u84 84),Z1474,Z1474⟩,⟨(R u107 Z2239 107),Z5725,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3067,Z7074,Z3067,Z3067⟩⟩,⟨⟨(R Z986 u84 84),Z4351,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u127 Z1605 127),(R Z5201 u84 84),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨Z2435,Z5866,Z2435,Z2435⟩,⟨Z3324,(R Z7297 u16 16),Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3339,(R Z7302 u16 16),(R u1 Z9 1)⟩,⟨Z993,Z4364,Z993,Z993⟩,⟨(R Z1619 u87 87),Z5210,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨Z2479,Z5986,Z2479,Z2479⟩⟩,⟨⟨(R Z189 u72 72),Z3617,(R Z7384 u16 16),(R Z189 u72 72)⟩,⟨(R u23 Z1156 23),Z4644,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1858,(R Z5360 u84 84),Z1858,Z1858⟩,⟨Z2628,Z6578,Z2628,Z2628⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3830,Z7527,(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1353 90),(R Z4840 u72 72),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2047 u111 111),Z5479,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u120 Z2878 120),Z6812,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4100,Z7748,(R u78 (R u70 Z708 70) 78)⟩,⟨Z1490,Z4954,Z1490,Z1490⟩,⟨(R u43 Z2244 43),Z5735,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3092,Z7087,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,(R Z7321 u16 16),(R u65 Z32 65)⟩,⟨Z1009,Z4520,Z1009,Z1009⟩,⟨Z1662,Z5256,Z1662,Z1662⟩,⟨(R u113 Z2510 113),Z6198,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3672,Z7413,(R u78 (R u70 Z281 70) 78)⟩,⟨(R u23 Z1172 23),Z4724,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1885,(R Z5383 u84 84),Z1885,Z1885⟩,⟨(R u49 Z2682 49),Z6737,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3874,Z7570,(R u107 Z554 107)⟩,⟨Z1391,(R Z4860 u72 72),Z1391,Z1391⟩,⟨Z2076,Z5653,Z2076,Z2076⟩,⟨(R u113 Z2934 113),Z6845,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z758,Z4218,Z7787,Z758⟩,⟨Z1521,Z4997,Z1521,Z1521⟩,⟨(R u107 Z2276 107),Z5763,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u127 (R u109 Z3143 109) 127),Z7116,(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R Z7338 u16 16),(R u65 Z69 65)⟩,⟨Z1096,Z4560,Z1096,Z1096⟩,⟨Z1748,Z5277,Z1748,Z1748⟩,⟨(R u49 Z2526 49),Z6386,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3715,Z7448,(R (R Z350 u72 72) u87 87)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u87 87),(R Z4772 u72 72),(R (R (R Z1248 u72 72) u84 84) u87 87),(R (R (R Z1248 u72 72) u84 84) u87 87)⟩,⟨Z1964,(R Z5409 u84 84),Z1964,Z1964⟩,⟨Z2752,(R Z6768 u16 16),Z2752,Z2752⟩⟩,⟨⟨Z596,(R Z4006 u72 72),Z7603,Z596⟩,⟨Z1418,(R Z4883 u72 72),Z1418,Z1418⟩,⟨Z2175,Z5673,Z2175,Z2175⟩,⟨(R u90 Z2985 90),Z6869,(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4274 u84 84),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1554,Z5018,Z1554,Z1554⟩,⟨(R u109 Z2322 109),Z5794,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3203,Z7143,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R Z7358 u16 16),(R u65 Z130 65)⟩,⟨Z1128,Z4600,Z1128,Z1128⟩,⟨(R u43 Z1789 43),Z5304,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2558 113),Z6466,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3763,Z7489,(R u65 Z446 65)⟩,⟨(R u90 Z1336 90),(R (R Z4793 u72 72) u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z1997,Z5458,Z1997,Z1997⟩,⟨(R u120 Z2776 120),Z6788,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z618,(R Z4040 u72 72),Z7653,Z618⟩,⟨Z1446,Z4929,Z1446,Z1446⟩,⟨(R u43 Z2223 43),Z5710,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7059 u16 16),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩,⟨⟨(R Z908 u26 26),Z4332,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u23 Z1577 23),Z5044,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2358 109),Z5829,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3277 64),(R Z7179 u16 16),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3394,(R Z7307 u16 16),(R u65 Z20 65)⟩,⟨Z997,Z4476,Z997,Z997⟩,⟨(R u64 Z1629 64),Z5215,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R (R Z2485 u111 111) u128 128),Z6022,(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),Z3633,(R Z7393 u16 16),(R (R Z193 u72 72) u84 84)⟩,⟨(R u23 Z1160 23),Z4664,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1866,(R Z5366 u84 84),Z1866,Z1866⟩,⟨(R Z2650 u56 56),Z6586,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u78 Z503 78),Z3847,Z7533,(R u78 Z503 78)⟩,⟨(R u90 Z1358 90),(R Z4844 u72 72),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨Z2051,Z5485,Z2051,Z2051⟩,⟨(R (R u120 Z2887 120) u128 128),Z6819,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u78 Z713 78),Z4112,Z7769,(R u78 Z713 78)⟩,⟨Z1504,Z4958,Z1504,Z1504⟩,⟨(R u43 Z2248 43),Z5741,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3099 u128 128),Z7098,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,(R Z7325 u16 16),(R u1 Z38 1)⟩,⟨(R u23 Z1044 23),Z4532,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R Z1673 u128 128),Z5261,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2514 113),(R Z6246 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3680,Z7418,(R u78 (R u70 Z293 70) 78)⟩,⟨(R u23 Z1202 23),(R Z4739 u72 72),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z1889,(R Z5388 u84 84),Z1889,Z1889⟩,⟨(R u113 Z2712 113),Z6741,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z559,Z3881,Z7574,Z559⟩,⟨Z1395,(R Z4865 u72 72),Z1395,Z1395⟩,⟨Z2086,Z5657,Z2086,Z2086⟩,⟨Z2958,Z6850,Z2958,Z2958⟩⟩,⟨⟨(R Z773 u111 111),Z4232,Z7792,(R Z773 u111 111)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5003,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2298 45),Z5769,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 Z3151 109),Z7129,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3533,(R Z7343 u16 16),(R u1 Z89 1)⟩,⟨Z1102,Z4568,Z1102,Z1102⟩,⟨Z1768,Z5283,Z1768,Z1768⟩,⟨(R u49 Z2530 49),Z6410,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z360,Z3721,Z7455,Z360⟩,⟨(R Z1275 u26 26),(R Z4776 u72 72),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z1969 u6 6),Z5444,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2756 u56 56),(R Z6773 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z605,(R Z4016 u72 72),Z7627,Z605⟩,⟨Z1422,(R Z4889 u72 72),Z1422,Z1422⟩,⟨Z2201,Z5681,Z2201,Z2201⟩,⟨Z2989,Z6874,Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4284 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u90 Z1558 90),Z5023,(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2326 109),Z5804,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3208 u128 128),Z7150,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨Z152,Z3591,(R Z7364 u16 16),Z152⟩,⟨(R u70 Z1135 70),Z4614,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨(R u107 Z1818 107),(R Z5316 u84 84),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2577 49),Z6498,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z463,Z3774,Z7501,Z463⟩,⟨(R u90 Z1340 90),(R Z4801 u72 72),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2017,Z5464,Z2017,Z2017⟩,⟨(R u120 Z2816 120),Z6794,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4060 u84 84),Z7657,(R u109 (R u78 Z651 78) 109)⟩,⟨(R u90 Z1455 90),Z4935,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u107 Z2228 107),Z5715,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3052,(R Z7063 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z936,Z4340,Z936,Z936⟩,⟨Z1584,Z5054,Z1584,Z1584⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5841,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 (R (R Z3288 u56 56) u63 63) 64),Z7206,(R u64 (R (R Z3288 u56 56) u63 63) 64),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,(R Z7311 u16 16),(R u65 Z24 65)⟩,⟨Z1001,Z4496,Z1001,Z1001⟩,⟨(R u64 Z1640 64),Z5220,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2495 49),Z6126,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3641,Z7402,(R u70 (R u65 Z225 65) 70)⟩,⟨(R u23 Z1164 23),Z4684,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1876,(R Z5373 u84 84),Z1876,Z1876⟩,⟨(R u120 Z2659 120),Z6674,(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R u43 Z521 43),Z3858,Z7537,(R u43 Z521 43)⟩,⟨Z1365,(R Z4850 u72 72),Z1365,Z1365⟩,⟨Z2058,Z5491,Z2058,Z2058⟩,⟨(R (R u120 Z2891 120) u128 128),Z6824,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4192 u84 84),Z7774,(R u78 Z720 78)⟩,⟨Z1509,Z4963,Z1509,Z1509⟩,⟨(R u43 Z2252 43),Z5753,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3103 u128 128),Z7104,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3488,(R Z7329 u16 16),(R u1 Z45 1)⟩,⟨Z1076,Z4544,Z1076,Z1076⟩,⟨(R Z1677 u128 128),Z5266,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2518 113),(R Z6274 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z309,Z3686,Z7424,Z309⟩,⟨(R u23 Z1207 23),(R Z4743 u72 72),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R u109 Z1918 109),(R Z5395 u84 84),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2719 113),Z6745,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z3976 u72 72),Z7593,(R Z586 u16 16)⟩,⟨Z1404,(R Z4870 u72 72),Z1404,Z1404⟩,⟨(R Z2097 u72 72),Z5663,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R Z2972 u26 26),Z6854,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u78 Z804 78),Z4246,Z7844,(R u78 Z804 78)⟩,⟨(R (R Z1545 u14 14) u26 26),Z5007,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2308 45),Z5776,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 Z3171 64),Z7133,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3542,(R Z7348 u16 16),(R u65 Z115 65)⟩,⟨Z1110,Z4578,Z1110,Z1110⟩,⟨Z1772,Z5289,Z1772,Z1772⟩,⟨(R u113 Z2550 113),Z6426,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3735,Z7459,(R (R Z377 u6 6) u16 16)⟩,⟨(R u90 Z1281 90),(R Z4781 u72 72),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1981,Z5448,Z1981,Z1981⟩,⟨(R u120 Z2762 120),(R Z6777 u16 16),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z610,(R Z4024 u72 72),Z7644,Z610⟩,⟨Z1432,(R Z4896 u72 72),Z1432,Z1432⟩,⟨Z2206,Z5690,Z2206,Z2206⟩,⟨Z2993,Z7040,Z2993,Z2993⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4296 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u90 (R u78 Z1562 78) 90),Z5029,(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u45 Z2330 45),Z5814,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 Z3252 127),Z7164,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z161,Z3599,(R Z7368 u16 16),Z161⟩,⟨Z1143,Z4623,Z1143,Z1143⟩,⟨(R u107 Z1830 107),(R Z5320 u84 84),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),Z6518,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3800,Z7505,(R Z483 u26 26)⟩,⟨(R u90 Z1344 90),(R Z4805 u72 72),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨Z2022,Z5468,Z2022,Z2022⟩,⟨(R u127 Z2827 127),Z6800,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R u109 Z659 109),Z4076,Z7678,(R u109 Z659 109)⟩,⟨Z1467,(R Z4942 u84 84),Z1467,Z1467⟩,⟨(R u107 Z2233 107),Z5720,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3061,Z7068,Z3061,Z3061⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),Z4348,(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1601,(R Z5198 u84 84),Z1601,Z1601⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5854,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3321,(R Z7294 u16 16),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,(R Z7316 u16 16),(R u65 Z28 65)⟩,⟨Z1005,Z4508,Z1005,Z1005⟩,⟨Z1653,Z5250,Z1653,Z1653⟩,⟨(R u113 Z2506 113),Z6154,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3654,Z7407,(R u65 Z232 65)⟩,⟨(R u23 Z1168 23),Z4700,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1881,(R Z5377 u84 84),Z1881,Z1881⟩,⟨(R u120 Z2666 120),Z6733,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u107 Z545 107),Z3862,Z7558,(R u107 Z545 107)⟩,⟨Z1383,(R Z4854 u72 72),Z1383,Z1383⟩,⟨Z2067,Z5497,Z2067,Z2067⟩,⟨(R u49 Z2902 49),Z6839,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z748 u16 16),Z4208,Z7779,(R Z748 u16 16)⟩,⟨Z1515,Z4993,Z1515,Z1515⟩,⟨(R u107 Z2272 107),Z5758,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7110,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3495,(R Z7334 u16 16),(R u65 Z65 65)⟩,⟨(R Z1091 u87 87),Z4554,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5271,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,Z6334,Z2522,Z2522⟩⟩,⟨⟨Z344,Z3707,Z7429,Z344⟩,⟨Z1215,(R Z4748 u72 72),Z1215,Z1215⟩,⟨Z1939,(R Z5401 u84 84),Z1939,Z1939⟩,⟨Z2731,(R Z6764 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z590 u16 16),(R Z3990 u72 72),Z7599,(R Z590 u16 16)⟩,⟨Z1410,(R Z4876 u72 72),Z1410,Z1410⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5667,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u90 Z2979 90),Z6863,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z810,(R Z4266 u84 84),Z810,Z810⟩,⟨Z1549,Z5013,Z1549,Z1549⟩,⟨(R u109 Z2314 109),Z5786,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3183,Z7139,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R Z7354 u16 16),(R u65 Z125 65)⟩,⟨Z1122,Z4590,Z1122,Z1122⟩,⟨Z1780,Z5296,Z1780,Z1780⟩,⟨(R u113 Z2554 113),Z6442,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3759,Z7479,(R u1 Z414 1)⟩,⟨(R u90 Z1287 90),(R (R Z4789 u72 72) u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u70 Z1988 70),Z5454,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u120 Z2772 120),Z6783,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z614,(R Z4032 u72 72),Z7648,Z614⟩,⟨(R Z1439 u26 26),Z4925,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2214 43),Z5700,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3028 107),(R Z7054 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z904 u26 26),Z4322,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1572,Z5034,Z1572,Z1572⟩,⟨(R u45 Z2335 45),Z5821,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R u127 (R Z3261 u111 111) 127) u128 128),(R Z7175 u16 16),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R (R u127 (R Z3261 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z167,Z3613,(R Z7378 u16 16),Z167⟩,⟨(R u23 Z1152 23),Z4630,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1849,(R Z5325 u84 84),Z1849,Z1849⟩,⟨(R u113 Z2614 113),Z6546,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u90 Z488 90),Z3814,Z7522,(R u90 Z488 90)⟩,⟨(R u90 Z1349 90),(R Z4810 u72 72),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2038,Z5474,Z2038,Z2038⟩,⟨(R u120 Z2870 120),Z6806,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4084,Z7737,(R u78 (R u70 Z699 70) 78)⟩,⟨Z1475,(R Z4946 u84 84),Z1475,Z1475⟩,⟨(R u107 Z2240 107),Z5726,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u64 Z3070 64),Z7078,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z988 u87 87),Z4352,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u127 Z1608 127),(R Z5202 u84 84),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u64 Z2449 64),Z5903,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3326,(R Z7298 u16 16),Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3357,(R Z7303 u16 16),(R u1 Z12 1)⟩,⟨Z994,Z4470,Z994,Z994⟩,⟨Z1625,Z5212,Z1625,Z1625⟩,⟨(R (R Z2482 u111 111) u128 128),Z5994,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3618,(R Z7388 u16 16),(R (R Z190 u72 72) u84 84)⟩,⟨(R u23 Z1157 23),Z4650,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z1859,(R Z5361 u84 84),Z1859,Z1859⟩,⟨Z2636,Z6581,Z2636,Z2636⟩⟩,⟨⟨(R u78 Z498 78),Z3842,Z7529,(R u78 Z498 78)⟩,⟨(R u90 Z1354 90),(R Z4841 u72 72),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R Z2048 u111 111),Z5481,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u120 Z2879 120),Z6813,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u78 Z710 78),Z4102,Z7754,(R u78 Z710 78)⟩,⟨Z1493,Z4955,Z1493,Z1493⟩,⟨(R u43 Z2245 43),Z5736,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3093,Z7092,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,(R Z7322 u16 16),(R u65 Z34 65)⟩,⟨Z1010,Z4524,Z1010,Z1010⟩,⟨Z1665,Z5258,Z1665,Z1665⟩,⟨(R u113 Z2511 113),Z6218,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3674,Z7414,(R u78 (R u70 Z282 70) 78)⟩,⟨(R u23 Z1173 23),(R Z4734 u72 72),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1886,(R Z5384 u84 84),Z1886,Z1886⟩,⟨(R u49 Z2688 49),Z6738,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3875,Z7571,(R u107 Z556 107)⟩,⟨Z1392,(R Z4861 u72 72),Z1392,Z1392⟩,⟨(R u120 Z2078 120),Z5654,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u113 Z2937 113),Z6846,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z764,Z4220,Z7788,Z764⟩,⟨Z1523,Z4999,Z1523,Z1523⟩,⟨(R u107 Z2277 107),Z5765,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u127 (R u109 Z3145 109) 127),Z7119,(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R Z7339 u16 16),(R u65 Z70 65)⟩,⟨Z1097,Z4562,Z1097,Z1097⟩,⟨Z1754,Z5278,Z1754,Z1754⟩,⟨(R u49 Z2527 49),Z6394,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3716,Z7449,(R (R Z351 u72 72) u87 87)⟩,⟨Z1254,(R Z4773 u72 72),Z1254,Z1254⟩,⟨(R Z1965 u6 6),(R Z5410 u84 84),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2753,(R Z6769 u16 16),Z2753,Z2753⟩⟩,⟨⟨Z597,(R Z4008 u72 72),Z7608,Z597⟩,⟨Z1419,(R Z4884 u72 72),Z1419,Z1419⟩,⟨Z2176,Z5675,Z2176,Z2176⟩,⟨Z2986,Z6870,Z2986,Z2986⟩⟩,⟨⟨Z822,(R Z4276 u84 84),Z822,Z822⟩,⟨(R u78 Z1555 78),Z5019,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2323 109),Z5797,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3205 u128 128),Z7146,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨Z139,Z3582,(R Z7360 u16 16),Z139⟩,⟨(R u70 Z1131 70),Z4602,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u43 Z1801 43),Z5305,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2574,Z6478,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z449 65),Z3764,Z7492,(R u65 Z449 65)⟩,⟨(R u90 Z1337 90),(R (R Z4794 u72 72) u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2002,Z5459,Z2002,Z2002⟩,⟨Z2785,Z6789,Z2785,Z2785⟩⟩,⟨⟨(R u45 Z634 45),(R Z4042 u72 72),Z7654,(R u45 Z634 45)⟩,⟨Z1449,Z4931,Z1449,Z1449⟩,⟨(R u43 Z2224 43),Z5711,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3041 107),(R Z7060 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u90 Z926 90),Z4334,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1578,Z5045,Z1578,Z1578⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5830,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 Z3280 64),(R Z7183 u16 16),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,(R Z7308 u16 16),(R u65 Z21 65)⟩,⟨Z998,Z4480,Z998,Z998⟩,⟨Z1630,Z5216,Z1630,Z1630⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z6106 u16 16),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨Z194,Z3635,Z7398,Z194⟩,⟨(R u23 Z1161 23),Z4666,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1867,(R Z5368 u84 84),Z1867,Z1867⟩,⟨(R Z2651 u56 56),Z6590,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3848,Z7534,(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1359 90),(R Z4846 u72 72),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨Z2053,Z5486,Z2053,Z2053⟩,⟨(R (R u120 Z2888 120) u128 128),Z6820,(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4114,Z7771,(R u78 (R u70 Z714 70) 78)⟩,⟨Z1505,Z4959,Z1505,Z1505⟩,⟨(R u43 Z2249 43),Z5744,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3100 u128 128),Z7099,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,(R Z7326 u16 16),(R u1 Z39 1)⟩,⟨Z1051,Z4534,Z1051,Z1051⟩,⟨(R Z1674 u128 128),Z5262,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2515 113),(R Z6253 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3682,Z7419,(R (R u70 Z296 70) u72 72)⟩,⟨(R u23 Z1203 23),(R Z4740 u72 72),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1890,(R Z5390 u84 84),Z1890,Z1890⟩,⟨(R u113 Z2713 113),Z6742,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z565,Z3888,Z7576,Z565⟩,⟨Z1397,(R Z4866 u72 72),Z1397,Z1397⟩,⟨(R u120 Z2087 120),Z5658,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R Z2968 u26 26),Z6851,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R Z774 u111 111),Z4234,Z7797,(R Z774 u111 111)⟩,⟨(R Z1541 u26 26),Z5004,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2299 45),Z5771,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3158,Z7130,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3538,(R Z7344 u16 16),(R u1 Z91 1)⟩,⟨Z1104,Z4569,Z1104,Z1104⟩,⟨Z1769,Z5285,Z1769,Z1769⟩,⟨(R u49 Z2531 49),Z6414,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z363,Z3722,Z7456,Z363⟩,⟨(R Z1276 u26 26),(R Z4777 u72 72),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u70 Z1973 70),Z5445,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R Z2757 u56 56),(R Z6774 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z607,(R Z4018 u72 72),Z7628,Z607⟩,⟨Z1423,(R Z4891 u72 72),Z1423,Z1423⟩,⟨Z2202,Z5682,Z2202,Z2202⟩,⟨(R u90 Z2990 90),Z6875,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4288 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u78 Z1559 78),Z5024,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2327 109),Z5805,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3209,Z7152,Z3209,Z3209⟩⟩⟩,⟨⟨⟨Z158,Z3594,(R Z7365 u16 16),Z158⟩,⟨(R u70 Z1137 70),Z4616,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u107 Z1819 107),(R Z5317 u84 84),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2578 49),Z6506,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z474,Z3794,Z7502,Z474⟩,⟨(R u90 Z1341 90),(R Z4802 u72 72),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2018,Z5465,Z2018,Z2018⟩,⟨(R u127 (R u120 Z2818 120) 127),Z6796,(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4062,Z7658,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1458,(R Z4937 u84 84),Z1458,Z1458⟩,⟨(R u107 Z2229 107),Z5717,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3053 64),(R Z7064 u16 16),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u23 Z941 23),Z4342,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u23 Z1586 23),(R Z5193 u84 84),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2363 109),Z5844,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3317,Z7229,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,(R Z7312 u16 16),(R u65 Z25 65)⟩,⟨Z1002,Z4502,Z1002,Z1002⟩,⟨(R u64 Z1643 64),Z5247,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2496 49),Z6130,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3651,Z7403,(R u70 (R u65 Z226 65) 70)⟩,⟨(R u23 Z1165 23),Z4686,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z1877,(R Z5374 u84 84),Z1877,Z1877⟩,⟨(R u120 Z2660 120),Z6682,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u43 Z522 43),Z3859,Z7541,(R u43 Z522 43)⟩,⟨Z1366,(R Z4851 u72 72),Z1366,Z1366⟩,⟨Z2060,Z5492,Z2060,Z2060⟩,⟨(R (R u120 Z2892 120) u128 128),Z6825,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨Z724,Z4194,Z7776,Z724⟩,⟨Z1510,Z4964,Z1510,Z1510⟩,⟨(R u107 Z2269 107),Z5754,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3104 u128 128),Z7105,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3489,(R Z7330 u16 16),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1077,Z4546,Z1077,Z1077⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5268,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2519 113),Z6298,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3688,Z7425,(R u23 Z310 23)⟩,⟨(R u23 Z1209 23),(R Z4744 u72 72),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R u109 Z1924 109),(R Z5397 u84 84),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2720 113),(R Z6748 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z3984 u72 72),Z7595,(R Z587 u16 16)⟩,⟨Z1407,(R Z4871 u72 72),Z1407,Z1407⟩,⟨Z2102,Z5664,Z2102,Z2102⟩,⟨Z2973,Z6856,Z2973,Z2973⟩⟩,⟨⟨(R u78 Z806 78),Z4248,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u90 Z1546 90),Z5009,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u45 Z2310 45),Z5777,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3173 64),Z7134,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3546,(R Z7349 u16 16),(R u65 Z116 65)⟩,⟨Z1113,Z4580,Z1113,Z1113⟩,⟨Z1774,Z5290,Z1774,Z1774⟩,⟨(R u113 Z2551 113),Z6430,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3737,Z7463,(R Z378 u16 16)⟩,⟨(R u90 Z1283 90),(R Z4782 u72 72),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u70 Z1982 70),Z5449,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2763 120),Z6779,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z611,(R Z4026 u72 72),Z7645,Z611⟩,⟨Z1433,(R Z4901 u72 72),Z1433,Z1433⟩,⟨(R u43 Z2210 43),Z5691,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2999,Z7041,Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4302 u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u90 Z1563 90),Z5030,(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 Z2331 45),Z5817,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 Z3255 127),Z7168,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z164,Z3601,(R Z7370 u16 16),Z164⟩,⟨(R u23 Z1149 23),Z4624,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1833,(R Z5321 u84 84),Z1833,Z1833⟩,⟨(R u113 Z2603 113),Z6526,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3810,Z7506,(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1346 90),(R Z4806 u72 72),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨Z2026,Z5470,Z2026,Z2026⟩,⟨(R u127 Z2830 127),Z6801,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R u109 Z660 109),Z4078,Z7680,(R u109 Z660 109)⟩,⟨Z1468,(R Z4943 u84 84),Z1468,Z1468⟩,⟨(R u107 Z2234 107),Z5722,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 Z3063 64),Z7069,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),Z4349,(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u127 Z1602 127),(R Z5199 u84 84),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5855,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3322,(R Z7295 u16 16),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3433,(R Z7317 u16 16),(R u65 Z29 65)⟩,⟨Z1006,Z4514,Z1006,Z1006⟩,⟨Z1656,Z5252,Z1656,Z1656⟩,⟨(R u113 Z2507 113),Z6162,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3656,Z7408,(R u65 Z233 65)⟩,⟨(R u23 Z1169 23),Z4702,(R u23 Z1169 23),(R u23 Z1169 23)⟩,⟨Z1882,(R Z5379 u84 84),Z1882,Z1882⟩,⟨Z2668,Z6734,Z2668,Z2668⟩⟩,⟨⟨(R u107 Z547 107),Z3863,Z7562,(R u107 Z547 107)⟩,⟨Z1385,(R Z4856 u72 72),Z1385,Z1385⟩,⟨(R Z2072 u56 56),Z5500,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u113 Z2921 113),Z6842,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z749 u16 16),Z4212,Z7782,(R Z749 u16 16)⟩,⟨Z1516,Z4994,Z1516,Z1516⟩,⟨(R u107 Z2273 107),Z5759,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3137 109),Z7111,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3496,(R Z7335 u16 16),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1093,Z4555,Z1093,Z1093⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5272,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),Z6350,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3708,Z7430,(R (R Z347 u72 72) u87 87)⟩,⟨Z1218,(R Z4749 u72 72),Z1218,Z1218⟩,⟨Z1943,(R Z5403 u84 84),Z1943,Z1943⟩,⟨Z2734,(R Z6765 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z591 u16 16),(R Z3992 u72 72),Z7600,(R Z591 u16 16)⟩,⟨Z1411,(R Z4877 u72 72),Z1411,Z1411⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5669,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u90 Z2982 90),Z6864,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z813,(R Z4268 u84 84),Z813,Z813⟩,⟨(R u90 (R u78 Z1551 78) 90),Z5014,(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u109 Z2315 109),Z5790,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3189,Z7140,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R Z7355 u16 16),(R u65 Z126 65)⟩,⟨(R u70 Z1124 70),Z4592,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1781,Z5298,Z1781,Z1781⟩,⟨(R u113 Z2555 113),Z6450,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3760,Z7480,(R u65 Z434 65)⟩,⟨Z1306,(R (R Z4790 u72 72) u84 84),Z1306,Z1306⟩,⟨(R u70 Z1989 70),Z5455,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u120 Z2773 120),Z6784,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z615,(R Z4037 u72 72),Z7649,Z615⟩,⟨(R u90 Z1440 90),Z4926,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2216 43),Z5705,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u127 (R u107 Z3031 107) 127),(R Z7055 u16 16),(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩,⟨⟨(R Z905 u26 26),Z4324,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1573,Z5039,Z1573,Z1573⟩,⟨(R u45 Z2337 45),Z5823,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R Z7176 u16 16),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z176,Z3614,(R Z7379 u16 16),Z176⟩,⟨(R u23 Z1153 23),Z4632,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1850,(R Z5353 u84 84),Z1850,Z1850⟩,⟨(R u113 Z2616 113),Z6554,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3816,Z7523,(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1350 90),(R Z4811 u72 72),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R Z2043 u111 111),Z5475,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u120 Z2872 120),Z6808,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u78 Z700 78),Z4088,Z7738,(R u78 Z700 78)⟩,⟨Z1477,(R Z4947 u84 84),Z1477,Z1477⟩,⟨(R (R u107 Z2241 107) u111 111),Z5729,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u64 Z3071 64),Z7083,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z990,Z4358,Z990,Z990⟩,⟨(R u127 Z1611 127),(R Z5203 u84 84),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u64 Z2452 64),(R Z5965 u16 16),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3327,(R Z7299 u16 16),Z3327,Z3327⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39593 ok39593)
