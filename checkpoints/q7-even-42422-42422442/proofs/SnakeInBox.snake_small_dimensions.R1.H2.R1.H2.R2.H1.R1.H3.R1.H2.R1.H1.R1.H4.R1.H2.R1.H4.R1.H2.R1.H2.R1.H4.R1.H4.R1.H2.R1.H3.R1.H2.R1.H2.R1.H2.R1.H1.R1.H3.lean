import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 765703200144965670) (lf 57349)) (node (lf 10551960982613777367054) (lf 7379472327789397770256) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1663171) (lf 954875276826345512) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 116009617309734) (lf 778271) (lf 778271))) (node (node (lf 40134925950983) (lf 3391803) (lf 130849266188348) (lf 40134925950983)) (node (lf 90067113590792198824411146) (lf 10200875032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13758980235) (lf 8855392014166615818286) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 130856044576830) (lf 15638257831) (lf 15638257831))) (node (node (lf 43433863667727) (lf 3244399) (lf 43433863667727) (lf 43433863667727)) (node (lf 61027123585067) (lf 918828887084204060) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388905489) (lf 123158724870216) (lf 44535388905489) (lf 44535388905489)) (node (lf 110621361578709332567638062) (lf 882780298319200264) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 83417800140907063963435012) (lf 12080930868) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12148056213) (lf 8855211861385427648542) (lf 12148056213) (lf 12148056213)) (node (lf 1777815) (lf 1098994316682887176) (lf 1777815) (lf 1777815)) (node (lf 64329148440629) (lf 738668408241160206) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 1597575) (lf 3473689) (lf 1044928579018031146) (lf 1597575)) (node (lf 1351843) (lf 9371765723749927010320) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 98967589650476) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942147) (lf 122606955495466) (lf 942147) (lf 942147))) (node (node (lf 900799099506311300) (lf 3342661) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8633913990596238000266) (lf 819738703118647320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 112713566560397) (lf 8855337974269622157364) (lf 112713566560397) (lf 112713566560397)) (node (lf 1080992019110461640) (lf 6124949611188743929864) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7600842271574581174410) (lf 3416479) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1071952929991475342) (lf 918833285130780700) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132506252353743) (lf 131955220676686) (lf 132506252353743) (lf 132506252353743)) (node (lf 9372026984762366017742) (lf 6051198665889813790732) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3691192343) (lf 14228676692) (lf 3691192343) (lf 3691192343)) (node (lf 12282290327) (lf 7822257243650597011486) (lf 12282290327) (lf 12282290327)) (node (lf 6510288969) (lf 950367283044712462) (lf 6510288969) (lf 6510288969)) (node (lf 7986896951) (lf 1098956382189109262) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 4630683653) (lf 3260709) (lf 1044932977064558640) (lf 4630683653)) (node (lf 1026915284114751620) (lf 9371864802941729341456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453701) (lf 918828890037256236) (lf 44535120453701) (lf 44535120453701)) (node (lf 1597603) (lf 129756532932656) (lf 1597603) (lf 1597603))) (node (node (lf 11476885643) (lf 3424597) (lf 11476885643) (lf 11476885643)) (node (lf 33538393350157) (lf 954846691940007960) (lf 33538393350157) (lf 33538393350157)) (node (lf 1695823) (lf 102266795671606) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 666607515802435592) (lf 16040943819) (lf 16040943819))) (node (node (lf 10035389090457605750796) (lf 10201096216) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 32439284441139) (lf 1144024264971190300) (lf 32439284441139) (lf 32439284441139)) (node (lf 8855446076609906933904) (lf 139654083887216) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856716849) (lf 747674507984289804) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1261056275853246472) (lf 79167521783824) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 94905178124558541550600218) (lf 131951999451166) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 680011) (lf 122605479116820) (lf 680011) (lf 680011)) (node (lf 16846315707) (lf 1062930883168141332) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2617368583) (lf 3178801) (lf 1062963868517138480) (lf 2617368583)) (node (lf 1035923583015338118) (lf 918817891967795224) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107668906181) (lf 6863008546213539004462) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241445) (lf 122608700391484) (lf 15638241445) (lf 15638241445))) (node (node (lf 95117487743109) (lf 3539297) (lf 95117487743109) (lf 95117487743109)) (node (lf 129753983254668) (lf 86869471903772) (lf 129753983254668) (lf 129753983254668)) (node (lf 8781650092566125297806) (lf 116560715481146) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823949) (lf 8560036922513145774088) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1812111379) (lf 900827138461597726) (lf 1812111379) (lf 1812111379)) (node (lf 33538661834789) (lf 139646433427484) (lf 33538661834789) (lf 33538661834789)) (node (lf 9002984002601856041108) (lf 1004400582565707784) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085498367919587536) (lf 1098955282677366796) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671579283) (lf 711647914015047696) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148527) (lf 900818886352863272) (lf 34638576148527) (lf 34638576148527)) (node (lf 1663131) (lf 116009483092004) (lf 1663131) (lf 1663131)) (node (lf 211114689233008) (lf 1062939679261065252) (lf 211114689233008) (lf 211114689233008))))) (node (node (node (node (lf 155655) (lf 3293455) (lf 801731997163995174) (lf 155655)) (node (lf 999886538786652302) (lf 774698308798349328) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681079912863791333380) (lf 13825065000) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 1044951123167608870) (lf 1826975) (lf 1826975))) (node (node (lf 40134926082057) (lf 3277117) (lf 1062957271447273532) (lf 40134926082057)) (node (lf 90068884532267569981440010) (lf 8264916047727113371672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 123156980039726) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 1062965523690389572) (lf 16577781927) (lf 16577781927))) (node (node (lf 96216999387271) (lf 3178869) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049777679) (lf 11543085084) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192777) (lf 139651399532616) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192090799) (lf 1071931485487333384) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117110136283283) (lf 1144021519950659638) (lf 117110136283283) (lf 117110136283283)) (node (lf 1098977826827436180) (lf 6862972508620426952734) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1827015) (lf 116007872462860) (lf 1827015) (lf 1827015)) (node (lf 13724904574675183108148) (lf 78069352497166) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 1335443) (lf 3391773) (lf 93462649602090) (lf 1335443)) (node (lf 1351717) (lf 7600959357463881646096) (lf 1351717) (lf 1351717)) (node (lf 8412670172895966150788) (lf 100067101294636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 950373881993625642) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3457353) (lf 1138699) (lf 1138699)) (node (lf 33538393350187) (lf 102264782405656) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510062301325) (lf 112162266251316) (lf 121510062301325) (lf 121510062301325)) (node (lf 131957033582792) (lf 7674476113383164837896) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 9346855575561) (lf 3244417) (lf 9346855575561) (lf 9346855575561)) (node (lf 62125695688745) (lf 900819985864507420) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579145) (lf 1008922872817385556) (lf 132505178579145) (lf 132505178579145)) (node (lf 9372026984762097385646) (lf 8707529812508821061644) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12282175639) (lf 16107044931) (lf 12282175639) (lf 12282175639)) (node (lf 12282405017) (lf 8265042151815214858270) (lf 12282405017) (lf 12282405017)) (node (lf 5973286937) (lf 1071979316391034894) (lf 5973286937) (lf 5973286937)) (node (lf 17114783975) (lf 747678906030800916) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 114354578489392) (lf 11074084997)) (node (lf 30239724216359) (lf 8855446040869469945872) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933166948361) (lf 927836089292013612) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852597349) (lf 116010422616114) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944059559941) (lf 3424599) (lf 15944059559941) (lf 15944059559941)) (node (lf 59927477723173) (lf 123155503644696) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929465414) (lf 112162400469046) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9224444023324234301610) (lf 8781316786604770230280) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731956877) (lf 107214061027356) (lf 9731956877) (lf 9731956877)) (node (lf 92487031319405306755432466) (lf 13690830876) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728707) (lf 1004380791356112904) (lf 1728707) (lf 1728707)) (node (lf 7584194641) (lf 765688906628022284) (lf 7584194641) (lf 7584194641))) (node (node (lf 10268876937) (lf 819734300642738192) (lf 10268876937) (lf 10268876937)) (node (lf 137451504287914) (lf 918828887084204072) (lf 137451504287914) (lf 137451504287914)) (node (lf 1827037) (lf 1062965520469164052) (lf 1827037) (lf 1827037)) (node (lf 8523833455) (lf 747687702123823140) (lf 8523833455) (lf 8523833455)))) (node (node (node (lf 9597689991) (lf 3326257) (lf 1071986461069115440) (lf 9597689991)) (node (lf 22542605918217) (lf 10200776728) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035209) (lf 837765196256067630) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 127558314950716) (lf 16443547845) (lf 16443547845))) (node (node (lf 774698310208405636) (lf 3309923) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 26941189349391) (lf 102258474024988) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523156041) (lf 131953878499386) (lf 44535523156041) (lf 44535523156041)) (node (lf 1080994218402152652) (lf 7674611221371986198536) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12013707411) (lf 13087522846) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412517) (lf 900806791724859422) (lf 64324987412517) (lf 64324987412517)) (node (lf 974937) (lf 116007604043784) (lf 974937) (lf 974937)) (node (lf 1990771) (lf 936825693676208140) (lf 1990771) (lf 1990771))) (node (node (lf 12550627467) (lf 837748699420753936) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 954863182198259752) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321741) (lf 1044957720103157796) (lf 6510321741) (lf 6510321741)) (node (lf 3252619) (lf 90164114718756) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 1044926379994873894) (lf 1106053)) (node (lf 1253521) (lf 8264925050528321617936) (lf 1253521) (lf 1253521)) (node (lf 125907840344261) (lf 123153356161064) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101272273) (lf 1071972720931880998) (lf 15101272273) (lf 15101272273))) (node (node (lf 79791760605869319544422404) (lf 3277119) (lf 1062963868517138492) (lf 79791760605869319544422404)) (node (lf 102815948431499) (lf 7600842268271616311320) (lf 102815948431499) (lf 102815948431499)) (node (lf 59928820162573) (lf 9372026949020989390894) (lf 59928820162573) (lf 59928820162573)) (node (lf 66528037642313) (lf 1062977069569114216) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 96217938911371) (lf 3252619) (lf 96217938911371) (lf 96217938911371)) (node (lf 131403384971431) (lf 927837185984806940) (lf 131403384971431) (lf 131403384971431)) (node (lf 101553901283135817486237712) (lf 123158993305676) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 140203907735759) (lf 8560226073697495678984) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 810731505810817156) (lf 13423370312) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437260579116744491030) (lf 9371729702649489375262) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1630359) (lf 950349690858405902) (lf 1630359) (lf 1630359)) (node (lf 134706416615604) (lf 801718803024461838) (lf 134706416615604) (lf 134706416615604)))) (node (node (node (lf 872488965) (lf 3408159) (lf 1062942977796046890) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 900799098364952592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6912860231) (lf 7822257251347178405932) (lf 6912860231) (lf 6912860231)) (node (lf 1990887) (lf 1071979318270083114) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3408207) (lf 2885804043) (lf 2885804043)) (node (lf 24741897609229) (lf 900803496411463704) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 123157382692916) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315742763) (lf 639585917098639368) (lf 7315742763) (lf 7315742763))) (node (node (lf 44531361898505) (lf 878301992559493136) (lf 44531361898505) (lf 44531361898505)) (node (lf 62125695639569) (lf 100063611633692) (lf 62125695639569) (lf 62125695639569)) (node (lf 132505178579089) (lf 139652204838996) (lf 132505178579089) (lf 132505178579089)) (node (lf 7584211053) (lf 738667308863750156) (lf 7584211053) (lf 7584211053))) (node (node (lf 12282224791) (lf 17047249022) (lf 12282224791) (lf 12282224791)) (node (lf 1531963) (lf 112160789856286) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 950350790772703252) (lf 14564368537) (lf 14564368537)) (node (lf 8121147509) (lf 1044916484390125588) (lf 8121147509) (lf 8121147509)))) (node (node (node (lf 13221601413) (lf 3457321) (lf 134148203708464) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 9372026932528314974224) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99135754527527676485877768) (lf 123156845821996) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315693637) (lf 1044957721042681906) (lf 7315693637) (lf 7315693637))) (node (node (lf 42334217805837) (lf 3391835) (lf 42334217805837) (lf 42334217805837)) (node (lf 130303739125925) (lf 139648178307096) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858300559) (lf 123157516910646) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749317144620) (lf 738665108900970504) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 14026940559) (lf 109964249595932) (lf 14026940559) (lf 14026940559)) (node (lf 102816619585683) (lf 116556286296092) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327672045589) (lf 1004392885984198664) (lf 64327672045589) (lf 64327672045589)) (node (lf 7584161841) (lf 801717702841729036) (lf 7584161841) (lf 7584161841))) (node (node (lf 1253513) (lf 1008885487810871312) (lf 1253513) (lf 1253513)) (node (lf 1126002723126591642) (lf 837765192095219752) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810587) (lf 1004393987374891044) (lf 1810587) (lf 1810587)) (node (lf 1148555360443678942) (lf 765702100767555620) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10134610055) (lf 3277107) (lf 1062947375842558002) (lf 10134610055)) (node (lf 57727112241161) (lf 783709901133512728) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 109962840309806) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1892455) (lf 129757338239036) (lf 1892455) (lf 1892455))) (node (node (lf 918828891447050372) (lf 3342697) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 61026184060967) (lf 116553870016540) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412361) (lf 8855355999663247949896) (lf 53331750412361) (lf 53331750412361)) (node (lf 1067481769849749676) (lf 882780298319101960) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1220629) (lf 1597480) (lf 1220629) (lf 1220629)) (node (lf 64325524299797) (lf 1080950779504033822) (lf 64325524299797) (lf 64325524299797)) (node (lf 778311) (lf 950373879711924232) (lf 778311) (lf 778311)) (node (lf 16846332147) (lf 1098955282677465100) (lf 16846332147) (lf 16846332147))) (node (node (lf 10478020865789331144716) (lf 1008885487810969616) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823216672799) (lf 900822184887795752) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241755165) (lf 1071979317867429924) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 1062939679261163556) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3293461) (lf 93462515286058) (lf 1597573)) (node (lf 303139) (lf 9371729694952907980816) (lf 303139) (lf 303139)) (node (lf 125908377247941) (lf 139646433427496) (lf 125908377247941) (lf 125908377247941)) (node (lf 942181) (lf 116009885630506) (lf 942181) (lf 942181))) (node (node (lf 110511187370119) (lf 3195205) (lf 1071984262045827132) (lf 110511187370119)) (node (lf 129205167022219) (lf 98966247473176) (lf 129205167022219) (lf 129205167022219)) (node (lf 100344237589254090412032012) (lf 8264961099116549947444) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807751488355205487820840) (lf 1099008065611399276) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 113811198828687) (lf 3449251) (lf 113811198828687) (lf 113811198828687)) (node (lf 130853629149350) (lf 11677319196) (lf 130853629149350) (lf 130853629149350)) (node (lf 114912858316945) (lf 116562057658446) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203773485231) (lf 8707908112678497615880) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 954862087049461892) (lf 13691805772) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503480342) (lf 6863008537417445982238) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288981) (lf 950357387439915022) (lf 6510288981) (lf 6510288981)) (node (lf 134705476960436) (lf 1044913185855340558) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 1409392645) (lf 3522847) (lf 8707908131370195288106) (lf 1409392645)) (node (lf 125906229502117) (lf 8265060158517142978576) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503843527) (lf 900814491527741484) (lf 15503843527) (lf 15503843527)) (node (lf 1925315) (lf 14965768240) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3211601) (lf 13624254603) (lf 13624254603)) (node (lf 59926403964941) (lf 9371864807339775852568) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707800064226900869260) (lf 12080578612) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16846266603) (lf 6051198663690790535176) (lf 16846266603) (lf 16846266603))) (node (node (lf 44533509398541) (lf 878288798956634136) (lf 44533509398541) (lf 44533509398541)) (node (lf 11216124826914795126800) (lf 1008916274136809500) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 132506252353681) (lf 1144037459111116896) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 8707601870102859120652) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1261021641035644936) (lf 8264825971336519286800) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 33539064422427) (lf 1008893186003435550) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008925627771322520) (lf 950357387842568212) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 8523833403) (lf 9002812830075578630164) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 7231862348606289805445) (lf 3260715) (lf 130849266188336) (lf 7231862348606289805445)) (node (lf 127005875364007) (lf 83565568294936) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614601) (lf 139649520484396) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 1098994319501459506) (lf 6778560549) (lf 6778560549))) (node (node (lf 81000834017453136398098436) (lf 3408225) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 129753983303844) (lf 819741997224149020) (lf 129753983303844) (lf 129753983303844)) (node (lf 131405532717199) (lf 139650191573046) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429734148748914294828) (lf 8707601867903835865096) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 14026940553) (lf 1335324) (lf 14026940553) (lf 14026940553)) (node (lf 8929043885775664726162) (lf 131949449314332) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 1004396184519131144) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 936825693676109836) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269787) (lf 1143993478645252112) (lf 1269787) (lf 1269787)) (node (lf 33538661785629) (lf 1008901980485435432) (lf 33538661785629) (lf 33538661785629)) (node (lf 1728715) (lf 122606552743972) (lf 1728715) (lf 1728715)) (node (lf 8523817073) (lf 90163980402724) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 13356032135) (lf 3408183) (lf 107756703432764) (lf 13356032135)) (node (lf 57727649128457) (lf 954846689523728408) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663051) (lf 8855364992568851546158) (lf 1663051) (lf 1663051)) (node (lf 7449927719) (lf 134155384815676) (lf 7449927719) (lf 7449927719))) (node (node (lf 43431850270727) (lf 3309933) (lf 43431850270727) (lf 43431850270727)) (node (lf 34637770743847) (lf 327708) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750412305) (lf 113263120072776) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826438324303) (lf 1071931485487235080) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190542357) (lf 11678277678) (lf 46731190542357) (lf 46731190542357)) (node (lf 12148170901) (lf 6715389548831227346974) (lf 12148170901) (lf 12148170901)) (node (lf 1777875) (lf 1044957718224109576) (lf 1777875) (lf 1777875)) (node (lf 16846315699) (lf 9003074034455920082956) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478164998020038557708) (lf 1143993478645350416) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 11732696719070564040734) (lf 1080973869248479272) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 123160135106764) (lf 950357389050527782) (lf 123160135106764) (lf 123160135106764)) (node (lf 3293449) (lf 8707800041680603316260) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90117) (lf 3260685) (lf 91263492030502) (lf 90117)) (node (lf 86441664369572064459407374) (lf 7527046280379342618640) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 1080976068271767592) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 122606687076390) (lf 1843423) (lf 1843423))) (node (node (lf 22541666230281) (lf 3506491) (lf 134148203724860) (lf 22541666230281)) (node (lf 90068884532267570048622626) (lf 1143997876691861528) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15772278987) (lf 116559910174766) (lf 15772278987) (lf 15772278987)) (node (lf 16577847527) (lf 130856849883198) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723237347941498886) (lf 3285391) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 61026049810447) (lf 927836086473162780) (lf 61026049810447) (lf 61026049810447)) (node (lf 62128917192781) (lf 1080973869785677896) (lf 62128917192781) (lf 62128917192781)) (node (lf 110621361578709332299202606) (lf 936823494652952584) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 83418980840616371454885892) (lf 13087703092) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16443154597) (lf 774706005379743774) (lf 16443154597) (lf 16443154597)) (node (lf 1728711) (lf 1004392886252634124) (lf 1728711) (lf 1728711)) (node (lf 66528306045013) (lf 747675607495917582) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 1204363) (lf 3490073) (lf 1062942977795948586) (lf 1204363)) (node (lf 1368227) (lf 102264245534736) (lf 1368227) (lf 1368227)) (node (lf 7822338331541218279556) (lf 6863008545114027376684) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 116009885745194) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803497552822404) (lf 3375433) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 8633913991695749628042) (lf 100065759117336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 130305886871693) (lf 900818889574252596) (lf 130305886871693) (lf 130305886871693)) (node (lf 131957033582820) (lf 630578717843881992) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 7600842271574581174406) (lf 3359103) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 26941189365801) (lf 12080021532) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085573265) (lf 9372026966613175435342) (lf 123709085573265) (lf 123709085573265)) (node (lf 9372026984762366017710) (lf 6272559594774731063308) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3691175955) (lf 1080987068958376032) (lf 3691175955) (lf 3691175955)) (node (lf 16577388711) (lf 8264979101420431556638) (lf 16577388711) (lf 16577388711)) (node (lf 8120967257) (lf 1044951121556996110) (lf 8120967257) (lf 8120967257)) (node (lf 8523800631) (lf 6567779561946705330196) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630814725) (lf 3309861) (lf 1062947375842476080) (lf 4630814725)) (node (lf 1026919682161262724) (lf 8855364976076177129488) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 112161729380396) (lf 40136939708425) (lf 40136939708425)) (node (lf 8929278100447367282850) (lf 129757338239024) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 3490133) (lf 13624500363) (lf 13624500363)) (node (lf 59927477755949) (lf 116558433779736) (lf 59927477755949) (lf 59927477755949)) (node (lf 44535523106831) (lf 9371783759039157452854) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943787) (lf 7231790284410349322248) (lf 16040943787) (lf 16040943787))) (node (node (lf 10035389090457605750792) (lf 13087473688) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 92484965266054652776169490) (lf 927853678659469340) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1728595) (lf 17046683768) (lf 1728595) (lf 1728595)) (node (lf 7584194665) (lf 8560036924712169029644) (lf 7584194665) (lf 7584194665))) (node (node (lf 10268893321) (lf 774698303697944592) (lf 10268893321) (lf 10268893321)) (node (lf 102816351084699) (lf 9372026940224896368670) (lf 102816351084699) (lf 102816351084699)) (node (lf 679963) (lf 950367283447365652) (lf 679963) (lf 679963)) (node (lf 16846250171) (lf 1098959680723976212) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4764852231) (lf 3211569) (lf 1062977062656868400) (lf 4764852231)) (node (lf 1035927981061849222) (lf 927825091356753944) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 100067235512366) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 116012436029500) (lf 16443613413) (lf 16443613413))) (node (node (lf 112709673787525) (lf 3162467) (lf 112709673787525) (lf 112709673787525)) (node (lf 1433647) (lf 10603446300) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 1008908579166224442) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057823917) (lf 765686706665242632) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 3422724115) (lf 918841536971112478) (lf 3422724115) (lf 3422724115)) (node (lf 33538661834773) (lf 17046683676) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002017000365523092) (lf 74772361216008) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507124990160) (lf 8707664920497642422284) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10671579275) (lf 86871082516496) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148511) (lf 1080962874132037672) (lf 34638576148511) (lf 34638576148511)) (node (lf 2056347) (lf 122606552858660) (lf 2056347) (lf 2056347)) (node (lf 3162371) (lf 1098968476816900132) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3375377) (lf 91263626346534) (lf 155659)) (node (lf 1302681) (lf 94567664025616) (lf 1302681) (lf 1302681)) (node (lf 97926681115941660810297348) (lf 1008922871206674472) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 1044957720237375526) (lf 1843297) (lf 1843297))) (node (node (lf 79790579942186610048679940) (lf 3309885) (lf 1071964470836232252) (lf 79790579942186610048679940)) (node (lf 102816082665643) (lf 94568200896536) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 9371954891426951331886) (lf 42336231399437) (lf 42336231399437)) (node (lf 15503777959) (lf 1071972722945146948) (lf 15503777959) (lf 15503777959))) (node (node (lf 113809185431687) (lf 3228021) (lf 113809185431687) (lf 113809185431687)) (node (lf 61027123585039) (lf 1144008871808172060) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750363153) (lf 8855365009061525962828) (lf 53331750363153) (lf 53331750363153)) (node (lf 140203907735783) (lf 1098953083654209544) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108257235077) (lf 12483584058) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 7822203200455068467230) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 122604942229516) (lf 2023647) (lf 2023647)) (node (lf 13724918087123332661300) (lf 78069486714894) (lf 13724918087123332661300) (lf 13724918087123332661300)))) (node (node (node (lf 1597587) (lf 3440925) (lf 882798990016872490) (lf 1597587)) (node (lf 29140078370853) (lf 7822320286348798918672) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630279) (lf 7379535393577343860780) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 1044951123436044330) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3375437) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131661) (lf 9371783742546483036184) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 113261777895476) (lf 130306155323533) (lf 130306155323533)) (node (lf 131957033566408) (lf 8559919828922833928200) (lf 131957033566408) (lf 131957033566408))) (node (node (lf 26939175854093) (lf 107212047613968) (lf 26939175854093) (lf 26939175854093)) (node (lf 62125695688721) (lf 918834384642424860) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912724066449) (lf 123159530176596) (lf 114912724066449) (lf 114912724066449)) (node (lf 9372022478413690945710) (lf 6272631652368769122316) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671546515) (lf 16107724912) (lf 10671546515) (lf 10671546515)) (node (lf 1499289) (lf 8855337962174994251806) (lf 1499289) (lf 1499289)) (node (lf 8120901657) (lf 1098994317085540366) (lf 8120901657) (lf 8120901657)) (node (lf 17114783927) (lf 765693303735009300) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 127550328635440) (lf 13221568645)) (node (lf 56628540153895) (lf 1008885489422041104) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259970569) (lf 113261241024556) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047258181) (lf 122607492382770) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957921293) (lf 3473751) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403915789) (lf 131951596797976) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 113261912113206) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1941613) (lf 9002677715489687502856) (lf 1941613) (lf 1941613))) (node (node (lf 114908697059469) (lf 100066497314844) (lf 114908697059469) (lf 114908697059469)) (node (lf 102816619602099) (lf 1080977167783411740) (lf 102816619602099) (lf 102816619602099)) (node (lf 1990867) (lf 950340894362599432) (lf 1990867) (lf 1990867)) (node (lf 7584194609) (lf 7231889365801174908940) (lf 7584194609) (lf 7584194609))) (node (node (lf 1253525) (lf 900799095143366672) (lf 1253525) (lf 1253525)) (node (lf 137451504287898) (lf 94566053412904) (lf 137451504287898) (lf 137451504287898)) (node (lf 1810643) (lf 1071972719723921428) (lf 1810643) (lf 1810643)) (node (lf 8523735103) (lf 8560036937906308562980) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 10134560903) (lf 3162419) (lf 1099008059235991600) (lf 10134560903)) (node (lf 57727112241189) (lf 711652306692849688) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906121) (lf 102266258800686) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 129749620514876) (lf 16443547813) (lf 16443547813))) (node (node (lf 918813498284261508) (lf 3178857) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 61026184060971) (lf 109955994943516) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750412365) (lf 12483231802) (lf 53331750412365) (lf 53331750412365)) (node (lf 1080994218402152620) (lf 8560054936911655288840) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013723795) (lf 1144021518340046878) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412501) (lf 927828389891735582) (lf 64324987412501) (lf 64324987412501)) (node (lf 729111) (lf 122604673810440) (lf 729111) (lf 729111)) (node (lf 8255348851) (lf 1044912086343712780) (lf 8255348851) (lf 8255348851))) (node (node (lf 837756402512576650) (lf 900799095143464976) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705567) (lf 1008906378532012072) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321693) (lf 1062965521542905892) (lf 6510321693) (lf 6510321693)) (node (lf 3285391) (lf 882795691481989156) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3522833) (lf 1062940778772791334) (lf 1138821)) (node (lf 1843353) (lf 8855220860888101011472) (lf 1843353) (lf 1843353)) (node (lf 112713432342661) (lf 15033172008) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714764496) (lf 1071979318001647654) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 79791760605869320014209030) (lf 3350935) (lf 1071971067906097212) (lf 79791760605869320014209030)) (node (lf 129205167038635) (lf 8264925054926368129048) (lf 129205167038635) (lf 129205167038635)) (node (lf 51132458639373) (lf 11677925422) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528037642281) (lf 1071984268823871592) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 96217938911367) (lf 3375481) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384971407) (lf 1008901980485435420) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912858317001) (lf 131955086458956) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735727) (lf 8707800026287440527368) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 954846693886673028) (lf 954875284275494988) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512784544503578662) (lf 8264952079822667284510) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 2023575) (lf 950350790370050062) (lf 2023575) (lf 2023575)) (node (lf 134706416484532) (lf 78069486813198) (lf 134706416484532) (lf 134706416484532)))) (node (node (node (lf 1409359877) (lf 3440927) (lf 1071950177185005610) (lf 1409359877)) (node (lf 88255274414891845003001860) (lf 109960827043856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893181639) (lf 102266124582956) (lf 13893181639) (lf 13893181639)) (node (lf 1892547) (lf 1098994318964588586) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3440975) (lf 9597722763) (lf 9597722763)) (node (lf 59926403964965) (lf 109961363914776) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306960629901) (lf 9371954894725486215220) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449960491) (lf 639585917903945736) (lf 7449960491) (lf 7449960491))) (node (node (lf 44533509398543) (lf 1080971122617221136) (lf 44533509398543) (lf 44533509398543)) (node (lf 11215841098488869093392) (lf 12214255644) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132506252353737) (lf 1080987063925211232) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 7231862344203410636812) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282159239) (lf 684626310076760080) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399027) (lf 113260301500446) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272265) (lf 1004393986301149204) (lf 15101272265) (lf 15101272265)) (node (lf 8121131113) (lf 1062930883168043028) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 107756703432752) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 9664659472) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485861384) (lf 1080958476622889004) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7315693605) (lf 1062965522482430002) (lf 7315693605) (lf 7315693605))) (node (node (lf 80999653353768227677749252) (lf 3539291) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 86864103194652) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967751) (lf 9371954895824997842998) (lf 131405666967751) (lf 131405666967751)) (node (lf 110016382146554406048989228) (lf 738665109706276872) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731940489) (lf 116561319460892) (lf 9731940489) (lf 9731940489)) (node (lf 133603213631667) (lf 14227767324) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327135043605) (lf 950350789967396872) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 76969840869388) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877001) (lf 1080943082922541072) (lf 14563877001) (lf 14563877001)) (node (lf 33539064504365) (lf 900815587817930792) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827019) (lf 950352990869733412) (lf 1827019) (lf 1827019)) (node (lf 140204511772894) (lf 7674611236765148987428) (lf 140204511772894) (lf 140204511772894)))) (node (node (node (lf 11208351879) (lf 3391797) (lf 1071954575231516722) (lf 11208351879)) (node (lf 26940786647049) (lf 819738698689347608) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262138234951729288) (lf 112161863598126) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449944167) (lf 130856044576828) (lf 7449944167) (lf 7449944167))) (node (node (lf 918828891648401540) (lf 3178861) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 34637904994319) (lf 123151745089564) (lf 34637904994319) (lf 34637904994319)) (node (lf 62127843434569) (lf 112163608428616) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994217999302828) (lf 936823494652854280) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 15944596496403) (lf 11544059948) (lf 15944596496403) (lf 15944596496403)) (node (lf 64324987297813) (lf 86869471985694) (lf 64324987297813) (lf 64324987297813)) (node (lf 581655) (lf 936823495659749384) (lf 581655) (lf 581655)) (node (lf 16443662515) (lf 936825693676224524) (lf 16443662515) (lf 16443662515))) (node (node (lf 10478164980977407000588) (lf 1080943082922639376) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216607263) (lf 12482723880) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101305045) (lf 950352991003951142) (lf 15101305045) (lf 15101305045)) (node (lf 3547567) (lf 1071946878650122276) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3375385) (lf 93462649503786) (lf 1138823)) (node (lf 319523) (lf 98965710602256) (lf 319523) (lf 319523)) (node (lf 117111747289221) (lf 17046683688) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 122606955397162) (lf 876647) (lf 876647))) (node (node (lf 110510650499205) (lf 3227973) (lf 1071986461069115452) (lf 110510650499205)) (node (lf 6862972516324592599178) (lf 9371756720948718764056) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100344827939109294114947084) (lf 100067638165556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 1099009165123027054) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 6420178585566483398790) (lf 3506553) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1071952929991475342) (lf 1144009971319816220) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 123709085573321) (lf 1008919574282502222) (lf 123709085573321) (lf 123709085573321)) (node (lf 140203773452495) (lf 639588116121894924) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 954862087250813060) (lf 13825761358) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12282388647) (lf 8264961087021922041886) (lf 12282388647) (lf 12282388647)) (node (lf 5973385289) (lf 116008006680590) (lf 5973385289) (lf 5973385289)) (node (lf 2023543) (lf 1062927584633257998) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 9003074050948594499626) (lf 2483134469)) (node (lf 125905692565637) (lf 8855355968876922372112) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893165191) (lf 109962706092076) (lf 13893165191) (lf 13893165191)) (node (lf 1925283) (lf 14965784624) (lf 1925283) (lf 1925283))) (node (node (lf 10403045515) (lf 3244369) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350181) (lf 8265069170114444247064) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132620) (lf 139650057355316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726091) (lf 6124985639985762959368) (lf 15906726091) (lf 15906726091))) (node (node (lf 44533509398537) (lf 107212584583192) (lf 44533509398537) (lf 44533509398537)) (node (lf 11216124826914795094032) (lf 1080973869248479260) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8265082710607389065360) (lf 139653010145376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856913457) (lf 8781388846397831544844) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573011789929414664) (lf 684626316250775568) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 67624059232299) (lf 123155906297886) (lf 67624059232299) (lf 67624059232299)) (node (lf 761931) (lf 116008409333780) (lf 761931) (lf 761931)) (node (lf 17114816755) (lf 81368021696532) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1105927) (lf 3309867) (lf 134148203724848) (lf 1105927)) (node (lf 127005338427527) (lf 783709901133414424) (lf 127005338427527) (lf 127005338427527)) (node (lf 128106595147913) (lf 6715425586424339398702) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906709733) (lf 1099000916571226162) (lf 15906709733) (lf 15906709733))) (node (node (lf 95117487743115) (lf 3440993) (lf 95117487743115) (lf 95117487743115)) (node (lf 1062944631225090188) (lf 918821190502694940) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131405532684431) (lf 109963645616186) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057873101) (lf 747672308155727880) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 936828446616682632) (lf 548892) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8929061900174174208146) (lf 16107044892) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9003002018649834406084) (lf 116007603929096) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 1044912086343614476) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080612379) (lf 6346391609265000529936) (lf 2080612379) (lf 2080612379)) (node (lf 11658617006051033448476) (lf 11677319208) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 2056403) (lf 950357388916310052) (lf 2056403) (lf 2056403)) (node (lf 8523817057) (lf 90164114620452) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 7305658333200028598407) (lf 3424567) (lf 114354578505788) (lf 7305658333200028598407)) (node (lf 10920940892388331929608) (lf 1008889885857480728) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 5302231115) (lf 927837188803641390) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 122608700391486) (lf 16040927463) (lf 16040927463))) (node (node (lf 25840603766799) (lf 3342701) (lf 25840603766799) (lf 25840603766799)) (node (lf 25841409253391) (lf 139646432772124) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843434513) (lf 116561655005256) (lf 62127843434513) (lf 62127843434513)) (node (lf 69826438094895) (lf 801715504489578504) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 46732801155093) (lf 11677491246) (lf 46732801155093) (lf 46732801155093)) (node (lf 16443154611) (lf 7379472335485979164702) (lf 16443154611) (lf 16443154611)) (node (lf 1827033) (lf 1062965519663857672) (lf 1827033) (lf 1827033)) (node (lf 9224480056519836713138) (lf 666610814203101198) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 6420241635954756255760) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 109959216431144) (lf 565315) (lf 565315)) (node (lf 794719) (lf 1004400584578973734) (lf 794719) (lf 794719)) (node (lf 3326217) (lf 8707908128071660404772) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 155653) (lf 3293453) (lf 91263626248230) (lf 155653)) (node (lf 10671579287) (lf 7600833256674315042832) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 13690830888) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 950367284655325222) (lf 1827023) (lf 1827023))) (node (node (lf 40133852274697) (lf 3178813) (lf 936856480001851452) (lf 40133852274697)) (node (lf 90068884478223274941366282) (lf 7379472332187444281368) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893197963) (lf 8855446057362144362542) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 134155384815678) (lf 16040911047) (lf 16040911047))) (node (node (lf 96216999387275) (lf 3342703) (lf 96216999387275) (lf 96216999387275)) (node (lf 34637770711055) (lf 954857684640038940) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750395921) (lf 131954818023496) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203907735787) (lf 1044909887320457224) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 83418980840616371656237060) (lf 12215148598) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16443154581) (lf 94568603549726) (lf 16443154581) (lf 16443154581)) (node (lf 2023635) (lf 950352989259120652) (lf 2023635) (lf 2023635)) (node (lf 66528305913909) (lf 8781397854696597929998) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1335435) (lf 3522841) (lf 1098971775351783466) (lf 1335435)) (node (lf 1400995) (lf 9371783738148436525072) (lf 1400995) (lf 1400995)) (node (lf 8412634141899923931268) (lf 7600878308063751618604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 122606955511850) (lf 1892581) (lf 1892581))) (node (node (lf 900803498022609030) (lf 3408201) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1417261) (lf 9371765728147973521432) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 109963242962996) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080992019110461640) (lf 630578718649188360) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7600842271574514024582) (lf 3383707) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 26941189365777) (lf 1144013269854748700) (lf 26941189365777) (lf 26941189365777)) (node (lf 132505178595473) (lf 13825409102) (lf 132505178595473) (lf 132505178595473)) (node (lf 8855513644349823500462) (lf 666609713886167052) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3691241495) (lf 15033720928) (lf 3691241495) (lf 3691241495)) (node (lf 1107986125593821334) (lf 102265185058846) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288921) (lf 1044957718626762766) (lf 6510288921) (lf 6510288921)) (node (lf 17114783987) (lf 738671706776043540) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 9463472261) (lf 3326245) (lf 4161241136) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 113259361976336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874309) (lf 9371864818334892130348) (lf 57729796874309) (lf 57729796874309)) (node (lf 1876069) (lf 130856849883184) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3539285) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59926672416781) (lf 9371900836136794882072) (lf 59926672416781) (lf 59926672416781)) (node (lf 61028331806735) (lf 8265042165009354391606) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 7674512142180183867400) (lf 16846250155) (lf 16846250155))) (node (node (lf 10035389090457605734408) (lf 107212987154460) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 92487031319406406334308386) (lf 1080976068271767580) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 696403) (lf 1004379691844468744) (lf 696403) (lf 696403)) (node (lf 62129722695761) (lf 765688905688498188) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1253527) (lf 783705503086903312) (lf 1253527) (lf 1253527)) (node (lf 138001260109995) (lf 10604183582) (lf 138001260109995) (lf 138001260109995)) (node (lf 614427) (lf 1044951121959649300) (lf 614427) (lf 614427)) (node (lf 1144052310303654074) (lf 6272640672762163413028) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 2617434119) (lf 3244337) (lf 1071984262045827120) (lf 2617434119)) (node (lf 8486322024707295297670) (lf 1080947480969052184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668971721) (lf 9371765740242601426990) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676933) (lf 122609505796156) (lf 15906676933) (lf 15906676933))) (node (node (lf 112711552868493) (lf 3195235) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941189349415) (lf 95660598951964) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092016033906830) (lf 123157785346106) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057627309) (lf 765686707470549000) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10134659219) (lf 954870333990141982) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299827) (lf 783713199668396062) (lf 64325524299827) (lf 64325524299827)) (node (lf 729171) (lf 116007604027400) (lf 729171) (lf 729171)) (node (lf 132507124957392) (lf 76969975185420) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12550660251) (lf 9371657637358869921808) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705591) (lf 98964099989544) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224371956932425629850) (lf 950367284521107492) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3187075) (lf 801730897652367396) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548875) (lf 3408145) (lf 882796790993616934) (lf 548875)) (node (lf 1302673) (lf 7379481334988652527632) (lf 1302673) (lf 1302673)) (node (lf 97926681115943859833552900) (lf 14227767336) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 1062965521677123622) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 79791760533807327459983364) (lf 3326269) (lf 1098986069003108412) (lf 79791760533807327459983364)) (node (lf 96218878664843) (lf 6862972505321892069400) (lf 96218878664843) (lf 96218878664843)) (node (lf 59928820162629) (lf 1080959576134516782) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 1098994320709419076) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113810124972175) (lf 3277173) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943850287122137102) (lf 900815587817930780) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843385361) (lf 113263388508236) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192058063) (lf 936823494652968968) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 117110136316053) (lf 13087752250) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307680295) (lf 8855220868584682405918) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826967) (lf 1044957718492545036) (lf 1826967) (lf 1826967)) (node (lf 134705544077493) (lf 936826793187737614) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 7158066364012550996100) (lf 3522845) (lf 936842186350624810) (lf 7158066364012550996100)) (node (lf 88253503491431971867082756) (lf 8265042144118633463824) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5302198343) (lf 7527109346167288709164) (lf 5302198343) (lf 5302198343)) (node (lf 1876131) (lf 1062965521945559082) (lf 1876131) (lf 1876131))) (node (node (lf 2885787659) (lf 3391821) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416811) (lf 7822320290746845429784) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306960629957) (lf 116560312827956) (lf 130306960629957) (lf 130306960629957)) (node (lf 1925227) (lf 5460875831733246869512) (lf 1925227) (lf 1925227))) (node (node (lf 44531361898509) (lf 878288798419763216) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941055115281) (lf 927841584031383580) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353741) (lf 131955623329876) (lf 132506252353741) (lf 132506252353741)) (node (lf 1974385) (lf 738667307924226060) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 1335416) (lf 12282159251) (lf 12282159251)) (node (lf 1482905) (lf 900806794946347038) (lf 1482905) (lf 1482905)) (node (lf 15101272277) (lf 950349691261059092) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 765693304540315668) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 10000375941) (lf 3260711) (lf 129749620326448) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 123154966773776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874249) (lf 8265096202707324796972) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047258149) (lf 950367285460631602) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143965709) (lf 3539287) (lf 42333143965709) (lf 42333143965709)) (node (lf 59927477723149) (lf 9372026936926361485336) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929465358) (lf 116560447045686) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722466349) (lf 6125057697579801018376) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956873) (lf 107214597963804) (lf 9731956873) (lf 9731956873)) (node (lf 102816485367955) (lf 113257751363612) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728659) (lf 1004384089891045384) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 8707628891700623392780) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268876937) (lf 918813493921284112) (lf 10268876937) (lf 10268876937)) (node (lf 137451504222362) (lf 11543085096) (lf 137451504222362) (lf 137451504222362)) (node (lf 1810635) (lf 1098994317488193556) (lf 1810635) (lf 1810635)) (node (lf 115457101795695841518534718) (lf 765702099828031524) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208302727) (lf 3195187) (lf 97860696113202) (lf 11208302727)) (node (lf 26940786663433) (lf 711652312061558808) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769540) (lf 9371783754641110941742) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 129756532932668) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046280383705464964) (lf 3211625) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994343) (lf 112155286634524) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434573) (lf 139650460008506) (lf 62127843434573) (lf 62127843434573)) (node (lf 8855504637150434525356) (lf 74770817613832) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013756563) (lf 1335336) (lf 12013756563) (lf 12013756563)) (node (lf 33538661720085) (lf 954849988058611742) (lf 33538661720085) (lf 33538661720085)) (node (lf 680007) (lf 950367282642059272) (lf 680007) (lf 680007)) (node (lf 7852679219) (lf 1062926485121630220) (lf 7852679219) (lf 7852679219))) (node (node (lf 33537051025421) (lf 918813493921382416) (lf 33537051025421) (lf 33537051025421)) (node (lf 34638307647519) (lf 12214255656) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241820749) (lf 1062972118612672548) (lf 6241820749) (lf 6241820749)) (node (lf 3293443) (lf 936838887815741476) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 1071947978161750054) (lf 1204357)) (node (lf 1843345) (lf 783705508053106704) (lf 1843345) (lf 1843345)) (node (lf 125908377215173) (lf 16107044904) (lf 125908377215173) (lf 125908377215173)) (node (lf 843877) (lf 1098994318696153126) (lf 843877) (lf 843877))) (node (node (lf 79791760605869320014209028) (lf 3547567) (lf 1098992666072973372) (lf 79791760605869320014209028)) (node (lf 102816082649227) (lf 783709906099617816) (lf 102816082649227) (lf 102816082649227)) (node (lf 59928551661581) (lf 1144009971320422446) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129453998121) (lf 1099005866588143720) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 113810124955783) (lf 3408249) (lf 113810124955783) (lf 113810124955783)) (node (lf 131403384938639) (lf 1080959575597105180) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085573325) (lf 13691191372) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507191861423) (lf 8781587002582412951560) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 954862087250813074) (lf 112163273244748) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437512784544503578646) (lf 810734802398773278) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9076798002143725928598) (lf 950352989393338382) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 1103514964915290292) (lf 882783596854083598) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 2483101701) (lf 3473695) (lf 1098971775351881770) (lf 2483101701)) (node (lf 88255274414894044026257412) (lf 9371846788543219826704) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 9371783753541599313964) (lf 15503794375) (lf 15503794375)) (node (lf 1892515) (lf 122607492284464) (lf 1892515) (lf 1892515))) (node (node (lf 10403029131) (lf 3457359) (lf 10403029131) (lf 10403029131)) (node (lf 33538124898317) (lf 9371846792941266337816) (lf 33538124898317) (lf 33538124898317)) (node (lf 8707854109071898132676) (lf 1080962874669400116) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7181262891) (lf 639585918038163464) (lf 7181262891) (lf 7181262891))) (node (node (lf 26939175837705) (lf 10939924496) (lf 26939175837705) (lf 26939175837705)) (node (lf 11216124826914795126824) (lf 1080966172666970140) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 123709085524113) (lf 131956428636256) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856946225) (lf 7674584201973245181964) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 6715326495144419672198) (lf 6420151563962208682000) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638710399019) (lf 8855392005370522796062) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272217) (lf 950352989795991572) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164312) (lf 1098959680723877908) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 127550328651824) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 139647641436176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 131952938975276) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852564549) (lf 1062972119552196658) (lf 7852564549) (lf 7852564549))) (node (node (lf 81000834017446539126980612) (lf 3318163) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 774706000279355420) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858267791) (lf 131953610063926) (lf 114912858267791) (lf 114912858267791)) (node (lf 13429734148749316948012) (lf 7674584199774221926408) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 114908697043081) (lf 10939727900) (lf 114908697043081) (lf 114908697043081)) (node (lf 6863008549520194945170) (lf 1080987063388209180) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 102762089264516544363790356) (lf 1004393985495842824) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7583965233) (lf 76969975087116) (lf 7583965233) (lf 7583965233))) (node (node (lf 1777817) (lf 79172890492944) (lf 1777817) (lf 1777817)) (node (lf 33539064504349) (lf 918829986595848232) (lf 33539064504349) (lf 33539064504349)) (node (lf 2056415) (lf 1004396186398179364) (lf 2056415) (lf 2056415)) (node (lf 140204511707358) (lf 8560054952304818077732) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 13355835527) (lf 3506485) (lf 1098976173398392882) (lf 13355835527)) (node (lf 57727649128485) (lf 900803493189976088) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443769480) (lf 7822347324439237607470) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 130856849883196) (lf 7047274535) (lf 7047274535))) (node (node (lf 1171471) (lf 3195245) (lf 1171471) (lf 1171471)) (node (lf 61027123601455) (lf 131948911853596) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535523123217) (lf 7822347338732888768584) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 1044909887320358920) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496389) (lf 13087637548) (lf 15944596496389) (lf 15944596496389)) (node (lf 11363716799950764785684) (lf 10603528222) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 974871) (lf 1004417075240370184) (lf 974871) (lf 974871)) (node (lf 16846348531) (lf 8707745985290935238668) (lf 16846348531) (lf 16846348531))) (node (node (lf 10478164998020038606868) (lf 79172890591248) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 11732696719070832541742) (lf 918844280247222312) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15101305037) (lf 1004396186532397094) (lf 15101305037) (lf 15101305037)) (node (lf 3457287) (lf 1098968476816998436) (lf 3457287) (lf 3457287))))) (node (node (node (node (lf 1204359) (lf 3408153) (lf 882798990016774186) (lf 1204359)) (node (lf 352291) (lf 6863008529720864587792) (lf 352291) (lf 352291)) (node (lf 125907840311429) (lf 7600842279266732589100) (lf 125907840311429) (lf 125907840311429)) (node (lf 942183) (lf 950357389318963242) (lf 942183) (lf 942183))) (node (node (lf 684626317392527492) (lf 3260741) (lf 1099008059235991612) (lf 684626317392527492)) (node (lf 8633913991695816810658) (lf 6863008534118911098904) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 114912724082829) (lf 102266661453876) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506789404873) (lf 5239505895649074839560) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7600770206283894702214) (lf 3187075) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 130853629149326) (lf 819754091852234780) (lf 130853629149326) (lf 130853629149326)) (node (lf 132505178595529) (lf 123159127523406) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203773452463) (lf 639588116927201292) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1237015) (lf 13826023502) (lf 1237015) (lf 1237015)) (node (lf 12282388631) (lf 819742001653530654) (lf 12282388631) (lf 12282388631)) (node (lf 8120901717) (lf 122605076447246) (lf 8120901717) (lf 8120901717)) (node (lf 8523817079) (lf 1071934784022216718) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 97860561813552) (lf 4630618117)) (node (lf 810742502000967812) (lf 918813496874467344) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8486430125394151096454) (lf 7822338316140471222316) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990851) (lf 122609505796144) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3375445) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 113259898847256) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 8264979114614571089974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726059) (lf 666607514862911496) (lf 15906726059) (lf 15906726059))) (node (node (lf 10035244958226898321416) (lf 954870333587488792) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 11216124826914660876304) (lf 109959216431132) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855378520966094717072) (lf 16107110512) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584211025) (lf 9002749775282748817420) (lf 7584211025) (lf 7584211025))) (node (node (lf 1261056275853262868) (lf 83572547584016) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 34638576115755) (lf 9371954882630858309662) (lf 34638576115755) (lf 34638576115755)) (node (lf 1007709) (lf 122605479100436) (lf 1007709) (lf 1007709)) (node (lf 17114816747) (lf 882786895388966932) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1006706695) (lf 3326251) (lf 1044942872669356080) (lf 1006706695)) (node (lf 819750800901554310) (lf 819738698689249304) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035269) (lf 8264952088618760306734) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443580645) (lf 14160478268) (lf 16443580645) (lf 16443580645))) (node (node (lf 112709673787531) (lf 3473761) (lf 112709673787531) (lf 112709673787531)) (node (lf 129753983303820) (lf 1008893184392282140) (lf 129753983303820) (lf 129753983303820)) (node (lf 8781650092566125297862) (lf 112162668904506) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057873069) (lf 747672308961034248) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1204243) (lf 1597468) (lf 1204243) (lf 1204243)) (node (lf 8929061901273685835922) (lf 1144046255204073500) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8117540287063797563540) (lf 122604673695752) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 1062926485121531916) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3959660571) (lf 6862900443329807499280) (lf 3959660571) (lf 3959660571)) (node (lf 1423171021246464044) (lf 1144009971319816232) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 1728667) (lf 116009483075620) (lf 1728667) (lf 1728667)) (node (lf 8523751521) (lf 936838887815643172) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 1122313) (lf 3506487) (lf 127550328651836) (lf 1122313)) (node (lf 1400875) (lf 1080947480969150488) (lf 1400875) (lf 1400875)) (node (lf 7181295691) (lf 113261375242286) (lf 7181295691) (lf 7181295691)) (node (lf 16577798375) (lf 127557509644350) (lf 16577798375) (lf 16577798375))) (node (node (lf 43432789811215) (lf 3162479) (lf 43432789811215) (lf 43432789811215)) (node (lf 61026049810471) (lf 819749693805658140) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395977) (lf 8855446071655795523656) (lf 53331750395977) (lf 53331750395977)) (node (lf 110621361578709332567834670) (lf 7674647250169005228040) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 46731190509573) (lf 13087653934) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702322573477) (lf 7527046288075924013086) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777863) (lf 1062972116733624328) (lf 1777863) (lf 1777863)) (node (lf 2007157) (lf 666610814337318926) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 6715389541134645952528) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 13422362664) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 116009617293350) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 8781713118765142343716) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90119) (lf 3211535) (lf 1044926379994775590) (lf 90119)) (node (lf 10671579279) (lf 8855211853688846254096) (lf 10671579279) (lf 10671579279)) (node (lf 97926090784102505085681668) (lf 954876376337989672) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2089183) (lf 950373881725190182) (lf 2089183) (lf 2089183))) (node (node (lf 40134926016521) (lf 3244349) (lf 1044942872669356092) (lf 40134926016521)) (node (lf 90068884532266470469812234) (lf 7822194189957278826520) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8634004080183119200394) (lf 1008901982096457774) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 1044951125180874820) (lf 16040911015) (lf 16040911015))) (node (node (lf 113809185431691) (lf 3482023) (lf 113809185431691) (lf 113809185431691)) (node (lf 61027123585063) (lf 94566053412892) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843418129) (lf 13422755912) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507192090831) (lf 1062924286098374664) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 117108257235091) (lf 13087719478) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322458773) (lf 6715398556030482104350) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728663) (lf 122604942131212) (lf 1728663) (lf 1728663)) (node (lf 13724918087124272316468) (lf 765690006005432334) (lf 13724918087124272316468) (lf 13724918087124272316468)))) (node (node (node (lf 1597579) (lf 3375389) (lf 8707664936990316838954) (lf 1597579)) (node (lf 1466531) (lf 7527172381168909221904) (lf 1466531) (lf 1466531)) (node (lf 8412670170696942895236) (lf 819749698234925100) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 950367284923760682) (lf 1925349) (lf 1925349))) (node (node (lf 900803498022609028) (lf 3424585) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 26941055131685) (lf 837753101628162072) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 8265060178308352278580) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108541542600) (lf 630578718783406088) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (node (lf 26941189333009) (lf 837769590141796380) (lf 26941189333009) (lf 26941189333009)) (node (lf 123709085556937) (lf 139651802185806) (lf 123709085556937) (lf 123709085556937)) (node (lf 9372026984762365821102) (lf 666609714691473420) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3691175943) (lf 15033983072) (lf 3691175943) (lf 3691175943)) (node (lf 1499317) (lf 9371783745845017919518) (lf 1499317) (lf 1499317)) (node (lf 8120901705) (lf 1071972719321268238) (lf 8120901705) (lf 8120901705)) (node (lf 16577880247) (lf 9002749779680795328532) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 107756703416368) (lf 10000343173)) (node (lf 1368103) (lf 116557896908816) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 8855364991469339918380) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315726437) (lf 116010422599730) (lf 7315726437) (lf 7315726437))) (node (node (lf 1155085) (lf 3359063) (lf 1155085) (lf 1155085)) (node (lf 33538124849165) (lf 1008889887468552216) (lf 33538124849165) (lf 33538124849165)) (node (lf 61028197556295) (lf 109963377180726) (lf 61028197556295) (lf 61028197556295)) (node (lf 15772246187) (lf 8707529810309797806088) (lf 15772246187) (lf 15772246187))) (node (node (lf 79724190736521) (lf 95668450738204) (lf 79724190736521) (lf 79724190736521)) (node (lf 92487031301390908245950482) (lf 112158239719452) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1745107) (lf 950337595827666952) (lf 1745107) (lf 1745107)) (node (lf 62129722695729) (lf 765688906493804556) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893321) (lf 810727101253779472) (lf 10268893321) (lf 10268893321)) (node (lf 102816283967642) (lf 139648580960286) (lf 102816283967642) (lf 102816283967642)) (node (lf 104576584825608356753915930) (lf 1044957719029415956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 747687701318516772) (lf 2089087) (lf 2089087)))) (node (node (node (lf 79187223900077411688054791) (lf 3309873) (lf 1099005860212703280) (lf 79187223900077411688054791)) (node (lf 26940786663461) (lf 83570937004056) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311039013001) (lf 8264979110216524578862) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676901) (lf 127557509644348) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552835717) (lf 3228003) (lf 112711552835717) (lf 112711552835717)) (node (lf 34637904994347) (lf 98959536488476) (lf 34637904994347) (lf 34637904994347)) (node (lf 1712209) (lf 9371954898024021098554) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 765686707604766728) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10403094675) (lf 10940039198) (lf 10403094675) (lf 10403094675)) (node (lf 29140480991253) (lf 819741997224230942) (lf 29140480991253) (lf 29140480991253)) (node (lf 729159) (lf 122604673794056) (lf 729159) (lf 729159)) (node (lf 132506990739664) (lf 882782497342455820) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 12550627475) (lf 783705503087001616) (lf 12550627475) (lf 12550627475)) (node (lf 34638576082975) (lf 12080021544) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321749) (lf 1044951123033391140) (lf 6510321749) (lf 6510321749)) (node (lf 3227907) (lf 9002812838871671652388) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440913) (lf 936839987327369254) (lf 77978150488493595035746308)) (node (lf 1843359) (lf 7600842263873569800208) (lf 1843359) (lf 1843359)) (node (lf 117111747322053) (lf 1080987063388209192) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305041) (lf 1062972118746890278) (lf 15101305041) (lf 15101305041))) (node (node (lf 79791760605864921497911300) (lf 3162431) (lf 1044949469739221052) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 7379481339386699038744) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388872717) (lf 131953073193006) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 1071979320820219984) (lf 1908841) (lf 1908841))) (node (node (lf 113811198713999) (lf 3309941) (lf 113811198713999) (lf 113811198713999)) (node (lf 96218744414351) (lf 918829986595848220) (lf 96218744414351) (lf 96218744414351)) (node (lf 62128917192721) (lf 116561923440716) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058031) (lf 7674728314962298044424) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283269) (lf 954873085252239432) (lf 117110136283269) (lf 117110136283269)) (node (lf 65425170161703) (lf 95668115193886) (lf 65425170161703) (lf 65425170161703)) (node (lf 2023623) (lf 950340894765252622) (lf 2023623) (lf 2023623)) (node (lf 134706416615636) (lf 1044913185855242254) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 1089541) (lf 3359007) (lf 1044928579018129450) (lf 1089541)) (node (lf 88255274414894044227608610) (lf 8855337954478412857360) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4899528711) (lf 7600896322462261133356) (lf 4899528711) (lf 4899528711)) (node (lf 1925351) (lf 1071972721200316458) (lf 1925351) (lf 1925351))) (node (node (lf 5033271307) (lf 3359055) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898341) (lf 8265042148516679974936) (lf 33538124898341) (lf 33538124898341)) (node (lf 121509793800333) (lf 1008905280631341108) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 6272532570977943535624) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854089) (lf 107212047712272) (lf 26939175854089) (lf 26939175854089)) (node (lf 62125695672337) (lf 1008906378532012060) (lf 62125695672337) (lf 62125695672337)) (node (lf 123709085556881) (lf 14228062292) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856946281) (lf 738667308729532428) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546503) (lf 1597560) (lf 10671546503) (lf 10671546503)) (node (lf 12215287960) (lf 109961766567966) (lf 12215287960) (lf 12215287960)) (node (lf 14564368585) (lf 1004392886789505044) (lf 14564368585) (lf 14564368585)) (node (lf 1144050111280365750) (lf 81367887380500) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 11074117765) (lf 3326247) (lf 130849266171952) (lf 11074117765)) (node (lf 88859811120685952419553314) (lf 131951059927056) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 99135164195684672269221896) (lf 116559775957036) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852630117) (lf 1044951123972915250) (lf 7852630117) (lf 7852630117))) (node (node (lf 42334217707533) (lf 3359067) (lf 42334217707533) (lf 42334217707533)) (node (lf 95119232770189) (lf 10201530392) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 1008906380142968886) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13429734148749317144652) (lf 6272631650169745866760) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 114908697059465) (lf 107214866432028) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213615283) (lf 13825064988) (lf 133603213615283) (lf 133603213615283)) (node (lf 1744981) (lf 950349690455752712) (lf 1744981) (lf 1744981)) (node (lf 7584161873) (lf 9002776796880513089548) (lf 7584161873) (lf 7584161873))) (node (node (lf 14563877013) (lf 927820693310242832) (lf 14563877013) (lf 14563877013)) (node (lf 1126002723126591642) (lf 819750793317302312) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 2056413) (lf 950350791846445092) (lf 2056413) (lf 2056413)) (node (lf 140204578889967) (lf 765702100633337892) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 13355786375) (lf 3227955) (lf 882803388063383602) (lf 13355786375)) (node (lf 57727649128487) (lf 86871619387416) (lf 57727649128487) (lf 57727649128487)) (node (lf 7969930299079227113608) (lf 8265042160611307880494) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9003074085041038983332) (lf 129749620613180) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 918828891648401546) (lf 3309929) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941189316623) (lf 113254932480028) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523155985) (lf 7600977402648716738632) (lf 44535523155985) (lf 44535523155985)) (node (lf 1080994218401956012) (lf 74770951831560) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 7748434236364146507923) (lf 548904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325524299813) (lf 1008893184392364062) (lf 64325524299813) (lf 64325524299813)) (node (lf 679959) (lf 936823494854443016) (lf 679959) (lf 679959)) (node (lf 16577896691) (lf 1071933684510588940) (lf 16577896691) (lf 16577896691))) (node (node (lf 33537050976269) (lf 954842291477217296) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216672815) (lf 1144014369366392872) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820701) (lf 1071972720797663268) (lf 6241820701) (lf 6241820701)) (node (lf 3318163) (lf 1044925280483246116) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3277077) (lf 1098969576328626214) (lf 1335429)) (node (lf 123155906756752) (lf 95667175669776) (lf 123155906756752) (lf 123155906756752)) (node (lf 117111478853765) (lf 983080) (lf 117111478853765) (lf 117111478853765)) (node (lf 876645) (lf 1099000915765919782) (lf 876645) (lf 876645))) (node (node (lf 110510650499207) (lf 3178821) (lf 1062977062656868412) (lf 110510650499207)) (node (lf 129205167055019) (lf 95667712540696) (lf 129205167055019) (lf 129205167055019)) (node (lf 100344827939109294114947140) (lf 139649654702126) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500509225) (lf 1071986467847127148) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 113811198697607) (lf 3424633) (lf 113811198697607) (lf 113811198697607)) (node (lf 96218677297294) (lf 95665565057052) (lf 96218677297294) (lf 96218677297294)) (node (lf 132505178595533) (lf 139651667968076) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773485263) (lf 9002947931467330224136) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7822230218758660702340) (lf 13691543628) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512780695877238806) (lf 98966650126366) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1777753) (lf 122605076348942) (lf 1777753) (lf 1777753)) (node (lf 1103514964915290292) (lf 936826793187835918) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 4630585349) (lf 3490079) (lf 1062942977796063274) (lf 4630585349)) (node (lf 99517413499013) (lf 7600977371862391160848) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512007) (lf 8855337969871575646252) (lf 13490512007) (lf 13490512007)) (node (lf 1990891) (lf 14160461872) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3539279) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723179) (lf 112160387203096) (lf 59927477723179) (lf 59927477723179)) (node (lf 8117504253868195217548) (lf 131953475846196) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 7674485120582419595272) (lf 16040960235) (lf 16040960235))) (node (node (lf 44531361882121) (lf 13087408144) (lf 44531361882121) (lf 44531361882121)) (node (lf 91882494582086001678942224) (lf 12482723868) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178546321) (lf 15033368672) (lf 132505178546321) (lf 132505178546321)) (node (lf 7584211049) (lf 8560027917512914272268) (lf 7584211049) (lf 7584211049))) (node (node (lf 1253401) (lf 7822104113566684741648) (lf 1253401) (lf 1253401)) (node (lf 33539064487979) (lf 116558836432926) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564270233) (lf 122605479002132) (lf 14564270233) (lf 14564270233)) (node (lf 2056315) (lf 801722101559345172) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221798021) (lf 3244331) (lf 129749620342832) (lf 13221798021)) (node (lf 100617059360903) (lf 711652306021744664) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107132035271) (lf 11543707692) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 1071972721737187378) (lf 7852564517) (lf 7852564517))) (node (node (lf 81000834017453136196747268) (lf 3375457) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 95119165653132) (lf 810734797835190300) (lf 95119165653132) (lf 95119165653132)) (node (lf 131405666967695) (lf 12214796342) (lf 131405666967695) (lf 131405666967695)) (node (lf 13429720636300764741676) (lf 8560027915313891016712) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14026940557) (lf 13087211548) (lf 14026940557) (lf 14026940557)) (node (lf 8929061901273753084066) (lf 15033171996) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102762974726248130400632852) (lf 950352988990685192) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 882782497342357516) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14563877001) (lf 9663905808) (lf 14563877001) (lf 14563877001)) (node (lf 33539064438813) (lf 927837185984806952) (lf 33539064438813) (lf 33539064438813)) (node (lf 1826971) (lf 116009482977316) (lf 1826971) (lf 1826971)) (node (lf 140204243271902) (lf 8707628904894762926116) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 11208417415) (lf 3359031) (lf 1062947375842574386) (lf 11208417415)) (node (lf 57727112224777) (lf 918817891967893528) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 8265069182209072152622) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986864231) (lf 134154579509308) (lf 7986864231) (lf 7986864231))) (node (node (lf 43431850270731) (lf 3244397) (lf 43431850270731) (lf 43431850270731)) (node (lf 61026184060943) (lf 8053391388) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192783) (lf 8855365006862502707272) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 1062924286098276360) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 29139004497941) (lf 927837191689322542) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170917) (lf 1144001175226744862) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038938879508502) (lf 1044951121154342920) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577880243) (lf 8707800028486463782924) (lf 16577880243) (lf 16577880243))) (node (node (lf 10478164998020038606860) (lf 9664004112) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 11732696719070832476190) (lf 954873077803057192) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14832804045) (lf 122606686961702) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 1062939679261179940) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1335431) (lf 3424537) (lf 936842186350526506) (lf 1335431)) (node (lf 417827) (lf 100065222246416) (lf 417827) (lf 417827)) (node (lf 125908377182341) (lf 95669054717996) (lf 125908377182341) (lf 125908377182341)) (node (lf 942187) (lf 116009885728810) (lf 942187) (lf 942187))) (node (node (lf 7379382255801213173892) (lf 3293509) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8633859947400709554314) (lf 7379517368183718068248) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871749) (lf 8265042163909842763828) (lf 130305886871749) (lf 130305886871749)) (node (lf 132506789388489) (lf 5460866824533992112136) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7600842263877932630150) (lf 3219847) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 130853629116558) (lf 837768490630152220) (lf 130853629116558) (lf 130853629116558)) (node (lf 114912858284177) (lf 1080977168320561230) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203773255855) (lf 7674485122781442850828) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 2080579607) (lf 14228414548) (lf 2080579607) (lf 2080579607)) (node (lf 16577388723) (lf 100066161770526) (lf 16577388723) (lf 16577388723)) (node (lf 5973385241) (lf 116008006696974) (lf 5973385241) (lf 5973385241)) (node (lf 8121147447) (lf 1098956382189092878) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 2483200005) (lf 3227941) (lf 936846584397054000) (lf 2483200005)) (node (lf 1026919682631049378) (lf 112159850332176) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1646665) (lf 8855355984270085161004) (lf 1646665) (lf 1646665)) (node (lf 1990819) (lf 127558314950704) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3391829) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 8265096191712208519192) (lf 59926672416805) (lf 59926672416805)) (node (lf 8707854109071898083468) (lf 837769594302578742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846282987) (lf 666607515668217864) (lf 16846282987) (lf 16846282987))) (node (node (lf 10035389073414974177288) (lf 10939990040) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1466419) (lf 13422362652) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 1144046255204139120) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584210993) (lf 747674507178983436) (lf 7584210993) (lf 7584210993))) (node (node (lf 1261056275853262856) (lf 711647907975233552) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 94905178124558541550665754) (lf 1080950780041494558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 761883) (lf 116008409350164) (lf 761883) (lf 761883)) (node (lf 17114816699) (lf 936830091722719252) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2617319431) (lf 3457327) (lf 1062957271447273520) (lf 2617319431)) (node (lf 1035927981531652258) (lf 900803493189877784) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912455598217) (lf 98967723868206) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 116011630624828) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062944631225090188) (lf 1080950779503951900) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191291231262545068174) (lf 113262180548666) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 130307900154029) (lf 7674593206973476683784) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1543675923) (lf 139651063988252) (lf 1543675923) (lf 1543675923)) (node (lf 1482805) (lf 983068) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 950357387037261832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507124990184) (lf 1071933684510490636) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 3959676955) (lf 8855148803294062952464) (lf 3959676955) (lf 3959676955)) (node (lf 1423171020843745308) (lf 837768490630152232) (lf 1423171020843745308) (lf 1423171020843745308)) (node (lf 2056395) (lf 122606552842276) (lf 2056395) (lf 2056395)) (node (lf 8121098337) (lf 1044925280483147812) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 40133315338247) (lf 3359035) (lf 129749620342844) (lf 40133315338247)) (node (lf 32438747504683) (lf 83570937102360) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893214411) (lf 9371873826633658515502) (lf 13893214411) (lf 13893214411)) (node (lf 15638257863) (lf 127558314950718) (lf 15638257863) (lf 15638257863))) (node (node (lf 43433863553039) (lf 3211631) (lf 43433863553039) (lf 43433863553039)) (node (lf 34637770743823) (lf 900814488306286620) (lf 34637770743823) (lf 34637770743823)) (node (lf 62127843418185) (lf 1008916275747618888) (lf 62127843418185) (lf 62127843418185)) (node (lf 110620845065368920025317422) (lf 74770951929864) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46732801187861) (lf 12080021539) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702322573461) (lf 7600833264370896437278) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023641) (lf 1071972718918615048) (lf 2023641) (lf 2023641)) (node (lf 66528306159701) (lf 738668407435853838) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10551960982613777399822) (lf 6862963493724590800912) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 1144024264971190312) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 122606687060006) (lf 1040479) (lf 1040479)) (node (lf 3195149) (lf 765703199339659302) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p33205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fbc48750e58ffa44447628b211e2e153c2a98f0f07fa4392484cb211e2e1ff4789864f22223b1437988f312121e242a785531e1e0ff433690e58852122488447fda2223b147818b211e2e1bcc11086670482090c16883771dd21ff477e821d076e1db40b1834921ca4466437891110ad443e3c48489221d445e3578673222b1b44889c62311e624744715103a20621aa888c2210702090c33086671e221d9c7898ef30e8e0e043798cb6a21f153c2a984291e1d01d603a8594a21b0ff4214510b80f21652884cb211e2e3c4c3278ef30db21cb43a390a5220a3c42883c67b0d49441633d86a2913b0fec2068789113a240c48650dfa1be0f72881c91d11094406368833521ff2f5447a4b2196423c0a87dc07304c142ae19c87ff8ffe2f5648f886296e3097412f801b0c5e0a8a590cb711d6a0b3c33582d104422f547548f130de6015c11b80531e1e12e4762849503de2c8275ac66b04423ad25b8c66b04422dc475ac383047d2dc6335822116e20b740278bd58706090a5b8cee90cd608847818b7107620edc77e837d1d6a00541214b7187062f523fecee91de62dc417487fd00e63ada5eac2d51d523c0c774821d0cd61bcc11082430022014c76290e10ffb3ba4779822105c62dc417582610d0e3c52379c22106be42ac3fe83b10de60a945ea8243002a43fc78b90fb1d6a0b4477e8ee9076e3c0a87fc35f04422f5412180531d8a0dc47814bd58de60a9485587fd0cce2f5487ecee9187f43cc78146f386be3bcc110823f047a199c0278f13187e1bca879c3b51e1923ee36c87f18fe223ea876c91d108d42ae10e8ee906be08848558bd50cce0b4411f50ab84420a94876823c97ab43ec3798bd51e2d1ff61af8ef304421ff4152823f047a199c0278f13187f0b1475447fd86be08843fe86670486014c7818ec506e20d8c78b8efd0ee61e423fec35f146e3c3c1fd82211e2643ec78b864f21fa1bcc5ea8ee9187e090c017804f00a63aa476280ad092a1ff486d8286987f43ec78b86f317aa3ba4789864f1de619847888747215e23cc87987e510a6439251bc22100ae19b412146f3a1f63c5c789835f1de60884757823f047a3c3c31286610022013c0298f111d5212e47628747092a30fc379836b146e1d8477e839b215543f687d8f171e260d7c77982210d5a1abc3588f151dd22f54757823d1e1e004c027829f1d5212e418984950de52f56789835f1de608841678f031d520d941b88efd1d8a014c0b482430c52198433690a106b63c4478784b907360a2c24a8edf17aa3c3287dcf1306be3bcc110866b047e090c00a8019005e013c02b80531d523c3c25c8ec5092a43ec87e86ad0d5e1ac478a8ee91e060d8c77e87731d6a0d64321828b073619ec7868edf1e222f5613782ed17a943ee87d8f12a1fb3c4c328849507f619ac36988f70fd2226c206854f1e060d8c3ca8efca1f71d2c77950f98fd2212a26dc3ff00ea136c342843ca1ef1ac414150f58dd21aee35c86bb0bc9439615290e51de543ce7748ef305ce3c32878c33521df211c48e8860a1db013c7548ef321d70b0478150e9844219ac3b98245002a0d62873c7510669439687182831d521ac416a8f12a1c702b4155828090ab247c42a487182c60d0a3f5c7eb10e143860f780ad056a0f6c14090dfa1b6221286ec3fd00ae19b4212481987fa015c33684268fdf1fbc40c50db923a214a436c849123e21b225fc01b053d12e625f85cd0971201646a88049dcf244444d4eb58ee60d6a757c22100ae19b41204d0b91ee33de488883e99df194c01f823497931b1c06182a0946f28dc76f47fd8ffa225c06b817f081928de1378bc891cf1fa447386229407214c48e88f28de73aa475b815b0256280a377c6ef0c4e1bca517c80b1453249441741238aee20cc48c88c88243048400d81228f2b1dcc1be8794944f3b54781836d1d8913fe5148a37144e13fc2748a42945333bc5138a2f09da28a2677ccef19e213bc67b4cef8a0e13ec6774a378a1a140427a8d0a944f28dc51d84f3144d2efe3d98bbe9873017c33a825097972f2c34a8c38977f1d0c69e4bad975a2efc77382e91d692efe17982e71d5d2eb67778eb105fe3b8a5d5c0bd0d7a0a8a5b9c6870d6e1caa5b4c6030c221f442ef84dc8d571aac5b48bad0d262eaa454c90711512dc676f8ef305ca3ba2355c6ab16e61a445b846ab8d2a1a5c5df46a98d56189435450d98c06151c2d685949daf09bc1338ed6a1af180c28a847f09bd118630290c088ab118422a8594a1ab1b0c39250d38d8a0a7a3e1d0d10e4111de3e187c10c85078e856820903c600b2238c4770afa11c2868c6c10d7e1792867c921117d43362f7855503e62304865c919105543262f581f30c1a431e414892111b1126623d8498a18b16cc301851b217e173430950c38c0a10cc23f851309bd430621984e2a17f10cc301851b09bd42f63df87d4a177180c29385f50c2542e623f84b4a16f3bb476e82ed1dfd42d63df877906b51ca636182a28e4f1ca43178726a16706fc858c82f124a206a493c83711be249a45cc1dd07aa0efa1e4c899123e22e21e3c3c90bc60f1a857c6b10da142b60d581e1041142ae18a8264a1530d041ca47398e721ccc84b50a7834a07f2852cf151e261cd477950a3816a02e42f250a182d20d6284fc21904613ff632886591ff9) (ReplayFast.packedGroup 6 0x61477480d704c6057c76a86310d0e1a0478a8f110c9a05b206bc3b11ae235d4008801d00f201dc03980d71d6e1ddc3b9834f0b2a05ac78b41859de601940ae818505c6057c76a83111e2a3c0c15d873f077506161cd8227030a035c12e416d844e057c76a8219054e0bac359828310ae244441f822f04620d7c01f90a11d89035e1cd8227003a0d641af8f0301ae20fc488888702be3b5415d816c830b0e6c113818482d7057c76a865704320ba415380b10502215c488883f045e0dcc76281cf03210576032839b044e05740b581858c62097a0b5c22707360d7400e825c82bb3bcc032818507360574113849f09260074039835d1d6e18a431b8f03225a035c41d891d10a605ac774842922460eea24fcef300ca06141cd815d044e18bc3438681225a3c54788873b07763c0a0b5c0b102d5124e032839b044e098a214cf111de601941cd815d02be3b541888f150e763c0c15d83bb81ae0ee641e8bd5066906161cd815d044e057c76a801b004602a41aa835d06f218c47628f0304ca00fc15d80d7107620fc48e891110a620040b58ee9061e02dc75b8ea9030707bc40b416b82be3b5487990fc82bb089c171815d0036008c132863106b90576171822702ba099400e807306ba3adc31b82e922510576171862f0d0e0a8c78a82eb1dd101967798edf00ca0bb478640659de6019448e883b1e06035e0af8ed504320aec06b8f1706f605747898653045e08c4513802f008605a488f8f0e82bb089c3b9816b06f6057c76a82191ae235d4331815d045a08c451386590c9a42847878f11073e0ff402a855908aa109a0aec66302be3b540178043007e00ec7878ec51d520ff42ac849281af086432b836f045d019676f8ef3067e089c0af8ed50432211c429818502ba0d7c1bc837b1d8a3c0c78b803f057608b441f891111ee10a406b8ee903060eec1da83b90dae057c76a8219007e08b44208903121a195c6b98d6f093e0a1430d861f0d6a093c12887870f1201943cf8551072a171c43c892111a1127e0af8ed50cae086400380ad04a23aa430e86750f123c442a9865b1e1e014424f46d782be3b5432b8ef3057644ba06bc15f1daa08647798f03057600fc116883f122223dc32b80d70d861af461f40d782be3b5410c8ef31e060aec01f822d107e2444400883d123e218c36b8ea903de205c75b80bd05420a8c17083131e2a19e419a82510e76001c788865b01ad1b5e0af8ed504323bcc15d803f045a2104481890d107e244447b883d123e218c32b80b705420a8c1698f13187e0c4c75b806106660944093861b0c3a1b5c3c484890aa603ac0288f0e987f3c4c78a90a517bf1abc3684817815604ac069442982be3b5410c8ef305763b1401f822d049b20fc488888702d906164478853108e089c0af8ed504320e2c892824d0ce2185430d86791e1a000400380611e2a3adc0c28231050a20f4774891f0d860c4c05e886305460ec419a83f50e5a1f1c391418582be44ac76a415d9de6089c0af8ed502ba0d541ac87731e2e44ac0af8ed50cae0ec410c8f0306de449c117418390a6211c14182810c36001c128416d87620f74781415d90a63bcc113815f1daa08640118015005605740b681691d8a00fc5ef90e506ae18a431b87690ef21dcc78b865706e608cc41f88411222240c47b8817121a44b461f82a11e06057c76a83730cae060c789910f0dad060e0af8ed506e600fc6b88d7505a63aa40f781830a9e154c7878185085130fe0af8ed50432214c7748c3f050544be789874b215d44b60af8ed5054a0a9c1508ee8a1cb057c76a90e522570aec78150e58762057c76a8ec5007e08641418ee91e06289c116883d107e247c4888863110e0cd419983db024e07bc75480e905a643925efc15f1daa05a4762803f108e3b7c77982190c2e186c128800700c23adc5ef83b11e06289c15d8233224f20fc488888707b943f610c82a705012f7e30b86ad02be3b540b48ec5007e008c779822704320d5c31487731e2e0dcc119883d107e247c48888631002449c7898bdf01ae43f2893c6ad0d62449c894c2a31dd1035e0af8ed5007e0a8416982a51d523c0c0f780d7066a122439686e8a24f1ac43578ee906263c52892c15f1daa08641c5839b1dbe099c127416b86f60e740b58358a2471cb435151218b5e165288fc559033144762ac8798a23701e413151118d6e1baa884c1e903ce00b2875c21d076a4382872c74b1e251f8e3f1800e96430c3c039829f0c5e0992484c12b066521ae17a8334904b079c1e547fd908e247443083328fd3199c37547e59222221a3b5c1ef07b51bce36285e4895b244447b449f8a9e154c78783fd092712c4214448b87f619542a9840c830b12b424f85e482bf3bcc110815f054a0614120804f21d63aa20c2c15f1de6199c78982c31e05057e7818b211e2e1f94017804f1d52015c787805302be3b120b0c91d10d5057e0f786f31ae635bc1ef85530caa0fec44387e9102a226c4858183030a102c206878902be05842d4849309161dac2e388d3037e1fce3f988248fcb3c0c5908f170de63bcc11091111d8a1ff4789864f0e9644241bb8efd043e1db40b189090fca21ac1a483b71dd2446c12082cf1d5207bc01c83df0fde22343f890e4a237198411c876718a944261108243196e19843b3490f8bbe12ea3f7c7890306)) (q (ReplayFast.packedGroup 6 0x89486950bd8c0e42f285ac22721691ca61128728848b088412242438442090a210c3fd0841109e1fe84268ef7152c3bd416f8a9a05ba11fc221047d09061108240847b088411e42638446098a132c22304c90a6e112829a8c27180c30942618446098212fc22304bd0976111825c8ac7151c2b1455d8a8e15722b0c5470ac1121e200848688470ff4211442587fa109226fc60509bd10f61ff843c85470894151429d844a0a72150c22505410a7e112829e89c3181427044dd8c0a1372271c60509c5139630284e48fa3181c3e847d58c0e1f5276ac15f1da93bf60328efc86b7089c1ad435d844e0d721acc22706b10d5e1138356a143089c85047d78c0e1f5a89fc7a5227d22261128888979308945e450bb8b6642ea856c6092159114e28084528413182410451c5886a16528e1c1fb0b8a132a8a5c1a11e2316942fd81bf22963c428e0c47f097546fe022809ca37b0564052439983420e62852c7a9214946ee33e86a6a37318142198594a36f3a947a082711ed546d622d8594a3670684887489b8da612b6256889aa2ab180c8aa4915922a1ed28d8d135037146be23f85f50a2a12d28d6c601033e07f28cec4f1233946ae22c80a4a35305c40dc48a79232229a44ac5a9037d20b644a882c9403022450050c18e2a4302437c91110dd203e043880e88a71a5c043840508a53b163048ec4914722bc45150c18c1243028d3c0e30059430608c90c08aab15142aa51a5819a07da8d1c19f02ee17bc3c2910ea343021c0a2519f9f623d6c0f7904a901f46140a188a71232203a61bc6930d2e30da8cec42d08a1466e457880aa2ef17c48bb50e582fe43928ccc17f03e9465e419887b07311fb600788d50fd9465632d8642a327067c0de5191810606fa853c60107e2429a76fc6071dbd450e30083ed214d237e2199142901b20a440648c391be230a409c8951025463e0dc9149101d463640d88af924a22ba542c083010e2a1288ec04501d10706112911c837307042b581b8a3170fbc8bf441d8c0e10728c4c5450b3a05fc3c285ef0aad156e2a3855aa30f033427781409e1b151c78651858d2e169c043842d09ea114220ec7130fa9016620e8058a3073bbc80282691fb54606319802ca2b7167c8ad517f84920e628bec51d08c1217e483885ea19744cc0de481f8be2033440f90cb03e545ee30481b103ca08228bcc1dd07aa05dc0fa5177819a07ca8bac47f0bc945ce0bf85ef0f0a43928b8c6031dbd45be2f78179033e443a8b6c5cf0ba20f2a8b5c4d7024124568678914a2d30e5443cc3bf10f222064908880a2cf01140764877924a21da8b2c71922c5231e49288c70aed458e3d287a90c85458630185330b66184a45ac9071169457e29884baa2bb02140df515b82f206f2854c79f215122e61a088b8a22f11dc88b51598a96179288bc3cb079a0d4c88b51578a4a138a8aac5f50a5a184a8a9c085037545462d0850b0c19453e08790c2893f151c24f4839912a20e243dc91910f545360de914b91b6452648c881ea28f15dc40d8925118d451649288770729242e488890aa2871c4426e512383420f8c8a1511f8bf6077c30688d7124a067c1f3911e905f448c41751438b4a17ec0ef912f03f945063de87bb0c8544fe2a587bb0ef544f6181904e8abf151c2fb855ea277151c2af455b881e156a89cc65b0dd544de2a3855a92031adc3ab8900a26b07d4899c829103944c60ed819f1e2a07f2897d0b10379029e30387130fad02960528011014d44b638c871d0c8544ae0bc90e58a8a43923cbc65d0f2d44a61a583c6a24b1c143858642a247249446b511f905e07f2887c59f0a8a443a88ec6bd053d248e4928922a23704a40f95117852e190a45fc453114b22fc49088a491832464460510f8aae06f487ec8bf124220723e9c6070fa543ce45f8921106143962ab88c1123220ac0fa50a58cf61f4278bc0fd028520de46f8836905324844144f1583ea3c4e4178925104d3c462d2860c8463010c1184f0d8bee103c2ae4ef38d161a242ca4ee98d861c8a76fc7bf1d8b1eac3e94eb78c921ecc34c4d7584461a2c88d491b9236208e46f88229ae702dc0744d718b2211ba6b7c161107530fe39f833897ab19a488e4b698cb61a8a513c6150c2e1bf2486c65d0d45240632d86ec913f0a94375400584320d0c00282349097212c3e5891112021bf2444c6bd016e0b4c150485397aa20f2423c6630de103ce06085e481df03bc00980f2907f224448188588fcb1f9441f44bf8d0e1b0c25f82648f0f19a43c842df8d6e0b7a36bc6b3060602c414246b58afa15fc5b44559920622222a8c67b0e45127e2f9855e89270fec24a840c886f089c1bd877306b110a646a889e8777196c3744355a1da20ea141c6290c6e1bc2126c4a3096617920e7c04d032106163e586fc82db19f4321416b8e5e445a06bc43700590196113815f1daa08646b88d751de6019413382751dbe3c441cd868104c6006c00e807701ae0d541ae835f06f20dec31486370eee3b1478b912d007e195c11a88430d4e235421f8455113e3c3c0aec3fb0aa6102a06bcef302be3b5403282671dbe0e6c11382751e221a04131807700f2007410c8d711aea035c1ac835f06f20dec7628f031e2e00fc32b82bb049a08d206bc6290eee0d3c2ca83af0b6e1a9a032cef3044e01941cd815d0762) (ReplayFast.packedGroup 6 0x77462592a90c1a139c27884eb1876310c953c411254d4aa62f7854511ae23644658829219e11ec0f985551886031c20186e109794a9e37084b4a4ef2c240bc8a870bde15143d88c5518a2315c62c8c290bf61e7c87286070342206c40e91491452231c86788db0aaa18342208c3b254e2e14106927714154a9e0ed912322864a9661992a3a4f2307a8e1c53102b51ec63d88c4ea23742c490a48bf8026027a3d8ca8b16124a4c951820f042a1ec43ec8c56905b067c0ed859f02f217bc8e18557117a2314514882d223607ea3d8cb850b3e05e42f785450c02076c0cf8c57141631643d587d30b9e1edc2ef92a5187614340428691238606ec45f87b11036310c4638a29085610b40fd8c4b01ea145426f52a58bde15142d990bb0c26310c28d80cd189607cc23d88cb104d43ce0fe90f30aad4a8e54585ef0a8a083c10a81790b3e315c5058b85185218040ed819f21ca1e7c40d881d1452231c41481fb085607cc07a80fd019a312c86b8c42a54330a494fd0e5253b42c4853526da4da209a94dc04f01d1240e05e8902a533046427252978656050a94ac6c306220a7a3f4c6bd0fd14a4e92f8c50a523148438a8764a51f1734309528d816e0a7a945c87710354a2638a92878a2e1382942c06d237d4a0e20085e4a4ff49fc62852818cd61e3a93fcc5924fb1f6c62b527b820207ea93cc713217949de28284f91886312c23f88dea4cb0fcc93252758bce1832939c71109b949c640d8a29242a30ca937c71f0fad49b65149214a4d7164c104526984ae00b2933c3ed24cb03ec1005263a2821f42930c6930662020c13d525f8fbe315a92ec3e703fd496e5149142a4b3198c92bc6b70c8549560418f10a4a7233c21484088e371eac38d920ca4a30d2c927c7bf0795493618a8724a42703f490984cca49703f409f524981fa07ea906d1410fa531360ef920c951300441314a8795122a1c2d28c4c9513167c2cc8a88a48f1e1461052458106452a921c8a110891c5e38d87170c8549063cf87b4a14f076c853523f83b607f291ec43d0b2948ee4138a29115e485e90b81faa473461c39a849aa46f18c43c847718ee21e4291ac0b301d148ce3df87d0a46310cc26e522f83b607d2916c31321a948ae23d88caa4530144211522780a219a42135225885a44c2911c4270cca12ea089c20902230444089802ca173145c85c5221905e183290fc66d22194876282860ca437155c867921991b2183290bc573099548561f181df2391484e2e281faa42320a40f9520f8b1e139245fc4050bda22fc2aa520d87d646b2905c051084948263bc90a0a40f067c07e81bb240b45246775203885a03f49018ceea387470c2ab5203914e1142900c5df097947fe07a8208a3fb01a404f51fb803a06428fcc7bf0fa547de45a8834a3eb012c02284b8a3e7013407451f18aee22a422851ef8c861c1e241870709b947b60f28208a3d7008c0c84cef906622cc67751e9a2c61f42868c4030971136686884d9090d479e21584cea3cb120425b51e3834206fa8f0c42d099506ce33186ea835b06cc0d651df80a203c28eec19f03b607ea0d5c1ab0059476e33484248f3311fc26e47938f3218a43c951d9a13e214c19e51d78b8a132a8eac1ab02dd2296452844ea3a7434439251d199ee427a87bc5f102f243da8e7c7ab0fa547362d98612a397197c21251c3a1fa06ea8c5c0b701e1455e2f985ad0c25454602b866d048944c623d84c8a25717ac8e3511f80aa109287bc4050aaa23143f9915aa1d717d430950e58342456a871c5ef238e236c870d14922b5433632f8420a193003c4004ed780de16520d6c1ad005933be2fe91c2901f13d44074c398bde43925b8c60122612c862f7912a913b195444e4925843a43820f1c60903c524862a290cc923f17ec86444538b36114a48ec7a3231524662d2911e922f0b9c87548df8a3a237a488c60522ad241e2fd9150846319641184905844a2dc2481c2251641124e3288492897f089425f48fd84da3b5a438c21f10e123d61388c3891e3087487148e9843a43da472c21919dd07fe30081fe868f087c1a34345843e0d121a4c21f06910d0e10f834284a3086c128425584360952127c21b049d0a1610e8284850308741404287843a0a1a144c21d051110261fd840888170fec205440787f6101a206c3fb081908be10c822e846b086411a44cb8bfa132a2abc5450aad080e300820283f718040fd42018c0208023e6c5ff0f99133e2fe84ce899317f426444cd8bfa1332119c219046508b610c822c801f24440074815922220523fbc9110fed233648f88cc9133247c44c483d923e20f2471c91f11e9019e48380669023241c4084851920e21423f3c9190fcd235648c89169193248446448ad924222b2439c92110e5232e49288ca90ff249443f489391262412469c89311e1228644988a09013235440447f991aa1fe2448c9031121188e48e86228fc724743f148d1923a23f2447c91d111d188e4718622919f23a431148cd91ca188a2e3c8d30b8d232e46785c6919323442e34577919615da3fac8cd0aed1f9e464857680cf1fd4033400f8fce003a129c21b04a547260d281fd8c0207f28e3c5a50c1b17ec306455b8b5e17dc2ad50a58c0e4292860c51d2181122e020848a8daf087436b50fb844643ea5d5c225175543a61be90e8a1a7))) (q (q (ReplayFast.packedGroup 6 0x1a1c87d4da9807608b2092c6050c1204921c9c2e30c0a182417382f31c6236a4092c0bd00e604921c8c3930aea0e429c8c0bd061e0a7a9c7c035213d4e3603c807309bd4e2e68586d2a49b1adc343875909ae49329c3c061270d4e26189829e8fff1ffc06a53878cea43be177833721de094230ac6150c361b4a9c2c11922f54e0e3b98358a65701140a3932aa7031c3421c84dca6ff17dc23f85170dc2106425a524b88c6197c025842682cf13bc92540bb82ce02ec016416b8c8e05aa9bec07326394dee7a98fd9059641329bcc29d054602dc17044258096197c2318424a6ef1af433382d10dd94dd6167804f01e14dce0a98159096d4dc616881f8a67f0d741c44edb96761a4c5754be395ea1a445754be197c61a445f04ecd9db609d413782791d993b6e99f827704d63b6a99fd33f1da14dbe163826b1e7d4db67f182c71ec13f567ea902f1fde0a9c8254fd5a6da0aa415d8fd4a6db3f7c1579020a51b1b0c9464f379e6e3fbc7b582bd20953cde9b68f5b05763cda9b6c2c705823f7a61bc7110a761d9a5e5cbcd186e2f2c629534d808e028a159c4df0e490ac6158934d1e8e0acc797534d85724d32158cf6d1fe20ac4818536ba6d60ad41638fd6a6d73d341578f38a6d30fb496553678026008c0c95365802200740c9536384d609bc7ec53618eae2da2103c2070176046a0e4c1c901394d7e80d8fdb055e41127fbd35f26c23fdc1618fe8a6c30aec15f907ea6bf3f6c82b82c920894d76024935b8cce090290dc59924354d6640988e0a6af0c4412f52ab8b324aaa61cc3d518714d560668144a6a7145430953518cd608fa9a7cfed1ed20af4824534d85963f3a9a5c04f04794d2610883aea68f48840fd5345a14647ca9a1d0c703ed432e2d1819f219548664149218a6831b0c14e533f84e23f1a936c5eb24da48ba99ec1a1267716948655339a1464be407453378b3a45ca99ac785122907e6333823e83e307c42df81f8a66713342dd860ca6631f543eb87a922814cbe8b1920ca65b0144995c0b301d54ca605b80eaa64f1d9c26b875ea64b014c2b1532380a6015c2ae53218c5a005c31f81910f2244ea98fc6270e494c7613287a90d0e1f4298dd0a301d54c6628d8caa8b8320d445a88330c0203f421687e70b82132a908d21110614c5e41880cd0be2484298ac5ab03794c4e3318790a61744dc985913aa6230d5c3bc87770fa54c3e0f28216a61b1e44334855ca61701540c853098b9e17441e6530785160b62982c7130fae1f542bf87a90b9e157489d866922814c0e0668501027d4c06242802c8b23138c27085910bc20822786c5af1e194bfe7aa81ef20894bf67a481ef20514bee14f86c30d7a1d8a97cc04d00a21572904c3cd24120f1a97bd1630fad4bd6082810900593e861f68fa0a5e702cc08f52f1a28245963e991650fa93c462858f10a5df14743888764900f1c4465544c391a62112220c5df0969018e0d0879f0bce15142d285fb02f243940ed92cb103620748a483ed1452231c41490cf11b607ec0f9855524ea130c03180ab007a04b4220848f0206102444c8806821710ec08584dea4870d941ca51d5a48610220f0c1e123a94bb614582dca5d716642f58831145220a486788d703e61554247860c90eb1e148c4817f07aa0d0443a52e995460d0455452e78d36023c972c7f911dd474619e865323a22192865c1770bd6432c8bc52e389ae14fa970c04501d54b7e3ef8acaa5bb34ac3ed8d30a15342a49669214a5b70a2c1e352d98bbe1f5296bc1e706b106ae0d781aaa59705e42cf81db259521e61a083e310f242a296ac59d0b4e2ab256cc1a1033e2b62969ca550fb2293a968c7130ebd47c62fe842d23e124562ce89150aad4b3e0ed91aca153069485452cd906e21f2854c3e321514b2e0d2912f2391481e2169206a5931f7c65b487590ea0dd2963ccf710014b163cf879d19b14b0e67687db19c93e1617982f505da3e12960d0250f66408295dd2bb25864b0480c82c71e894b0e15382bd05763d1a960c2af05623d4a95dd2bb1fb23cb415a8fcca5774aec79582c11f9d4afe15382bf057640c295ec2af0566413295dc2ab05523cba5c4d0511ec20ad48124b8780a619ac12243e997122e1c1f983e917312e1e5c383eb18c12e265d383e507e22e225d3c3ed07c20fbc5d344658b46119295cc19f225e46b295bc05522193c460428f10a40f02149034abf834a068453644658b3a16ac55f445788ca115c2ca467d8cfe19f42ca4d298bce155a560cac10b4a34a295ac19f225d1f963f283dea56706840de52b199ae4abe6a183f117894ab63c28a1a954b1e743cf8aa4a5471e743cf8cd2a54329543ed8a4ca4ef1f6c65d524785a60702627c28b0799230e149864290eb230c43a485590aa218a3d8c7b1189d2a1e0bb81bc8f632a2c543820f042a2c243d8924718a949c60cf92771899491e9239271170a05e42f7819f221e315c3c283a7184149c69508b84a48f315c9388b8514160e9c923882ca4e32e149518c2924e24392951cc29033e439440d8a291416316493392a2a55720bc93a419b810606e20cac19b002a0652954c083140149f628280cd123d49de8708832950f2a1c93e8c50950f2a2c5438b090bde1ec40bc927718aa31444b9897518b217ec3d58edf0fa61f5c61985cf0f6e177c3dd8711224a) (ReplayFast.packedGroup 6 0x359c13682791bfe39a42c486810b920b72082c5d707ba0e042c6837702de162c2ea877b047208dc110891b075a0e9c1c98c4f2726180c304857b0b120b742e485d304b6041410b45c984c6008403986430d6e0c722c4c28f051a096c6ac457b8af609b454e457b8c0e180c6a28bef1a990f7648d83a70baa175c1c98c4f05c64e4c152835f0af61624110823704720ddc1c082cf1aa209e41ee826d1bf637fc6fa85c91c1d0f762c585d50ef60e9c1c983dd1cd21a0413186a300421b243214d59a766098a1eec58d0bae05bc1d385d50726313c152835f1d0635646b083dd2302396a6b0d1811ca90f7632783dc9ab317542eb8393189e0e9c7418e2487bb35641ee83b71c95356635882e3110a223486d87f111d20a1485783b701521cb4728825b0d4535466b38d591afa35842e4c3b71c7916262c482731d0635aa2c4ce831bc515ee48d83a7272617542c585c90af60b546368223197e1a0432d82630d46004401085890dba1b94321910d0ef60de489d4cbf997e35e41398de8997f09d46a8491b874e17542eb8393189e246c63cce831c752e661698d8692370e9c63c873d1732246c1d685d50bae0e4c62786070c0617242bd8e831bc63a141c092a1227637048af8e7b0aa6324696e8d2e8ba7088c1c985d70ba6163411b837705aa05bc062825a98f32e641d683a707264e4c2eb858d18f209bc65f8de31c06088411b8377070201b40b7826319220a3412d4cc38d0e098a0c1c039030532fe1c983a70baa175c6278e82992301b4131809d0d0e096c082831c98f30e9c2ea85d70726313c63c4b99874e17542eb8393189e4e4c13a8b9918f33a0c73f4b99a7260e9c13385d50bae0e4c627873d153b3a0c701491b874e4e4c1c1891b1c724f0c6ef873d18f1246e1c28383075a0e9c1c993930c06182448d8a9d042e32440a9814d03de0b846c18b9904ea3632648c6030c12085c0a98159029a0b5c1708b991c160c443b28c910eaa1cfc7474b998e7a4eda54ecdaf04ce09d46d9873d1b8d246e1c2858d0bae0dec0b783830efa0eb41d385d50726313c9c9835f1c6a36dc71d807d0c0e18241d98da50d1e1cf46fb838d197e2a746618b990f3a16ac0cf81bf12361ed26d2cdd9007e0a947058e3f044619346d282351b0e21040f792c78ab20f6a950c2d127460c62934c469014146061db918093a327544ec87db13a1457e2e985c908c6109405286a901ca457a8c0c6070c06437e9618cea9d07181c3048e83198233b41f88ba49d07181c3048e8319b20f8c5e34e8387d60f945cf4e4593621f6c4d346c98baa174c38486c89c7b437c4744e17a58e08d212dc63304b600b2709cdd91aba09dc71f4da5808a01b404e826301b646026cbc68104c516262c4857b0d021d7423786a698f309d47344ba7851a49a239ec6810def01b413143e98d620a121c9d3930dee0e9c6cb83e904be09741c9868100da31e21f4c73d06ee365c1d386f72726175c2ea83cb07d2380c13782f105ca39fc741939b1c490fa6303860905da2e9c1f48dff1bf60ecc661439385ea31dc1c94c918c0e180c5ae8b550fb62d625f7c1ef17232d7c5b187db16ad2dce9508a528e7b0e9c37b939319221cf41338b731c264f0c152835f0bae175470182f517220ec41e583dd06f60de44438e171b6633dc32b803f04691cf69c986f719222dcc5f7873d1bc532461d3825f04ba1a040368c911bd2354613c8d50992309d413993be98f70d0c6b782348def1bdc1d393931c8a31dc6fb8c910492365a63bc68704bd1bde1d393930dea1bdc6488d9718ee092470d8c7b1bed365e30386031a93325c6448c958fb6324a648c6070c0631fe66b8cd10fb6336263dc25f04ba1a040368e3f0ebe357416882771bb131de18182fd1a9237da39ec6070c12325c5c783f118c51bde9c986f718ee365c6a48df70c0e054471d8e3d0f960c1c39e8c9098ef181c3018e3b06161f2c5c6cc9519221f7c64546f78c0a18240908d970dee0c2c71d46f78c0a180c5c68c7f0dee31dc3ed8c7a911720144454d5580e609726a4cd491aaa365a6a4cd551a9236943408dd1874e097a6a4c2791a920e9c9de4d5580e60e9c12e4c799ad609e473f4c6d98da099c1368d5098db35541398dd0971b18143048a13171a03f463c4c658d5e1b4a5c8c6070c120fa45c88c6d18c94f0e6ef8e3904ce37fa9e0c06d04c14efe12f825d0d0201b46bc53bd80da097242ac85506714e76340826096e72dcc16c939b273a382a5b9c6050c0e4e8c5b98e0ba77a4efc6e882751c154efe13782671bd14ef66ec8e3f04d637da9c9c603277a37c660b87db18252dae5b5939297df37441788df096ef04ac19e4b6796ce2ddc1f68bee96cf0fcc1f78b66a77b181c60d53bb924e1f325b5c6050c1203fc07d8b6aa773049c10b53b7a7460c7a9dac355274d4b1e96380d2a76700843214125861e04929d8c05f27414ebe17f80b10509094e02f8252a75b1acc14253ab8e764ea6339869aa74f018418493a0a74b01b40164c6d87c631b29d1c67b0c0a181c35b87570e414e8633c825098ff18143038609172231fc07e8a1887d3181c30483e88dbf1b7c321539f8fb634d29cec6050c0e1b0c343872aa737181430386c30cf61caa9ccc0bd0e514e5e0ed85eb03e54e5646b92758b3249d29c9c6050c122d9407e8bd69c63)) (q (ReplayFast.packedGroup 6 0x48925facbf519e21a5c6014bf58d261a445fa540d883237daa04c7930bbe173c3b884192811502e2ef85cf0ab6103c3b894098cc612d23c3c55d0f0e44eaa03c19f03f5501629b8766a47703f423d923b03ed500e2018470a8030a2c98453ff8e2231f29f7c47b27dd4fee9fd8cb0a38b1eb48e253fd859e499a210c66508414fee3c28d2a952303ec07e8a90a7f343e440053f78b664f6a9fac6c7090d12662778498a7e711dc2f253f1a10a12547b453ef89de132a9f6c5850fa1127e2d6849ea79f4f3c65b53eb84720b629f4c11d062d035e1ff80d6a7cf16b497c9392a7cb199432d846ca7c71eac05353e1945e050235ac7110a421ad430953dd8c024f729efc7ab0fa14f7623d80fd09de3b6c0fd856d119220c29edc51b0c251a8632d86a0a7b31ea43e853d78852102a898c47b115e232c2b691308c7f18b431f8790a7ab02240df53d3809e48ba91bc625246d4f46315863d0f214f3e3c28d2ca79b3bcc13153cb8c5618cc3514a258c4a289231ac62d0c6a1a8a9e4c01101d929e6034811a936f29e404389b6a43f015c90f53c7874e33429e2c381277f014c12153b788d21aa294bc053252d4ece07d81faa74705a41ad539b84ba097c03b8ef2a72716b424f91db1b0d4e2606182a2a70f1af415053758442089416b4cbd997a0fac1f18cd2997b339c1f88cbca6c31cb43498be0a39711748e5535b82d20de41ac535781f60cac0a053538cce090a980c6bd0dd1289631786e8943b28941f583f1143921fe034809c877f21fc1df4ac5958a101455a5103a2060f6a96ec19f24914b563d587d6a57b181c5e480b70bca1ef415052b78ee641da955c6630cca158a950c6bd05394a5e3338244a4cf02dc076524785220f32917c66b0485120e3888482a43720cc8a48e54a237446c72a51f78c0a10cc26c51e98a02478e2168edaa35b0a2c18c480f864e203a8d2c0bd063d120e46f92ef0bbe120c34f91e8a3031a7c378515f87ce174a890c6dd0c8530de32f8c370ebd2e9e18f8ba706393a0e28e8e82a1e7199495b41078866041a877c06d0141423671a88fca0ef19ac3c85071878e0e6c18c43c18f0a155a13fc3d304fe0f02813c0110026046a76dc47b01fa07ec8fb84ca9d2f3f84721902297c73904748873b1d2d0ed61da903720ee0edc83f43b5876a40c41d99026876b0ef41da907081c33b6c34b8be281b7036c070802c8b172da432d858aa1073d842a98f24a00f189c31786a69f97411c82885531f5d3eee7dd90790aa6420a770d047209212348264e8fa0fe41e4246907a9d0b11d4237865f2219025603480450141024e049800101293a0e38a92309cff259c4b4802c9cf71eac3d283589cf3043c38f84e294eb1a4c3488a749ce309bc9c3487983be21e272dc5f123492a1e0d08a869cab16ac8c84e518b56490212dc22304b5072602381c89c97179c90d4e43854e4af2560c465158138fe0d292669c7b16ac8f14e3b8bd648ba71ac67b26c1389634393569c4317d49a94e1b816e4dd2709c5ab25a9237e30388de846308641184493807a124a25fc311097d361e2d68d86970f0e1c5c34e0f89c6138421d93009c071ea43d29141224a1f5226cc547224102fe2f280bf09b137fe04292969bf7423484e84951ee137de2d685f3226d37d61fe84010bea14bc25a4df187fa0ffc319862b0b6614d4351846c9bdb0ff431e862b0b62157489b818d0f21371e00c862b048123f67668dc711fa3f2c1398ee09bd308a415882c926d5378e9bc82d89b1b17bc6c64dd98a4a375620083ff24e5371e7668ef51fbe09a48034dc18bce4d0c93a4dbd8c8612144d786429b6f0f540ee81f49b6744ac86391789b5f067c99d4da5a55607f26c6c17f03b643ca242c7df134d041e083848509bd361e2f9855c9b070a2c11c82d69643167c5904c1d81fe276a4fdc9fb183a03ec50249fb820203f44fd4d7d817a1b0c9c44d4d9afa353471082bb1ba935361548d4c9afb38e46ec82af1c3515ee2bd8e389af314a40524d6f91120c7263ccc791ade0aec1648e429adf37641618dec8e131c3c3848642991b36f473c85531cc1289651283e314412e365c68c8d190e1f646424c8d8fb61f746464d6b92f225f43214d679be2306a6b0c0b7248d357603090ee91eb086c47a4d599ade0d2265fc06d01391a6665f8e128987130c34c4d51844a0a8431c802c9a9b0a9c6ef4d45802e03c263cce711c720afc6ef4c6d809e4d6a5f7c0b705352e663308a9d809e090248dc68104bd22163b683488d931b246c38d8b0576360a364c6c91bb20b046ef46c9857a0b1c71c45d383be46b22e4c6610b1b0124120458b8c5e1bb21eec55316a50e4e2628a4282df175c2ea8c4e820b0e4c9c986030c120e9c1d6891b020a0e0c0b78c6d197e1a0432e82630d4e1a8c03983dd0622085c29b815b05a61d8a2bdcd6704e6377a0b7c105070a16342eb837b02de0e0c48d83a707264e4c1af8d5d1bb2384c71a8db704d219746fb868104c601cc008822302c6376471c82a51c760ecc1ee85890ed20d240b0883b110a23941ed8e4303de2e621eec2d927460c72082c3a70baa175c1c98c4f18f2246c1d693930c0618241ee810505ae0b846368cbf024a1a0432d86a30eba056c10b410587ba246c1d383932726175c2ea858b0b1a088411b823906ee0e043bd816f020a) (q (ReplayFast.packedGroup 6 0x2240418a2a936f26dc55644278cbe109a9d7c6b1275d539624684470811538e2a98cac91cb194c01f88e506e551d632d889e8ddb0a9437646378c6e1baa9ebc733098a14429dac58107423f9a30cc85719ee21bc30c51b588d646d283ac6e509713f9e6ba826300ee1652472c8430aa64f5a1b9c37311c93f9668582349f73076c8cb4fa788c647327d1d3b50465283e09984c5141d0dbe00d801301410db616885c886d33e8c1b6836906de0d847dc4fa39f463e9c7fa836b1fc93e9e1b183711fcd3e8e7d18fa506ca3e9a1b4c36d1f6e0da47e1436d86e60db41b39074a6d751d45674f2b8036004c04e42b185624dac16682b71e55538639a8c64a9bf411c7f5826720191dde3b787770711216e1d1873c83af075c23580a4868f1db41a348098cae0dcc01f8232820702c436b81031012216aa6ec01b002609841468240a9b709440038284a9b34cb4995846ea9af178c10451cd8cbe1a9a8aec5352399035e2d4915c813316dc06b802d013211baa6ac5e90a0a471aa69c7150ec5534603492f2a42f22bc51481db242d06060b18180a99f10d423954cd804e006407646698cd2482a1bfc37f2141532e32e8790a98b0074011811e9347004ca624485890a268aa64cc170fbe3052a63cd7504c61a0423954c5817a5262a61d4bd16bd253e4a7894d07c62512a60c5f11a211a669cd825f0d021a62a5fca370486198423954bd8fbe2d6a9a3c1db0b4617ac9a354bba6b205029dfc1e523f242f42c98d7d04114df61949004a6c30124650c66104850a6e05e829a97c34d845f0869719414dee1c393bea63b074404e4f39a6f63ce2935c0bf24d5469614e91a5054106be98e937d035e0822a5cc6c505414c362d885f7261a157a186c249061952de00d8260a96b012412154b3807207bc06954b1870648baa57c06105de0942a56c06d0145525e0f78b00a6f7525c9bd82bb057a3db29bdd4971eba0b1c9bd549785920b2c15f8f529e733ce4a4b8f2d059a4deaa4bc2c3292d3ce67f08f3905823fc2779cef3247952ae362829c96e305dc5b8522b8bfa17a49154ac588f613bc07f84cd2336461a55ccac5157137fe2868dfea95314149108e3ea94f1e7c8bf44c78ada131c46454a18e2a5202100c4f92942159c46b8200a47311ec27780fd0be203340ed81fb286620c441a88ad102248e2a52c65d246e1a9aa37c01500220d643188262a8cf112c204538981620a0261cc1dd18711b1e363829e8b7f05e495c4201840207fc2b585be916b22bc514946e8acf20d4a3388b50ace133a909c0fd145222bc3eb86f5242534a62cc8d28812b051c04a53398d8e4e222c4c2230b114c862a39338805300a4990536f85764dba2e0c4f50b8143de2cf90f6a41b1eac90654a3883a1c4c05387bd0ec61b848b1520fa41e1f5a9cac4f929424e52a19c0fd28661332a50c4f928e5527e68287dd1a1152763708766a9373c34683549985ba4d4c16b5497858a3cba4f7c9ef010a2fda122c05304893e3678f81351f192fee4fa808517f5525665d87dd196d524e56587dd15a1524669087dd1a4d523e69e87dd1a85452e044914aa91b008401383ff0236137aa39c8af145203f48ebc20103fe15cc8eb43c18b460f0288bd473222d39e628f8e78820f147c08354858d3e5212a45c04f27f952262d19192a90f0c9c0a154858d3a190a941c5492505520e84e9035055a4142a40c10f0a3251fe23f84e08783179c1e0547d833e4c529c0c7150f314a1e23f9286a6ff151c302847f0a2e4e049bf51758c0a45d220dc41b0ab93a0e23f8e82a8f7181423f8517270242e437086db22b14a2623f9288a8f304045225477814a1aa447e54758fb62b42a39c259063d51c644c88eca8df03f4909d2130ae6133aa36c0fb1bfd49760ef925c8a2711fc2899230a7e713e42f4860d11ae28a44579216a43b17a490e537fa6fe4fca383c51708fe4e0430284330e0e4564370841121714566321847722b116fe2df860ca8d74b54660521788f603f490b5469947e13e46865467906a28a445a88d7266549ce23f851724e5519634f846ca8c7288c27c8cdea4bb03ec92e546188fe237aa2fc52524e551760ab8766922310e4488544188665102a2dc69d08e1249e4938202a8b344fc892455782f2155aa2bd13b0ac616bc86e4e039c061f4aa2ac6652219448e0b89122a8a700d4329823282d305a40ccc05303315146449884ea3b715748ed913aa89f014c11e48ff91c623faa26c22704460e921a5c34b25b5512e0ed81772571512611b82d6a88f09b49d8544581ea430a73cc4331cf1510e1138225078d51060878715122150fe45488dca87b1b94170444f885a13a4227543b863a50e60398262a2ff06941f6917ea86f19943319136a32f06941f691430492465aa1ac04d032550ce45b883903f544ce8999192a8633c341c2855aa85f18bc375542d8c761baaa15c19f216607eaa14c52b081e12daa13c069005950960cf81a51545508e14582d6a84310ec86b541f96a62cfc2028b48a83b291c5198405147d488e91184b6a837129c9144047808e064aa0cca2f0285505e63e80fd142d4f869f081fea82b14c425c54138a160512a08c64d046918661a4861904692cb606581f696532ca42748b2ca81f01cc08d5225a5f203aa35ac6b50e2214842e685cf09ba163c3e84cf189d2) (ReplayFast.packedGroup 6 0x20c0438a8e9897325464b4c499da609b47e448a582324a223e4c5e1096906360c6856082cf13bc0b3449b9156126a2e1c5ef0b5222942aa45c18b821f9c2e192488adb17c40ed85ff08f613bc76d9249286615b441887c91191311e0ed950722ed310e2d49152984303f427a842d033e481406b4203833e03ec6108202988316a461dc085240530ce2da9154985f442c7794b7b83b603ec5bd4c29805600640c89392984f455c24f8df70cbe01548e5845d0a5a1a920fec1db1c763c4c0fe4c25a18e396a1bfc77306fd24760d0891c984328bc6ff4c1f87d62dc25c2cd0b04612e0e2f494a8970317ac0ed922122852dfe01b946696f70cac06693e096f34b54385920c96131a7ca4e4b07810a10b407f84f50286466c2674b0383f6235c2b5860c912b022444a44db8b2a136c10445bf83b6167c2df4aff8b4a2a1a55fc5a5151706848c84a858bee4dfa505d17f259a38fa504c25f18ee1a243eb4837906e4852503c027005607ac9414a058a3a48c2500c79f1f7127fe1ea917293f719743c786310d4d270e0bf8a0492e72c244b98a8b18ae27ec4e1821318524a4c10583ad179a1e7c5c28c2118aa076c85491972549270e4b9927f04262a2a4b9c9c30c1625cc93f49fd8a0a49124b9cc57138627ec0db925f0f622f34614897512e631543cf8b0913fa282c1068b8503b6465c60f9279260a448c61949fd8bd606842d291912292236ca6a8c432256241c27c8c3b28c2312a4e1cc5918a227ec0db87b1179a083c10a915709ce270c6138abf14122c1c5c1808303b627f41988c53150a14b46248167188127f6504915709ce280462480fd283249224e1d1570be627ec0db820f179a16ac4e18b0913fa2e14505808329ee0cc45008c4a93fb16ac1078cd51702281c3cf81db010653dc8cb942b188e307c4edc0f525b1270e2d584e7041e458429092a913b62b6456a89c315fe2c0c34b920293b74aa42d5820f13b627f45bc94f71849276e3cf85ab041e38f440d8821145222a44ff89db16f646145bf49ff83b6465c90a8c1f24f227fca7b8c2e98b331640db87b124fe083c10a9157170a49fc62b8bcd0b561f645058c551612020ca7b8521189530760bd83c09797486c9324bad810646c2502c5ef266927ee62b83ab26662a2c5e685ab13f631643ec8c55041e2e145428c4b2a66282c0418a04950b14848ab87b0940b53dc58449fba66627ec60f83ab151616ac5e691710f56083c9378b85189654cc50580fd2a6927ee1d58a8b13f6315a500d15727b6148405286a917963bd24fdcc1d2a660b8c99983ab179a16ac1078b852a6e45c43d594e90fae28045028c2f13f654b2500cbcd0f62455c9ed84d7014a2eb45428a00aa6f067c2d58bcd1416020c07d8e552856206c0ed8a2924ca2c2a60ecc1d2a6708549994c1da666315c107953302023072a99c4c105c60484a999536aa5b020ca9655378b562f34a9aca0b010630cca968b84aa673b7c5c28bcd14160c9c7c583f318b14cce1d583a7179a4a4c93f8edf26664b52a96c1df28554cce37a8c51151630846198c5527c61c4460f8c4b11ba282c1068b85033e54b246ec5a501060c9c27c80ff0286202c40888af11ba4ccaa98c52d22ad48ee2f8923aaa5f076c95c47f58bfa1fd2a96d33b161145a62b49168958b17a430646fb8df62b12a95d12b09ce1d8aa94c65b0eae1baaa93c4a72395549632f920aaa4716541d193ccaa43011479580e8aa3f16c489b415d80820572992c2a51d5d014e02983810479071e2fb932480d701ac0e3809caa3b006c07446cf895a1b3a442c16311094d461529350947728ec06889d2aa33546406580cf168d546e0688a3eaa3328f406889d4aa2f0a9407755158aa601043f7c1630eda0dac3f755138aa601043b6836b1139475e2d9851b251e48c2458c8b11062475a992c057264954460d58594aa1f10b427a84ceaa1b1cd43a38e928aab05e42aa50f7833e43da2abc5ef0aad4b6638f920fa5b2483a0b3c0cd242e202c0b353db8be616b49ed409f808a027ca85c01b01d554262f7817903e512662f880cd0931468619691a0a477076c06684ef2475541e90b8826aa0b1c7c3ea5503a4ba14149105501858a3c1aa09c085282553fe07a813ca167067c85950e1a1c220aa295c5e10ba214ac20980e3096d53f623f90c3086612dc0a3846ea9f7129c996537b8cd64deaa33c64b28cd53e60f287bf0799536e33c86b305fa536aa7bc1db01fa50aa9ecc25f18ee4f62a7ac5f7081e12d2186c327061953ce039830f04b903ce5e486bd01e60a82a78c53f0ab61502a77c0b501d5007e00f8025023d53b65cb8e17978a1e145db4003877a000a165c2cb0ca6385aa17c625285d4ab652992ad148d53ae111822506354f3e9e78d3ca9d33b7ca5593410fa11d1629891ca8e731d1439c908f0e5e42423a2d09321321d1484d4e43a9d24afc7219018a9d33f647f882ad1f9d539e2cf81db02fe4ae2859c0830b3e42cc2e95247805a442492351998c0e1eac2ca85db0fa531ee2f79198801713ec45a400583aa07142ca4003800a215c1438003001631ea002ccf710de0012129c03504a60d5484f52ab85e21bfa3fac42d0b561fd43f980d6a4a71b843214d5987f6494a556c6170c3e356411a4a2ba556158c89d84b10b5e482a4f7c30f0d0243ea4dbc9b713de))))) (q (q (q (ReplayFast.packedGroup 6 0xaa47b642b99eba0ae47a282b71ea50ae616682b920313d767ae9023056a4132932d0dd26f644da92fc50119f5493e31286270e4548c60108027023520be417925c96f7141c5bd5083817a046a16fc7231dd20b7a834c231082e422245dd169088e3b9c45d93d682db1e9c0b64f57a1063d5a832d23120ca1d0c83452318e621cdc831522183ca493a906d41701f651e2903c3ab042d263e197898e8fcb1f9411a51218166052c26b80732241283e2c993b482070c0c08142cb80760b2a2b8c2f7141d131e2b884c6a40b3754a5149a38166268a4c8c043132147a62d592b2a3ab1954a8a4c298b5230a24fec5e913f915562cf8554a3971eaca7451698ca25392100c0fd040137a632c8de881630ab405847e985a21fa2442c36b1109454e35b9528a263052ca7d45578b3e155a0aec65502b9448e02494aca22f1dbca6550f78bd65302762c4011d8931b602494b085ab0b5463650c781864fd2363c0c30d8d37566ea83849bb337641c24f21861e43ec31793909e2753ac88b4ba7a9d62e9a779c5ab257117f62fe91308e371c6c96a4edb81ca50f2762d48d0709384e2d291929beb17dca144df18be64f9a6f4c043081936ce7898e5a9ad717ac76d4c3b833e30ea691c1a503f933c6022923495372a6c0bc8b24992b3ce44cec2e112e5264e02280b702aa03a2256c4ad0db1264632c91d504610c5618a8e30882f194c84f40b185d202c41f44413882e104c2fc441b8bee106a4bac2bd12e5253e11f823d0c4e004c150493d8ca64e3a367c6510d9e1032495c3132731248666a8249182916f638f8119241d121610590a9177507ce1ea834107c6077c0d28b712a5e16f48b440c98bde03240be81f2870b0e14242895d03b6253c4d78e4523f21e6c76f86390c7a18cc315912324f2261c6b5919712e1170e3c1806282e705cc00743858c7a18ac2e1879107fa0e143c745c392ba253c242899d0b8625146f8893712ea25144d591712176261c4cc81a52471170e1fe8df7134225744ce89af090a170c1d585fd0a8a16744c8842d130e1e7c0d288c7117a462449545c393220ff46fb85c3124225844cc49219c2626ac34884f3192a264c49e819f124230ec52349218c7218ac4904c95928605e46148c948b870ff46fb8489042a170a1c2c3851b0d30a627a920696073c9c79282bb1e41263e0658140890b348c24289a693131efc76245c3928624dc4ae89a11332264486384ef085a10142e14975935e26c43ec89aa890b12144b4496b8f3e06844634387a26e0e1c2ae496586f245b24b1c3fd003200ac0c893d10ac11216242898d135e1f6c4d881e50c16009c01091f9217a083489185930e26047c1044961842a454a4a2c5b307fa00641ff80210a6611bc10a8213013924ee49d892e924337d4490894492bf0fc43d193bb214d254e2d08cf1115e37a24a8c8e1102604fa4a7c485131925263058216928b0ff4200852f0bea12da49cc19f03b649ea458c5eb03b613e407e8567116a2c0a242c9af116212143059122890b22c44ce8485042626ac4ae83fd1272361c8ab81711286083c10a84e70b5625a449b819f2472481c4cc90bb132124e64a189a10b56083c0bc8969042a24dc95a8e7e92570eb44c1448591621212490c0e50dd522c649089a7116226744ae892b128617ac0ee85a307fa25148e38ac509e226644c89075127225240fa882b2292464c4b5494982e205e478689a0928b17ac46b88d9145220a48bc8983074e261c90a896a92730f5c4ba492b926e2574458899d0bd613e44a18db313060e9c4b89245130d22c61088921134e0ec44ce8937041624e445889451256253c1f393e3129122c649c84f90b4617ac30688d7116225a41f192130f56261a458c93911621f6c1d58988927313e42d1895d0bd6183446b947312d124ae3ed895e9243084c10a892b12723bcc8a9892b12a2083c4a2892d12c22484614896492a3083c4b1492b933a085477991531852250c4cc819f03be254c4c7892b12a1263e87b899092a7254c523898f010a059a614c3fd1b0e37dc1c28c28925747a4495501f81fa466a7e9d02d203e0aec7e94ef387fa00641ff80210b6614cc8e5493b9de624ea83ac53101ca41d2901c5f71bd9472e04e846ea33b14a437294f4a33716aca9651919b0e2e1c6fb515387fa006420080270bea455485d852d0b5a488c25a86e501d144e676281b129ad44d607f9486a24718e431e86410c6618ac6de89aaa2430c5408f510b83ba17ac89580cb07ae4d0a863c9431de702144c84e7f83be4b726f4c8d7158925ae1068e7e856337a415848b187c60f944b545658bd211ec27c85fd03be03f445893f30aca232276dd221247d39fe00c802b004e008473f4d23803200ac0138021041e39fa49cc20f1271342e0cf93dc992b085449b4ac589d62b1262cc1db226a464a62bcd87070a37da0c6c5b1031931560ed9317247d17562ed85d50b29314e2d0919c97871abc32986d11a164e3a596ca51178603f46914703a9761832380c3d71659186e380861b0e0531462f58db285130ef41444c41833e31025e9c15701dd20fe371912085130fd441f82889147198c32146bb8d7644e2324c649089605723cac66b0f29132e05993c925e5113e216840508f6113c45184ca924307742d48405019a05e44904a8f951e29c40428bd2951f) (ReplayFast.packedGroup 6 0x25cc32780d306be151c8ea83df1c4e223490f87f10912039436c89d706622be203fc0d31c3e38640238dd30bb2151c2e58d85033201fc1bb83831b6a387471981ef23aa389c90f88192496117c7578e2b1c5212ec3a986e516b506666ab80471ba6034c70c8e1f1b0a0b040cc823905ba04d411085271c5638d423a8e2f1be64ccc178826d0ff9149e70f8d85008e374c06983811b6a07bc1c18e331c3209e43d98af688eb152c2a48681107e1a8a0ccce19008e374c5e6827904da38ac6f986610d020e9c5448240832f053443f40d38bb617741e68e1f0a9615341ad8e1d1c460ecc0cc80d31aae011c6e9804f1c323284715819704f24a0c5f841998a9a011c6e985470332361470f854b0a9a0d6c70e8e23076636d40f78363163d065e2a385830af211cc23a84a7243d034e70f80d3008e374c2a38c6d00fe28dc7198db529c6389a069c0471ba60d8c1b28db526f638ca03fc0490a8e15341c081cd032d011e03f80471b69024e3e58b2c80ff01fc0e880d31b2a00fc0498e2b255208a470c82d704ea01140a992b3107643b42888cbf1be5144633a94ae81a700fc0498e2b00fe4aa4114851103a2386413a92b3108a234c16b8045204647f4111843f1be61d440694511828e0b5a27fc04b28a909ae036931c81a7193413586750d35024e02380931b69011e023807e8127034c03f80931c521086234837383a20292049c0d3012601fc2a3924b1c4e4aa4114854b1c320b5c1b98d950266291c2a9878f1c650dce03f804501a60cce0e8887e81a7034c11482d72551011e2a3854d039a011a069c15300fd024e03f865b0126054c954822905b5024e32e8e330cb638b403f85472496389c32c804325520a940498469014a0dbc0e68db506e6154c4218429092610346c2848925c1024e32d862d00fe4aa411480931b2a408c16d409380fe151c9258e270cb619742e585d9096a38b4714848d147e38cc95482a5025a36140e88511014a36d421f88e480ff38646ab803525520a9413992b3107a218c03f8e290276024c7178741066e0bd471140939aae01fc714813b006a09cc959883d10c64aa415280931c561d4c19e40939aae01fc714813b006a09cc95988430ff2151c33d8093254a088c00b8df300be023c21f8447084e389a049cd5700fe38a409d803504e64acc41e886325520a94716874d067901fe6ab803504e64acc41e8863255208a404980d31c56108433d807f1b2a04bc1998df304464d0c95282da86674aa415282ef066501fe6ab809301a638ac210875b087e01fc26b81510a8110866ab809301a638ac21f803504e64acc41d90ed1c5e4ccc6f986810d4a149c39a8e2c8127355c01a82732566210c3fc92a9045249fc6ca80931b0a0b6c09a808f00be37cc9268e2f0e7e149a049cd5704e600d495988430ff249fc6ca807f0296024c715842109fe149c3ad92e28a4f355c9c98e2e89ff1cb4971928888434aa4152853c812709cc01a92b310861fe493f8d95108a234c41d90ed0c9a4eac71791211be6017c33a88f5011e0cac34d407f9aae4c5c03f8e2b0126034e95482292506108416d40939aae01fc715864d1c324c5c01a82732566211446988430ff249fc6ca809301a6361409a815113d5034e3a8869b0cea19cc6f991211c5d024e70c8d5704e600d495988430ff249fc6ca807f262e160c2bc85350a4e11cc89880351c3209cc95988430ff2201495482a50452151c6c282db026a43cc0478093148e36d4003817901a501fe70c9317255208a403f8bf91c5e49ec29a853305ae00d413992b3107643b45fc8e2f266637cc34088430ff249fc6ca807304464c5c2a4854d016600b402684fea4f7386401a8273256620ec87693331be61a0495482290d4a0b625fcc273006a4acc42187f924fe365498b867b0eb60c546f9805f011e02440938135036e361428884ff89fe36d229ec489094e264471344ff806a09cc9598843085213fc22e8e2702ba243471944ff84e600d495988430ff249fc6ca853d17f21d2c716407f9c324c5c21f84ff00ba017c03f8d951be64cd418a8e2e89ff10fc70c9317006a09cc95988450fe2210c3fc883b21da4aa4152937f024e04d409780851b0a365493d8e270cb214f4716874b272638bc33d84d7224237cc3ad84ff0912185436982510d5a0b8c3925393806a09cc959883d10c64aa415293928a7b00d413992b3107a218c95482a50eba12ac29e84d71c5e1cfc9c9c86b1c454dfe70c9317006a09cc95988430ff2022c99a8e2f0cf61d6c3528e19262e4aa41148e2d05b606dc2a3874b02ae144452389d302f236d29a1d2a9054a44846ca8e2305e60cca99ac03504e64acc41e8863107643b495482a5266637cc34086a51c5a1cd419b82e305ee43ec6ca46a58cb61d74352533385e2511a98bc5cb0af2184a210c547087e112c71384a508414ace95482a5213e08b432b864d06be38cc9598e2aa59b19ec95252b58cbe11ba941c547250530f62a9849518794ace2a585470f2d4aa670c8e1f057625ca952c54b0a92196c92b529385ae1ec2944c73f1c5d4a0e21f844b089a389ca0d8e28a4ff0174097808ea4f7151c02884272a4e10fc714813b0125408e02285490a9a02cca1344ff8a7a13fc71445118a8e1534a1a43c988120f2428848bb826222ea7aec5f7097522ee24688ba9e8b)) (q (ReplayFast.packedGroup 6 0x190a0b5c00f04aa002402385470ce21a040b582791d260ddc1c18e4f1d2a399c10f876d058207bc11482d11d5e2c142a98e8684533a5474887350d5e193c368895b222505ae340800f04aa002402382291afe35dc6b282c103de0ddc1c18d5f1b02087c3b6829505a235ec4ad816a852b151c7578b050aa635b2114c009008e189402482410a921534112806d005a0a4414683a71209003e12a8009008e08941af85490a9a372c1658229052a18943408dc504f2003c6a583831b7201240368dcd1b76087c3b68241005a0b0416880bd051a37246c782f712f605aa14ac35f0012011c165822904aa372c112854b0a920a546a58279001e37146dc89ef0cc236ec6c7864305820bdc4b98293051e31ac1d98dbe852b089406385dd0bb617642a4854d0b0a161c2e58049278201b4016830f052a0a34a6e87d1041236fc75786671b920d1425e82c5185a2df41f58c44859708942a585490a8e0a046d682bd04ea09cc6e28d4b13de1a049258d8f1b8602ac0958659046a210c40280d5068a0a1e35e919484ab00240238255050e36b4165826704e636c46a5868705bf0c449e042cb8012011c12a8281050e36b415e82cb1b1e0894063835f0bb6152c2a48585045a20f4431853d1b621a1c18883cf05c220fc3e982de859709541438dad057a0a040048047044a031c1af8d7d062a36c41708267259a08b46e2883d10c60b9c6df428784aa0a040048047044a031c1af82871afa0a9417092cd062a0b2c6fe8ddd010208b441e8863044a35f406382e1259a37f40408e67054a3974173c2ed21cd0b2e0048047044a09541438d7d1256031c1708315259a0ec41528313050207bc165808105ce0bb457242e784aa002402382251afa031c49582e1259a0a0415283b1062a0b2c040835f07b6221c67b8da91bc10206133808085970d7c1658dcf045a4b1c42042cb862a150a143c2550012011c1a482c103de0f7c29382871b22364c139868706224f046a3428784aa0a040048047018e0d7c055812b102e200467b828705c20f3c6e782cb1c190a1e11292cd05ce0a1c34385439b9e09d470442e786be0e241738dcf07363892293c3df058209541408009008e0d7c2a188171002200c67b85591b52373c29383b107b5150e1af8d911b2608b4293884107624b1a1efc2c104aa00240238225018e0f7c12a82810582002402382250a86099c1af822d107a218c29e8da30c9a0d7c3f245438582031c6c88817100243e41ef8de70a2309bc28843dfa59a26721a4c25505020d241ef8ddd054a0d7c133822d107a218c6cd853d85de24221efc34904aa002402380c707bd149e3438311296e1ca21efc2251bfa0b843438311050e0e241cd825e879f1a1c18894b725290d2612a89751bb909561c183770012011c11286c3079e0d7c2ee85db0b0a161c1e5892b0a4e0e941ef82c1069238046d88df91b2600e40f783b304aa205a1a4c2c10bb617741e585430a7a0d246dc82d107660e3461145439b3e39f40c1826f27f2144229ec1ef0a7a36641d9838d164d14f617681ef00720b0440b8803100a156443383db12120ecc1378e4e87bf391c73b8dbb1cce39746cd83df1bf9149e36182250a96152434383110c8608e49a043df82c60e34137851110da0d1a1e7c54b0a9219ec33086428693363c6e283491b91060e72e8dbf0306367a1a4c12b0e8e39c21a2cdc9092a370a1a1c2bd05823772173d411046a195c74a4281807600e46d64009850200241af8db91c8e245c724428186ee0b9a13ec37d1ced003e1bb8dac8013003c1db85dd018e176c13e833f079e0d0c155854b0a92151c0048db104460a0434383ad0f620b5c11c925705b90a0600783b70bba176c13e833f079e0d0c1a48d8f02560aac05680091b620d1414090db10c230fc6e54349801e0edc2ee85db04fa0cfc1e78343055602b40048db1068a0a0486d886100e60c546e582ab04fa031c2a38c3f024e04d46a5807f03a24a4a1a2c2e305d60ba46e58e311b1d0d0e15580ad06be07bc5748925064e52cc12ac88b07b5002600783b706be0b94492835f0556003c1db80ad05ca0a0442b886f21f200241c68dbe80130d0c1a280090c3a0952173c27d018e0b5c29342878a96152492c421d8d660f7c39d867310ba069e44986fc818b176c9f6408184de379a007c00f077a3972033c23912e5003e15580ad001e019c6ee83831b7637f473b82e5110a44641404067855602b41af803b00ce058c6dd400f801e0aac056835f1b7600e40b18ddd00cf2ab430c8286801f36ec15580ad001e1fac42c828105ce3972007c16300720cfc15580ad04fa0874063835f069221c4310861f0f420a1c42b800f00b6031407a827d0716016c66181a704460aac2ee85db0a9215342c28d9704ba1f441e8806725ea0444040842f1ac9020609a808113d110be1d6887e810304d413c89dd143a39f2033c05b048e150c2a3857900ae08dc02494c7179a30c461a8c2b0bfe02042cd842f00ce15da062c2230bba17642a4854d018a00b411b89728a4f0aac4b94475836e065a1efc2eb2759034e093812b014201a46c7407f80924c72023c0471ba6034c1c0807f1b690666881887080ff034c70f80471ba617742ed854706ee0e0c1d68e1d079e38cc03f8e23076633840bc8aa880ff386470f807f008e374c16a8e2d0586) (ReplayFast.packedGroup 6 0xc3c14d400997ba0fc45b24007800e00c4063899d06be003c003828100620204116883d10c609540048dcb0e7e21ac6df400986be003c003828100620204116883d10c621042ac825500120ec43b58e730e7e21ac72e400986be00240238255001e00c40038281010208b441d90ed1082156441e886301b21af4421880517560a8c054816b02562ddca59873f1ce505ae003828106be003c0188081045a210c402883d10c609546d3873f10d6060a06cc9730a961534171828b066a24243a8873f1b4e3a4c739830f009607bc7088e810ce20f6c12783b307160d7472b40d385ee0cda040c00704aa36b40078ddd03de37bc2ed85850fa22bec3e58de080630d0c003c007001e002402385dd0bb6151c2bc8081054a0b040188eaf1b76399c33382cb1cbe09040098049270e3594a67844b07962fdc2a9827c8103001c00782550012011c5e682d1010239b46e48be303de022e3af8af481030024023800f179a0b4400382552a1a1d7c60a403185820b147364007818e02041a4800f04aa001c0458031068a07bc57a80d31d12151c578855307063a62069c4950e6a3a2a018c255001e0204003808b018e172c2ec8349097a2bb406981ef1b96352c6e487350061022e06385cb0bb20d2425e8e6d1ce6397c39a84951805001e06385cb010217641a484bd001e151c003808b1cda36ec72f849515da30040bc81d114ed022e00380c701020d24007808b01a717241528049018e172c04085d9069212f4007825515da07bc6e58dc91b861944033803d11ee23e47738805081210fc06989ed01aa05340558d8e800f031c2e580810bb20d2425e800f04aa001c06c8d4b1ada35ec0f7849515d9036639680c701020d24007803101170d140f78af880630b0406385cb010217641a484bd001e095457681ef1b9637240188dc30ca2019a018c031026a23cc47c87f121da2014434933301aa0cdc6d880ab05c61a0487d8d8e800f39b46b28dbb1ce6397c16281350062194424a806711ee23e477387f7100a124c06a80d9000e05e404540818cc2002402380c70bb2172c35e82d101021d7475784b70de1020600487e9008d003e004804702d606040cc800f04ce377400480470302003c040826704da353c2a3924b1b5a1af411280c70bb2172c11484b70eba4eda114c1ef0a8e492c6f283bb0a9615242a39485283d06060b5800f04da099c06385d90a8e172c0c08dad0102353c6f5924b097a379424a82e1292e37720c0c18102d6003c137826d04360954004804706ee0e0c1438dc51d26393c74a81ef0cf21db411442878b96031c2ec8349097a0b9c6a58d7b1b0207bc14342e7818e172c2ec8349097a01242e482e71b92394c74c8e8903de4752173c21b05ce372c6e18db91b9a19e435783fb0ca2019c3b6911285cf08942a4854d007207bc1438e9b1d1a0bc4328849500ce2c3c47c828d100a00b440b80691b550a1e10d864f12b62d2424a8e8b1c9a19e439a86af0eda44520c0c00f04de086c12a80c71b7639b47398e6706ee0e0c35786790692391c73b8e5f0eda193c2a983fb119e10a4249416b85820b1473682c1054a003c136834326ba3592007c00f02d60b046fe416b82d6003c06385d90a8e172c1438181243e20641a484bb1c12117c13c8d528303003c1438e0d02d636c401c82551c22031c1af85d90b96381425e8651092a019c47b88f91dce2054402848b1bfa38540f7837d102e03645808df91b2604d411b818108ea354a143c16b0012011c0ccc2d112e505ae0078db1007209547088009008e0d7c2a38dcf057a09d41398e091aa6492c7028659046a21143f880671c1a1af40b58489091e381c3ae83ba82d70d7c6e78db10072196411a88430852151c204848b087e27ec70a40678e6a1abc24a86d2809708942a58549050d003e033800f04aa0024023835f068605ac3128681052a07bc10f80390bb616140cc94f3277a0b8c3e8804b1bde379c6c8873b025642ac40b404b8b0e53cc2ee93bd0412152c2a682751b4639f440b82e71002162467b804b046a196474342959bba09d4733419987160a541cd8ddb0332378214ac38b04ea0e6c7278e7d03330ecc0cc421f843e09d41398d76843f353c13c8de682d7374403383430bba031c00782550012011c2ed85850b0e0c3c3e88209074e098c036829502d60b9c0f7821f1bb905ae2a5854d051605ac99f42e795fa2c2c1f88ad4852b37841398d68843f09cc6b2416b844a152c2a4828f11460b82033c00f0012011c11280c70bb2151c2e5816b0596019c10f93c107ba0a34a6e8eaf0cd612f47368e771cbe0b1461e421f80ce359403383830012011c0b582cb001e09e401c80c71cda39dc733837713de0d247238d9b1cbe087c0b180ab00ba0fec2a987e3112e124a033c009008e05ac007825505ce0e0c0f782c1044a152c2a480670c8653741ee8d7f1b020a5414790fb16320bdc6a343dd8a92153402493a485cf0b2c13c838303de0b0401c80c705ce3a541bb89ef069239646d58e8d043e058c055805d102e0fec86442e7826a07bc06382e713de0d240f7854706ee0f7c1ee8e4c87bf07bc01c821f02c647541608da10156017440b895b21910d262ec85470b96487c40c845d09750b9e2a38e931d220ddc39a8e4f23aa2d6c4eb8e870ec214c490f42cb844a152c2a486bd0cce))) (q (q (ReplayFast.packedGroup 6 0x34d427984fb09da34045268d1108ea37d4a7a855b01ca06ca143c141021a03241438d351a3a1c7c6448493099e0b9c2668bba899f139c28685071a02502c68844cd82ee067c8af883322924c5469b4493819211d66958d370863167c1eec1dd13fd0a1e27380c90b9e455c309857d0b2e16cc27381dd07aa05dc2ef820f042a0f6c14384df01ea0f745e0850d175d0f760cf81fb106220cc414914903e204dc0dd42879a42143467c414189ce04340648177036e1c4c38881411a3a31f4107821522ae2ecc090920d032a0f9c7be414189ce032408681410b5213d4274828722ae08541edc1dd07aa294c8b98a46850f37543dd85df0b9e269468891250dc21d9c32f84b48283139c6ea87130e16043406487bb0f7a1efc0a089a51a020a1c892948509de2934a02883f0cca199c4b9934108e2054c95d414189ce173c107916122ae050468391a319f50a1e6ea87bb0bbe173c4d28d11050e3402173c20f037b083452641418b9e2eec8b08215175e13d44f1410d81921eec3df85e30bbe1edc2e785eb021a06f41c2814105ce06742b7819f0412259c5d98ba5224a45e40ee8c51104e48ac27384f117624a9c5d742e7819204340a0872d267606f41c287bf19be10c427384f109d611d20a0c1bd0b4a05dc3df82e72676337c67484f702810b9e3df85e3033a067c1048bc1174a0f6c62841bd8bc61c440de819d033e08241d941bd8e221efc99d8344821b1efc086819d05ce06f499d898a85cf06743df933b131906f607a81bd09ae1c440ce85eb0f761efc38b83dd18a20b9c92a8bf287bb06742c087bf07ba4cec1efca230a1e33a21eec0f50f7e173c1ee85090a064cec66d8cdd082253f20dec19d0f761efc1c281bd08620f6c24984cd19be29144cd83de899b067421883db09ce0e1427884eb267611d2249c3dd149d11d63dd87bf131633a466d8cdd16124492218c5a502ee05068a6912a821b03d437a87bf02820434218912b18a2235c66f8a23145222bc26784cd0ae617140fd820d174910c61c281410f76177c2e784e707b610c449a8a45149e449427884eb14664a9c51f443187b6139c1c280f50f761efc1ee84311316337c89284f109d6336c5848cdc886303d41ed83dd09ce0e143dd933d0862332c4c284f109d644946638b09199110c607a83db07ba0e143e787bb289a0f7e89285eb22f2209c0ee84e70bf61edc106933b0ade067c4658bb308f613c45d88b09175d0f762f587bf19d245e40ee882714520834a038bc087b713dc1a4c7df1a4904360a087bf0e220d1499d819f069204341d9cbc10fbe2f121a4ca4f0fbe294a1a2cce90fbe33aa173c0f52256314446b8a23145204348ee8ba4828303d42d287cf0f761efc2e781bd0e3e1c4426b82e722563144470898d131631ac67488130e2e0cac4c7814112e6031c06683b319b90b9e285850f19d234141ea81dd23ee34b48b98d3c837b1bd43dd85df0b9e0e140de84e70a1613e4282850f1a4233e44cd8d0d050f4a9c89241bd8b4a05dc3df912b18a2235c46d8cdf115e45242678573037903263df85e30f6e181c64e897f164607741438b970416083c54c8cb10bd60b9c50d83450f5606c410480f506921bd41ed8ca519720f7465584f92256235c46c88af0bfa20a486784cf099a10ac218847d09b232b406485570aaa1dfc3c18d5887bb2c8c1438b9705ce0d142f1820b1532083c6588a1b036208241a483db194a32e42ef88df25910f6e37a80f51302260c3df8c9d0b9e0214140850b11ae238488588af102625cca879303027e32ac65480c70e36135c1d9c6e723810d2696a834584160eba173c287041a2e5a143cb230f7e32742ef8287194a0b9c1a28a99033e16a41a48c9b07c608546588d6b0a1213c465b8cab28be1c442c787d686930d2410a8cb086934b541a4850909e2201c65b43498bd61eac3df8c9d1232317c05382a2868b0a1c65287bf193a2c8c0ee8981042632c42d083ab17ce326c65c81a507c61e7c3ef8d6b232e32dc27384fd18be481465442e7850e329459187bf193a286c173821319620a0428588d71452485492e8c9b18be1eac937921319550b9e54c819f14360a1c6528b2305ce32c42f58f1085cf0a1c6528a9914360b9c1a1cc2119550b9e54c8a1b050e32943df8c9d1646077435a8cb705ce32a4710857f24de317c101c3e704050b9e35a8cb714362c8c3df8c9d0596317c93787ab075d0b2e1f38b7a850f1efc64e8b2303ba1edc2e78287217616cc8ae82131952184c50d8a990be2342c98c428799621efc64e828707ce0f8c62f8c9b27c60a8a143cb23196217ac3df8c9d0bbe0b2c50d82e7106621ec14380fb06861bd43e788b11956237c65b850f068a246454c43458bb616dc8dc819d268e32e21a1d2d5193632e4184d4a717cd0a1e5918cb10596286c62f8cb90fbe32dc389828685cf174c90a8a990756326a165c7bb0b9e084454c85a52a5e16fc0b88cad0b5e1e1a151ccb70fbe32e2143c98113061efc64e87bb0f7a177c3db85cf22c22814a428cb119561d942b2852919510a062f5890684fb16b43c342558b621e1a127cfb7077a3eb2116c1d503961e1a114d0030612413a0f7c2d703074aec4b9418185b2390c4b9416b906e220a06cceed04e2412a040d00b208a099c137826d1fd241f49b08efe8063194c7f286d2801f) (ReplayFast.packedGroup 6 0x1ef48e48d6b1062139c867918919c21f7c2d892f719d250dc3b1419d998231ac3cf819c82d7076c71d8c7b02e209546978ce110f23332086c1fb02d6043400580c90f7e0a1c96a827e850f067c99d81770f7a1efc2e7898d131633ac3ef9489234633a48a48ce10fae4bdc46d857f286e54aa13fcba503ff4cf45cf41fb82d60324086817700161efc0fd8ce5177607cc96a8cd083f705ac064810d02ee002c3df87b725aa085413f83d5174a288c0ed819f03fe51f440d8a2903f6492407a920f032109fe005816b0192043410a92d502ee1efc3db81ff0b561f5c13f81db033e464c40d8a2903f603d4907819124920a1c511427f8b5605dc3de87bf12ce25a45d28b9f13c6458c0ee8341150e21d440e8bb7105221cc72d837517621df4a0641ff82ee33ac5e281f319ad05ae086820f0192002c0b587bf19ca34dc2188d2b07aa26944d381770f7a177c2e792d50fae4bdc668857f286e47a440e882922f207c487b80c7083212f20b5c7bf0bd605ac414917903fe236c8a48aff28d507fe3df85df2256139c3eb858f09ba0834a31416b903a236457f912b09ce177c96a87d70b1e13741068165999613e450f410d801603240868a6f041e2b242f58165154605ac46c820f15922b3c2d185df0c1a139c3eb858f09ba083455e84f9137905ae3df8aa9021a29bc56788751586083c56485eb03ba0f543dd85cf105207d40b887870afe1f5a0b2c00b25a904363df8aa90f6e4b54551802987c605ac45c400b81921efc2ef87b70dea0434005802915522b241ea81dd159e168c0b28a6f22e62b0c1738abd03fe2a5c38992de83ff04041f381ff1062159c44084f109ee13ac13f8ab315962adc8ce897285cf1c4496f4165821a002c0148ac9159e168c2f587bf1552077406483d5127e250c37a87bb0bbe173c0b28357216a4e8c10690ad137a03d48b98ac30f0e16bc559828111ae236445788292a1e07dc72d8abd018e2adc38d84d7083212da0b2c029021a1f3c06487bf0bc609f455192e902c909f60d883a5062a08220b2c029021a2b3c3df8aa901920f540058ac90fbe2b2c3898165152d06ce635819da32e2fca014c0c9001600a20a0cce5177634dc0a08cd080531efc0148ce51a6e0eac2428cd08053084410586f50f7e06740d9802902fe2edc69788b10fbe08b2014c7bf036617ac37a802904fa0b9c6708bb707aa38ea173c5eb0f7e06cc37a802904fa080c1738c391c96337c38883de85cf385c3c28e3b07aa33aa13ec203105620a446088d90c1a143c11683c11a7a1c44692422d9a321c4469642038b46166469741b39446291c2cc83da833b1eec2e7822c8323337c6928ccb176605061ea8878805317ac27c88b1174a2f141ea81dd0b4648640fa400b8b9e0434109820f14de1efc55481dd01920f543dd814100162a5c10a89bd24ba20c44148c7b1cb607c45618ab7018e16b48ab85150051002e2e787bb019204341098141042a002c4de414182e205fc13e8ac28017084c08687cf014e2b2c9378abd0f7e2aa40ee80c907aa083c53786f5001613ec4138c4718f607c455b8ac3018e16b4014410d8f9e1bd406487bf02ee04340a08ce5041e2e940cf819118d649bc0538cdf19d233ac98a881b042a002c511419182821efc0868ce5041e2e940648ceb033e076c0bb93151036085451493b3144505961f0906c828304340d9814103ba03241ea81770f9e1bd42ef8d370b5645cc6958165149a0b9c5dd84cd2326322440d881d24de22bc4148d1d22f207c42dd90f7018e13246fa842d1a0100a63e787bb0bbe173c3038787005250dc23a8bd5097905960d9810d03ba34dc2d580c907aa45cc69581770f9e178c3db860702ca347438f8711191234d42668bbb0322080c0ce81b1262a334440d834107c20efa101c5e30bb647dc26d41918b0216bc1048d0101ea02148c78dfe82cb06cc08681dd1a6e16ac06483d522e634ac0a08177036e1bd42f187b7099e124c6888bbb02ca16042d782091a0203d4042950f231a06e20b2c7cf0dea1eec2ef85db0b9e181c3c38029286e106425e80c725f207c40c8882702ca42b4457859501ea479a0d9c1b70f9e03243dd85cf0c0e06cc2d6915704fa00a4312943709b208541018e21083213b2101c1dd02ee1f3c10185f122f220ac8a484d31a4a16ac8c9820f1765134e28d84d30baa067498a8a531886341a101cd0d147e1ad428d871f041e344c6798c7304062ec226cc5cf036616b40db87bb04fa00a4a1b862502821f3c37a80c90f6e181c260847517aa133c276820f042a1362276c5ad0bbe176c2e790bb097a4be40c8801d02ca48f226ccbb1092628fa267c1dd0be217f441391788927067c0ee88b52866209c2dd917888eb18942ed85cf261644dc00e8165082a48f2014c5cf0052258c3e787bb0f224504985868502ca1752143c1f3143d06ce10a80c9028206cc107828707b6167c523428783ba0f540bb86f50f6e0a1c23a90bb0a36124c68c8bb7188e343a249c5ef0b3e45cc63d8d251a2a17f4413447583ba0f5467d8d070b3e45ca143c1dd07aa16a41438bb722e62f12143c1dd07aa05dc0cf8c291886206c40e8a291052457c63d8d190e3e320a0d9c1b7032a0f540bb8fbe8283032408685cf09ce050414381b322ae184c2cb85b3042a0f6c27d84f51a0906ce27387bd0bbe)) (q (ReplayFast.packedGroup 6 0x4faa484c0e72891080610588cb11821efc85e841d0dea1c445db88f50422291c1008d1891eb33341f68c8282eb14a4584417382ea05ca46fcedf1197232c698422d845a343a46ec0e525d9037606e91a691a7129c17048cf851653e2116c8cb119e08345238ce111821cb46988ac3217a49e437a822d1906237460648cf9196182c10b8ce1118214c469890bd0f7e376493c870b2886380c3708b090ece4734330941520ea4a3441248cb8fb634ba462d3bf29f107c606581f0918334b43ef8d2e8a7b2384409853c89db1efc27648b9a53a38f2276c1e50c1247e427690bc916b143407d946d112f28bc8ee488b912e222a302c605182d228e17082d7286e4c0244bd0dd070d22361d183a1185d222e9919265245e515a443c5f522e9220e6c384a722ad22061ac836890f34aec16b8bcc8e1b1c344884873809e32822c8c7150b2120de41b887305760af47b84873a6da414241bcff51fc60b0479e482f9fa620dc157882e906f20dc7f648719ef20dac7b1486f8022006c078486d80be19d497348679dda0abc771485da0660bdc7c3473588021cd242cc681287121063848318906f3f4c1548fdc905f40b4153904889bb0ffc20084dd070920964b987fd9c861ff441282a905863f5a412cfe1056e3f323fece43257e0b2474b42b9857225ca2e2cbd90b8a1ff240fc34d1049205e65e8b9b17460f945de4815816e0a82403c4dd100b35f438a86c709bd200e7b28f5505763cc23fecc0b16de2bcc2df8a7a8fe71c243b147eb8b56512a3f2c7630cf61d9a3f1cfc51f8e0aa47e447cf8f9e400415390028f9f0aec1578ffe8e6b0ffc39a83848f7b05dc1f5952e8e131c541c287088f6f076c0cf90e12a111e860128d448f1f13f46b5478d97121e347b882ab20691e3616082a91e9d1dfe3bf826f04da3aaa3bfcea104f23d0a3b5cea31e7e09c47ad475382b624ac3b142b985721d4c3b582ab1e891dae3a9903105823d323a9c2c3058a0ab47a3474780460054078474185de400239dc6610cce4c9a39ac52509bd07ce0bb81f28e3701146b945518d6e1d5c2a847178cfa1a9a352c023002a03a2213c051084d1a6e09d812f1f19195e35191050cad1a4614589728d0b1c7432bc7a9246518862df8b748c3f2a5c6318b8f19064b2c58c461d833e16946b5461980d2048408f820b1e55181660a869117f917f65ba8bdb07e6306a2ecc6290485174e60a87d9182d172e76f83ae8b8b2dbc1f68bea8b77002c8e74589a992304a004cb6700122f3a2bbd4c9181d15d61d680a48ae70d3c3bd456f9b66429a2b5cb6d17d2291c5fb8c01180e06948f14567982e2f9c5f98b7521522fb22b2c7bf1c051566372907501ca14c476d82dd10324ce47ae454d8ec61d9c3858fa68a93137426f86f501ea249c3e6454382f2207c8ad453d81964682293c95124e90f463df83d089e74c8c11e44ed8b0a49aa26dcdf7223e127a26cc31300d2135c0a784ce89a7194401e8408899f02f408f44cd8c9a09dc84f44c98c0e18143934493895e4cb2242c5f722e911d61c2872525e21c82232c78d227510c656084650b32167c56344198f761ef489692f687bf4ad435443db8446089418c43c18f761ef489292f6877f48d400892f286eb0f8c1f38c5a86af00448fd42e781f6466a146c17717590a1e417828084ff077478a925c84fb004c8f541fb87fe0e146ec92310e2213920efc1cb06d10436278914a81931c7c8eb400b8192002c0868a6903f62d7c57c827d167e077c5ab8287032a1e4c5a9817b0f0a09fa143c7ab12b225742ef85cf0fbe2d6c0538b7925aa2c6437a8711169e254c46e8b4913ae1b8420c85310969077e00581fb15f22d7c13e8b3f0d2e04345348089019216ac3df8b37041e4b5457181df050e08548ab89d709ce50ac61d80fb169e1c7c58c428795f22d7c59f8a69011206543c98b5302f61e147658215014909f60058af9019204345348b5f0b9e09f40ca879316a605ec3c2827f16ae45748b089d716b60cc47da427f95f234a42f3910f118a15d43f989151f6a09e40dc427d801607ec57c810d14d22d7c3df8b370f76173c2d78787274609fc5ab827d1692156ca048529297909fe107821527b62b8c4eb901f169d09f63d587bf166e178c2ef85e90fbe2d6c05388df25aa2c645a7827d09d6246457141fb821a0eba0b5d43703f50506a618b56821b002c1058ae301921efc1d58b5f166e42a4599400b821a082c086800b019205ac3df87b725aa084c0a0416b81921efc0b58ba512d2259c086800b0f7a173c5e283ab173e21d45db85b125ee50dc3ef8bc103f71d7c0c8c65f0cba44da0b5c10d0016032496a85eb0f7e177c3db816b104e20a451488d903f6183427387d70b1e13740c884f1158a13dc2ef87d70b1e13741c287bd0f7e1edc14380291316336c66e827f19d10a1e2ef87d70b1e13741c287bd130a331c6648cd504ff2c2497b41fb8ad6168c91f8ceb07c6335a0b5c5eb0f761efc3db85cf02d60f541ec898d131633ac66089730b4606943cf81fb07da31ac13f860d268e235c46c88db01ea21dc86788d5063e0c748c48247051a33841cb825506ca062c0c387df2482096c674868f22821b8c3af427f89ce1efc2ef87b70fae163c10884dd144613e40c841fb8f7e173c3db87bb02d60f5466081a519d6168c4c5898d03b6) (q (ReplayFast.packedGroup 6 0x50dc87a4a3f89fa452a50ecc731992092460249ff89be0e1220ac4150ac108061008d2a93d71b944b9444f8b3613a422749e983b207b4a7f820893bb0e1497a45498a42152246ec6e511b91c06384840125320e12283c50726a9159e2b387009343145423f938d04c210e43438798933f14543cc41ab822e508206fc0df01ce06ac089499d83ca313a4cdc17f1535048e3d185ff214e069409146df8dce1b7a4c7d43b235925fe68d84f519fd256e8fc90bd0f5243524a9c5f50a2a4702493c5ef22b643f42aa48f5853e004c12044cf80d2133a46fc4f721c522d603d80da904b3e2489e9018845308a47c448058fae1f542c994d68f6347e42c991ec893713bc24d436f808a0dbc07546fb85b221cc16e45e185b24f4c16e45a985b220920fdc40103f515ae3a490488a574de40c0450d8e3e0e1489640bf8bf202fa0fac19f03b605e42f790e103e90d2e6448cb106963342280c4c727dd10c608c90c285e714ac884429b84ce3fb20b3c16716a5080e99482d882cf059c10581670426324417981670536343c1d58431176e34ac45a8ccd1906080c5c04431883a0d861d6800a85e7059c10985e082cf2d4c5618431041e059a165c1db28550a6623684350e55059e1658299054a10c410a85a90a1a0a6c0b3852105e616cc8b084330b9a4c2426f8291204e29e474242f38a1a10c4290829b1a1e291c06682cb076226dc0528805245233ec2808f031dfa3b54787865900860d84893823482cf510c10a8d0f070a0bcc0b391610a66173c98488c11ac20a4c70187630fca1caa0b3c215148e343c4db856b1a621ec468c81670df60c9c5b647b19716059c63a456b9a1e085452387b1014a26dc1c294430f7e45c48fc90bd27b20f042e5857f0b0a1b8c11c82d9218e15ac309806522d91ec6277850119e915ae30184e70c1e1d6c2f288fd03b215aa179c121148e03343d885331a3213bc7b98f591e3e0bcc07e8b8a91831b8c34f87668f63048452380cd136e02947538ea31d3a0bcc64142998536343c21882150a1a0b2c07782990a42291c06687b1136e0294402d25f1d511ec6290916123ae10cc402930885331ec414d8431042a03bc2d4850d0596343c52380cd11ea16cc8b0853326124bec0098f2b05323a142c7843523f21cac3b291810ec516a62d4850d0862148438a87632522196c8eb82cb05361a9c8038681235a1bc22d4c8c1148e0a6c16584310b52173c2e8860f189e03bc3d8829b1a1e033468c84ef11be3d622d4c50d0862230452391610b522eda47aca47136e029475188df865a303245bc37705b1225e008950a8a1b10c4107850c893703342f8847b242e126a286cac31a5a0a6c68788c1148e033428388970536343c4608a470a0e143406682cb08622edc67d819f2472346428d93f7280222da44bcbb7190603ec44b935691970fb45bd48b78536343c37780ef0f6222dc7bb450d8536343c4608a47019a1404286808511962ed464080fb027e4772286c8c1148e021414d8d0f05962edc0b38d190a1a1c7c85e48cb92b62eda460c215086122de3668d2c827f20d4408813e89db0f5460f42cb8862083c21884ed158633845db82cb033e34bc10a8a47116e346435a8d31189a20cc8a48e55181922de69780fd23363032165cd2d176e067c14d8d0f0a1a34bc2d58215148e48e41658d1919061c7c8eb920f19f603d4042942a89db076c0ee8ba088632d4c5618431053617e469588b709da232a45bcd2b0bc20a6c6878431116e16944658bb724f2067c47a88b51ad522de69588df086117864608d2a8b030a2c30491ed063a0c5c2c085930e1e3f9a228c5df0bc20f2a218cb5319c234ac228829b1a1e17c45618ccd116e291c2828430916f230446588b52256235c514820d12a522d64cf89a109fa13ac67d84831a31204e545928b123911464938d2a8537122414d8451042634aa2d4ccfb18423462228c813217608541078a4708a216a468c8ac3176e308467d45a9a2aa15f429690bb0bea11fc3cc854da1ae1c548139223246a1b94213445188a214366968d310fb234ba228c813042a291c10790bb16a634b45618bb719f622d42d4850d010a320c45b8d190a9a03f439b8450916f49bc2bf8e209027122414d8d2a88a31434216950f116622dc453881308a21d440a1497b89725484238497582ee310a4adc8b5190520363cd9196884f1d9c25a842709750f061e08e028acf20340a2454d976e33ec6208d1885372d4c100c29b0402230410583ad1196002c8e783b111962edc005841d11ea159c2a6841d27b202024a9cccd242a2eda380c1dd0e0123860d08e5485370a6c687820111c223024a8c3e30c39238630588cb083a029c561899f0bc61eec2c9858f0f52481493984e70a6214a41c2912b148e106448b88e122164b4440989730cc20b844db80c7027e47fc10b429b8536249e46589258f561f4c1d3800a8a9b0f54656429b91820804687829b119633345618a470bd606847888cfb28c2346427c8431a48a303214dc60b08620ec456188cb0a9a08345db8ccd034225cc1eb81dd0bd60ec447a921503fa20c44198829229207dc06381bf00fa470c14d904505564bf22a6c5310dca41d407282dd0a9a1d4a100c20119c1245e36d9252922b41d451b8eda89cb1e8c8cb422d89ca0e12100c22d11be0802488c6430dce) (ReplayFast.packedGroup 6 0x31e46188181192a02dc01a82bf1cda39bc73590890cb2003c80993331882212426088990812110c22483bf2666213444882f101ea25cc64a80b710963fdc356847d0df20a848f083b111660fdc1fa81a5071e1f9a007c00f27221fcc0f286f28dff30c402e8c95094e122415280e5066e426c7f9893d107a218c61d90150dfe214c4e046ff93de060219bc2a518620cdc362cff11fd61abc32886d30fe221a44358fe8866f0a94618803520d2211441e87f110c621ac83f808b8ca6538202ecc9503020cdc045897317a6137439c86ff20923f64826904f2096113401a86530e5e23b447788990ff22bc4823805124ce049c436808f16d601743628f888dff1ce426e883b180e3fc47f78fed0d5e191c339844d275623ac47690ed11a222649998af116d63fac02886c51f020bdc26286fe8d8b08940079391120601cc88486c507360f2a603c035057e424484b813b089a19349d5886d11de2dac3fc927f1e422faa5e9cbd319292f0e2258c068fe70c3ca07408b866e0a940458fd9209a413c8328bc2811730c404583378302325405b87f30ec631d419b8c4720924134827873318f50cde64a82a5066e41247ec904d209e1ccc5e1433780be30c419b909b21263fcc09d8035127a210c21487f915e2023c845843f2a490cde99982f1109243b441e8861066e04ec7f6893d212131d664a87f30ec6060405b8c4720923f64826904f20061ccc63a82a518f703c45a28051091a411a63ac035209224f442184290ff22bc48239525087e27bc7c4805d0262023a632c76318622bd262dc13b025e3e5a623cc31192a1fcc3b18af4988b2bb461e8bd29077426c15f8ff28fe71fcc41d8bd2909719e417193b110963fda0d3c7cb034d11de1128477297131064b98c4121364ccc178884f1126186c3e58ff698830afc7f98bf18d5e2fc241dc05f15da0a9461e8fd9209e00d4834883b21da4e841839044987b0a9461f874b187930fe84d8ff1266600d41aa9068987b0a9461e8ff326660bc48784c3d854a00d4834883b107a43b443193331877420461ac2ed06691fce3f98c35209a413c3988af4986b30c43f98af496d72dac7e44c2b830227bc61590030e96404a618c74b0e7e426a3f9c7f317a52fae7c482bf1f352dae80182bf20251fce39682a518561fcc0694853806a41a442287f110a604bc823904d209e196463248539f2a3e247ce8f9b0cb25382069d0031f92404c80a8f83127a214c06947f3854a1cb457687f305c62dac7ec8ff11fd63fcc357865122012dae171803516d641a441e886317d604bc19b4beba09a2f0c8274b6b9f2a3e247ce8f930462214c43547f38fe63f647f98f8105ee2b923f9c2a50e5a00d45b58645271e2fac42287f10fe62f7a5b5c91b07461a041308077054a1cb45f58b6b0d4e14dc4fb4b6b825e2dac71b84570d4d2f7e8268bdf209d30b6994818098570a940c089ef20063f248099015127a20f4431886b20152fae7ce8bc31f351fce09791d885bf19ec16f47a78cb608946b0806d0e7a27bc022888922123c4a3a6c06917d506a60368bf90d021cf49e080a1013a116c23581a90b2a1a8c3d387f28c2b1d3409982ef1aba0cdc87f8614984707349a64bf980da2fe260fd16d096d2dfe5bf94710e5d303e44d8b7e9817117486e4c07806e192c93f92e5275530061d1859488b301ac050845908ce548a5fcc04502aa49a25fbc48d13212fc6999945115fd034e09780d28e5f1cbc9d44beb829e02825f4c66524152f8e2628b4a97bb033c5a24bd5938229640428aea979f219419c4bcd8092065a588c4d724592c365878b1109d22c325e4c713100926de2a989b6977b011443f4bb799ce334c1f08c8a941b283404489e6945b02245164bb59372021c55749cf938229645778c2115d504065da89cf020227125dac0fb01fa2c425d6c6e325a12e8e5d78405176d2e865ad89730d9a2d225cdc0cb2a3518de3148636971711445e44b898a5a1d9a5bec0e9016e02d41e64b778b62059a04cc41b01312dbe78a91dc96db0fb407d8a2086570cac1938c0e84ab16c412a913a918711dc4614b67818e43425b2c7851a852d4e9e0815a82171edc0b340dd88fe146408580dc965b053418f47918f4e1e42593ceed02523e2258fc6b300be19e417e825184a2514437e4b0b8d2e33f2584c0ef0bee4c821c8c24907212c1623f872a9187230c1e64a83810a021c541427d8b5a17cc97c80eb04fa37c2580c5e92a052bfe33c92aa84a709a41294a0f89ba383a2c8c1190b2122ee01b88ba8b0f161c5074afd89de485a0c7c3ff031d133601a84cc89a7125426945738f8215ca579c14719e10df61be92b68aab17bc2aa4af1806e45a220dc5b108352bb6028952695d31c2c3828711070a190a4b5c5ab12d5147e28f94fc958717cc2d682e105b202dc91247ad8f5a2b0a56acbb109322eca12ac77304a92b0e2c787a723dd1c068a8919083131c4c98281891009037606e815a8903241ca4d40998a520264a7a42db89e2341a0c3d2f926460b6a04cc4811e1a103c29481870131063e315863d0e0106260c7818902212b061ff84010459106620c9164910f465c50b41ab835644244434aad870a149426e498f8516263a54dd1331c75106e0c5841a87a34424016829107a12a261e392d707992a1e188872a94f753148564a458a8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1314528920f148503e6354890d087e239482840bb817603e41528c950302068c38d426b857e425a0d1c153192903e600780bb064620ec1528c310302325405b83bf007e09cc7908f811fee1f2c07c81a307ee52040ab876317c63fb20d1c0bb10760604007803f045e3fdc3e58681054a0c8c1968c31192a02dc07489d307ee276400893e304c503e605d883b0302003c01f83bf04e60a947908f811fe2325405b951702ae3fb445d91df1fd502ee618800f192a25cc05d80e501ce03e40d1826b06aa08643af82f686ab32540078c3112e602ec07280e701f209ac0d1876305ef274c193831f162908664b98c9501ca10820d1c0f912e6325405d80e701ca0cca07cc973192a02ec0728c31001e060401f822f13de03dc7f98ed31f0204bc4e987630a523fa44e587cb011227644d983610fa903de4f7868f091230c410c82731e0e3c246b18eb30d5e194c369835505ee23cc47b88f90fe2139c2538eff111e234477388691e021f2c6f483fb0086186c37e8339081203e407b80fd0cee166c3f683f9034647c205dc9731862003c0c08c95016e02ec20b8ff107263f249b18fef084a3fac2218763088a3fb21c9c9730176105c7f98ddd1bbe32540228c3100da0e4c3af83b11fda4cac7c084c50266054c2064393830227bc1c944179862003c0c08c95016e09d413384172022404c212900d08861d8c8078445891a2d1220bcc95001e30c49958275008a01b41c9875f21323e6414a8e69212e0ec484784c5168a2d2c24684e309c21184843857d0b9a48a461191da881b02842308a42876301b4022815508b10e4e0368c95008a060405b8225084a2fe439e868109ba1d8c9e0802d051642b496a8b4516ba2cd456f83eb1d1d02ee00780bb1fe609cc78440bb801e00fc1178681030227bc61880bb0ec60d547f88fed1da63e0445d8feb0cbe1a8a1aac9ef04e63acc78182f70266131477f87cb0c3608c61d88338845f08bc76982791fdd08be13a82731e0902ee0078c31192a02ec1178ff11da63e043578279025e0bdc7f78aed1fd61944118422f845e25cc05d800f186206041398eb305ee3bfc3e58b1516ba0a2c40292d5166a2b7c1f18cd4845f02ec6188c950ebe2bb41178ff11da63fac7c086af0ca204bc17b823186721034431422f992a1d7c007803f030202dc1398eff0f9608bc0ab80ea845f1a04008804d1b2e098475f93e307363bec1d38367164902ee007803f1862060464a814b061e27bc3af89d3064e2c5201fcc4904e6099c76e400f801e0d54826904f1dda1cc401f82a5017608bc3b1904908fa0e4a117c2a5192a264c0c040bb992a01140c0815324cd00fe1aa904d209e1cc47ec86530d5e003c7768c95093a13743b19049088a122436988f719ee08c420b822f208e00fc1af84a1095e3ebc1c98c95008a41343988e371c7206041128069017641142f287cb00162d72222d04d209e1cc47ec8c95088a412c2129047091a300a222d04d209e1cc43298673088a411c35688ed1d6e1cbc828843f0cd11ab6826904f0e62194c4718bde893b325400783551dda0114826904f0e621abc7ec8181016e055407586530912129c3698b85208d11f61528af319290d561aa8c64889301146164445888a2fda206c8e30da10d566188c95081a1224253835521363fcc41d908b0ca608c41dcc8fb10890d5664a800f03020d5415283b913263b4a1dcc2a5192a060415f89931e0d0d5664a840d094e122461886c5081a30c4007808b15e908b617893a08117122464a84a7089230c43af852917f202541c7822d06aa022c1dc88f3046243b49d38f9488933c1c7808b85011510360078181192a02dc2068f09088701140aa80ea881b32540ab8c31001e060464a80b7081a0a94075802f008a01447699069107a218c4358efe881b25cc9338045077f3b4c15f8f068763224c434438f85e20bdc7c143559f3642249d38355046108b676e805d88d207448de400f992a01740078763071e4124826904f0e6608b40a483939f1251fc5f1422d89123f64826904f20921ccc35783b1054a32541168393246a0efc0288513208e111c59d4393a09a1abc0c0830f1096400a116d04d209e41243998f89026208b21c7c00f18c908b65f5947f0725003e02e8489192a129c1c78fd9209a413c8238653001e412c2258b7e801f0e3c64a805d093a12a482784891fb2413435787310762003c7c484a7208e0fec3298035043208b48018679274e3e8c424835f1132233420687690f02153c3cb9050845b32540ab8181192a017424e84a9071e12247ec904d209e1abc39883b1054a1a04007822d094e411c05b86a523e63ebc22188430852122c828865d08ee3fdc3ea87cb15f5110ea29880906be0d9c828903d07364e0a1fbd0d30faa2c6a116c3ff0459003e152904d0e621abc71b8e390302325405b814b001e400c42590d317de17945be81e5204d0ec6329938b12790e3e02e8c9509521274253848907620fdc4b9838f1076110c7f78feb17863e02221c2bf17d6425c5e1908887ef32542538489054a0cdc84c8ff32116112c4c843b19862017464a84a9093a129c24486ff071e0ec47c0812f138214c457a43b192e62fac64a8157025e27021c7c973107631e461884e70302325405b814b071e37747f8800f0d5e3f244258c4109820efa1c7c9731076) (ReplayFast.packedGroup 6 0x52c442286610cee213461393c522c20c5443f849302b92136027875b0cee19cc85d8f2b01d5212e2dd83ae9013202457c484597222be4389880996321fbe19389d6893b1a3424e47ed8c06183c296931a8d07003c0c087ed10122be434183110f2e00fc9db88448d0732540c080b70d8614ac8fc8edf0d0631dc86a803f02a61fbc3cb803f01d61aa40e8887f2185211639c8b5a90131fb400781810d86089464a87130e2214ac1c28edf078231dc57c87f98f2e00fc3f9c69f03a2054c05247f18bee06423f6c00f03021b0c5c887ed16b61bfc39c867b16221c8486286a88fdb2e4464a8181016e003c57c87ed06221e5c01f8215008a075c8aa80ea8fdb2e4410a800f192a06045c88af9016e1b0c3f687670fca1cac3f780eb217617d48e690b88fdf00440228261007d1fb629685330a420dbc033803f15f11f9e11284ae8f2f1e5c133826f1fdd1e5e7e4827520211e06807848d20191de6152829c8e8304cc7c182671f011ce63a5875521211cce60a8c8f064e293a397c66122091bfe3a58751212d1be67b3812b1f291bce30495108da70b3c94644af8e2212ba367d1cb097d1b168fc892a881b110c095840c88873dac1378f40881b3e641378f8282bb1cb43ad8677088610fc2068335027621948428fbf212a3b9c0ae45b7a97e16dc1d742e985d23e1c1728f8285d30ba43a046ad9d660ba4772468d827604d47b446778cf61984353467398b63c0c0998eb288b30f143bc835c80cf1b0c3438a86801f019c826904f0e62003c5ad4421809232fa1fbc4950922411c6059048801f003c3af86610ec60884210852d0a2e0fda210c75f0ec6019c826800f1816411c2108f53092a2d22210caed0083411c33093c51f5e0104328804f10e652c41bb9051084240f2128c67904a1019e03384588b37267c2be8e2080cf003c3af866100ce1d8c28b852d04420fde1c283f680eb02f4038c11d00e201d2230c7db178d019e0338460898345049ef445d8d1a498a033cc3116b6003c03393610ec60564234857480cf1164033800f0ec62ab429c845c800f001c6c4445d8cc208841fbc3c117210e3e1c785531bf50e3e7e08f27092a3ef20a5c38f202a0bbc7ce40679862019c0a5845d0ec62d6a0a5c067087e052c15c8c3109de069c0078661029630c411084c10d4627cc34083f689831d8c299851d13a212be1c283c0834f30c416e813513de3dbc7b68f410d5e0bc49998679109e069c7b24067801e19849e290dd0296088435486a723761d8c31886330cfe1a0403384af0a76361c52392810c36166c13689c0895f14841e0866907ee3a947838f01092a28e451e87db14810fde1368f412026403424a89cc80cf43746188067098214ec3018d87250212bc7528f071e123c0475f8f0b0d5e125401e85530d9d019e1fb8ea51e0e3c2423e8f011dba1abc3288aff11fe019a334c9f513f21f6c4f8461ba02e40342a98fa88b3750747804587a43e11748ab44ef9d4a3c1c784847d1e02134c35784950ca2226a257c1351b123d9c7938f71000a26da250cea51e0e1254780449d9d4a04e40af43f7826a3dbc7b68bf11e810b761fb8ea502563aca15cc2dd057111f6a808ea487ef04bc09a8f1c835304d4784414b986211f40a58c31001e172416781a902aa051c3b1803107ed06a60a5800f0b924d8408282cf0cc2013c618822101d64cac1b78023006211a450787631696274c5a28b1509de0c6c73181a8829730c40a5847d8ebe2d6a230c75f08b330c45ad43b19dca0ab4783414b8762003c6188e1b16b6003c02787630e8a052c018845908860c6c57244598ec614dc00786610d021a9a1d8c00f009e30c49fe83b101d602cc18d8031162a1d8c3af8aed08862b92224c27904da4042038c0710239110e650866108863c04a5893c506ee3c2c75f91d51df5110e650866104da404c80680370ca252c49e28377202e3ea480484218aa61fba20bcd3d273e3502206cebf1e163c042a98c0c87f739dc72f85531b750fe67728f091dba0b9419a886510c243e486d94da8763003c02793fd186203bc075801b0046009c059803107621d7c1fbc31d16290ec63408d97174e09821c9ceb304f23e621aacf951ef63e7c8ea8f9085ef3e4c0978efe81773b9478380b11d6500c642e82eb05d23e72007c00f01764134827873100620bdc1c9835520064d8c82581d708421d8c82490eb13a62d5428584f91676144c5a54393834600c21aac03100da3254022931c85ef00c464a8153192a1124018c0bb209a413c3988fd9001e060464a80b71dda09a413b9003209627bc8228f890f960c2c1c98031054a0bdc1fb948102ae1d8c5f1904885ef003c05d8fd900620a9482781811dda09a48018277209641143e58e390d02161c4f7904d0e6238dc64a80b705ee0d5407440318726122405d904f03023f640078eed04d2400c13b904b208a1f2c4f78035209a1cc43578653192a25cc01886d301ca0d7c47b82f71dce129c8238409010e276400587d4872702ec77680bb209e06047ec800f04d2400c13b904b208a1f2c4f78f89209a1cc464a839302ae1d8c8248b5d098a483c5a543938176413c0c08fd9001e09a48018277209641143e58e390d02161c4f7904d0e6238dc64a80b705ee03ac1aac0111b2e0e8c96a845713b2021c5a042f79f12413c3b190490262)) (q (ReplayFast.packedGroup 6 0x4f1475f90b702c63c2c32781e100ae3c0425084ad0915078677f8661278a32841bb83ad074e3bec10b838d03c2287c4c38c6302220b720b1c6610e5a52c41c18771222e529402b87d3087e2dcc34184ee81431cb4006884f001e41347768f5304e2412c33090450142006402b83c1208e2dcc32880cb026e021c82484d30eb610a447c8bde814309c48258ca106ee0eb41d3903d071a287c0418aa2801b086c02780a104de09b47838f051732198443994b1054a0b3c9e2835f06ee3c2c7728ebf1df6193c17286b1215e058c3b688f321b605841428347001a092c31140a1809e086c007904d1dda09c48258b990cc221cc1d694b1054a0b3c9e2835f06ee414480c8faf207a193c35890af02c61db447988f702c2242c1a38789049605e44a088e680df38dc71c80490cc211a405280a1237601bc0e141cd992a060405b81cd20062dac01f804501d61b5c01f82190f2d1b5e64a81cd200600fc022884f201e07440cb87f9237e1b5c7c141cd992a060405b86bf008a03a415280eb26c64f0c0e68fef04323f6464a8045109e3fb40e881970ff246fc7c086d7804204cc362c3c116e5073664a8181016e0114075806b26c6099c71b904b03ae19f47d390470d8a14a405286a7039a19743f88faf11664142362cc95030202dc02280eb00d607440cb8217041217443e446bf807e23ac7ec451d8a3a323a326c3ab1dbe3cac39446498b9e243a2c3c5cf240114d68099011177e405a20bc535082d14e63438e2504c2006c76f87288a6b14d4a478d368a6b1f643ef8d3a815342f405442b38d0e0c5463b82610f5601e43e985df0d7e0aca291ca530fbe293228ecc930fbe3222266ca150fbe2842261c47f2719111622290991f320c2c83e4301951e28344da42ff8dae3e0217dc3011e11010602090890082130a17cc2fb05fe3e0c17c8f8685ff0c1417f900085f73e4c80582fb2051027e0209091013e3db2261c48f1ed9111622282771e123acc1858efe888b3fcc7c0830b1fd10fa685e94ab0fa90dbe326827709861332180cee50dae3aca05cc3010172405417c9032860340a484082fd201509a6062860725aa1f5c2bf939a81f3025428e94d081730c1c1809000815352e43ea409f891e4222020d3f1092212347b3400f813e4134054874301f2003c054866110d2010485d9106808302a404f904d0e8602a404f904d10d203e4427800f0cc202e402091070b0e14d41b79046817303e404f904d1ea60fdc5a440418cc219ec71b8e39009e03ac01380b92282428c2f9921f008102e602780eb016602e4a77867b1c6e38e413487c30be6487c823860f06df41243a4844484d3198485f910681f321a407c80a9013e41343a190bb0d5103e6054809f209a1d0c007867b04d2060436180a910d2027c826884f01f20dbc1c287250832197432f8df7208e507c5ad85350ad50dbe0548869013e413429190490e922d6a07cc00f0cf602a404f904d17420a9464a8181016e3f64075804d00a23ebc07c904684d302a404f904d0e86027c0548869001e060433d8ee9109a085464a9525208e41345d08ac3283d09965ad8b5f0fb22d8a054c00f01521c4c382886904d21d9c29083850a5a14cc29c809f209a213c13288cd21ba458c823836f1ea60ae424a86c516862c3c4e680ff1f110dbe3858521070a450429c8e37009e1fb2132c70b0e26412c0c08c950a564a3405b8edf158603ac9148011008a411c1328eed11fa112c57540a990d209a43b3852d0a4214cc29c809f209a412c0078893119a43748238b49092a3d4c02780ef1c3603ac1529019015221ac17183e9278a52c442b836f1f5e414477386491dd921ae58c804f0da621ac0754893830232540338af906de3b32395c5ad111509a600782690eb63754427815d001e027c13487130a563b7c48d889284d3003c04f8869209a23bc0c08c951fb21cac18880b715f2400c1348213042a3bb402280a5217603aa477c75b209219dc85d8587208e12345a4472b801e027c434875b22ae19ec0c08c950d861cac47790bb0b660854862843329b123be8e69047283e23b62fa90b88e87412c3a18b5a9167154c0b348699166003c04f8869209a2d6c3a1872f209522ce0078181013e3f6464a8869209a2e445ad87430e92412c82488b306221c7c80181570a8211a457c88eb84d23bb2448c743209521a60078869112122ee5938f52912322ec04f884f001e2e44388838515f22c644668b7918ee2242466c6610cd6412c82887b316bd22ee00788691167027c007852b17223b7c63b889395f22c64448d00304922cca435d01901663e2417f904490d31c4c5c8485d8f66305a429c1311f11070e0e981c30b29213e1108225030121363618313218a1c82422c33116b514ae0c086c30a55028e00d8013014520264e78ad28d071d6c43993610939027e0078683013e1cbc37f8b5a813f027c10a809f0d06003c5c88af90e262c64191838f12e5124e1fd8166871f37641108211078208e442543559bb20884a2e815d8cc20f0204fc683001e211440487150e1e083c57c89d7013e0ae41888313081a0b743ad86610cee31b49b08fa722ae4f1485d83770df2059c1c7835515b603f45a1409f8d06003c422880915f2275c196870f05c6084c0ae87670a6614b43078611013e4374445941f14d2020c780415d809e) (ReplayFast.packedGroup 6 0x3bb4000800d006a1d6c824804300ae013c02084b91ea604dc4f64043a96225c44b7806f1acd00d602f904d0e5a0582000c72d001a024403081270002017c021875b0cf601a48488ff1006a41fc176833b10ca1fdc047843f088e473484440698e5a03647f482ed029d010e64a87630a623112000c12703021cb47838ed3077e194c19e91d910ca000402190f91e0208b432f8f090fce359a030c00d012232540c080b700d201840b1875b034642420b1cff1006a003c3b1909b15da4ccc8448c3f10921964152883d113203bc8f9823309123f040bf8de880c31cb40b180610eb6073406cc2bf02e5018602f872d00c225cc41d80d91fed058e64a8181016e1cb407580e9054a058c3ad8173039b3fb40d1c13b13ed05ce01a8653271e476441e813b10c630d483d4163854a122464a872d0ec62bb419b8ff321163ff49c7883d10c630ea034c00d012232540c080b70e5a3c1c76983bf0ca601a4075802f213e20f44318c351dfd01a60068091077e3c1c0c0848900d21d6c78186151d660c4c85b8bda81231cb48268eed00be02440b0d04f01b24112048cc95012241140a48f89060a053e5ed80ab8e26359a048d04d1fb2194c01a805f192a1cb400780ab00a201348238faf208a0364827875b20922bc422384291142210c3fd823302ee024206cc6af0f960c1c12840aba09a3f643298c95030202dc39680eb01d2122415283b9271d022e01a91d080d33b4c3b1808b1e11018664a80511879003600680d900c2400c034879718da14d2034c0612026036400686a9276e118c3c0900d00d219849b08c6d278a0ddc80b8fa92a264022034d0130ca21aa421f90030e962dac7e48043095a1022030c0d9001a003c034814f04de1bfc84b826f0f2e34d42f589a90092086c03e816108860b140b18127041a2f040ed81d1032e2b2c83e8f9923620bb403080ab02e62f3a0b1c7970092293c199840c82c305840a98a4e82c31e5c024832d064e25cc64782cf03a2065c18b414fa09a412c9b18c6d177e4142034c00d00d203640068c9503024f0c05b814f04ce3fc43a58153276e3fb4354846b1bba0114075806b0cfa24345278ff50ab604cc9e78f81075a065a0a7cc95030202dc7ec904d0ca6011435493b7087e118c82490470e92010c2468409085223e436c815302270a9407440d9801a03648018edd007e112408982b92016404c7a082c50cc21d2c76e872f0d46405433886af034e1f2c17a82310df9044e33093c520261d2c0278b9910e652c41bb81612011036600686bf00d2027e06c826f04da3c12034c661109e1cbc9e59331082d00e6398904e801b01a4089816302260034801901300d21cb40d180490cc217249b082a506be31b404f93c506ee405c7a08fa92012053c01c876d0fca3e9c0e6414f824e1cb40a7875b0e8a3e0c0a5900d01560ce401e84950ffd044e006900300d23b7401f8449006719849e28fa9001e1cb4809809f1e82400c16289730422044c0198a37122a403424a8ca902ee2ada019d013202e400c7a082c512e60ae476e8fa900661984427835f046e0ddc804876d039a1d143b1900f0ea61244228916d097608020e6d017201a186c24a889c813f19849e2804f173221cc16780e529620a941af83772002405c80486b10c9e1db436888f712161e242a7910d0c350036034800d02c60734006936106ee1984636806903c2056442787e50ec63e9ca0a809f0403345468889990fb6516468b41e1801a054c03441cd80d2068c006416382b21d9a006c069024e1cb435f800d0572058c137826d1e0e3c1423e897304220e3c85b811306723524785886325da193c47187530db214c460584a082c71afc034872d001a213c8268eed1ea609c4825866102c6006402b83c1282a0fdc68a8d110fb6345a0b1d0450cc232841208377074e0e3c81e838d18fd044ea58838306fa015c1d79117294a1e4c1d285370b5e35c2037d04d20a2193c330821b0e5a213c650824106ee0a9481e94590eda413c5ef86790d5e444a034c06f202607340b18edd18da405c024806b2006213c00781e10ece40443d989af14a60c9c649807f03a2085c00e8069014a044c206852929dd0786636866126c2075c9e2857508d2118c3c0861b0ac208020b1c06f2006073422480a18cc24f1480190130e5a213c0508ca1048252c41bb900902c23d0409a8b73126e0f020b0d0170c9e0a947d482cf200242bc4798161110a0ef480540a1a006213c00c804f1e8204d4362406f839a02840b182b900de09bc0f087670ebe13642068f9916e60bbc3898a1683c30ae4024806b00fa213c00786610b924d840828c6d03ae4f142ba8377075a0e9c234846308b6027443f87630972027c2b080210d8643dc0b385f9290a51641fd8b73143a165437c87150eea431c2f281d903c2154c8d88ab683c33dc40958f9e80df003c7a9806f20961d9c63690510f66294c0668d150a520dca037d04d0e5a19842e4806f054a1f948248fa70d4e1244823843f0ca212b42694163814207340b181e10092213c5cc866110e60b3c636857506ee0eb423491bf10fe1d8c01082e928b2086618b8d4882c7058c0f0c76700fe07446bc889682c74134330887318da4f142ba837720a23ebc2348463207a4124823848d2a2502860e6872d109e0034050826f04da11f47838f050cc2))) (q (q (ReplayFast.packedGroup 6 0x105a045c08b011e000404692d50fae0c743449438811b003c20b408b806a003c000808d0142022c058c06d01f246fa050c08d001e00040a5891a811b06040078001061e007420b408b80823052033c1d1250901061178fd91dda09dc825401d900a069c3ea400f800200743438041001e0ae418893c106220c5429c815b0a4a019a007c041024e0074396800f0002088c18a80a1009e52c4a2e815302ae0d543308b9910e64f1415282cf01ca0d7c1d383771aea31dc661867705c61c2402d87690116487c2a7808d06722194430890b21b602c47cd8f871f263e441de88e8816302c481883b5271102c605890350c9e1e22046c3c7203240f482283bd21bd022e21f816308de022c2d7833902ce21944308fbb0fee436c04680bb1ef502360be8179011902ee7d693af1f81022e770808a81431a1c0c083111c4a14e4295826100ce14949c6839b08a101860308eec8083000400e8687062a010415c83111c4a098400d80770e5247b490340418002007418a80410ece02ec343872d011e06149e0826104be02ac44b82a50912129c1d580a1042e018489c812e830b02ec0278001003a0c541118715070a061412b83a10756078c10b41858002007405d808f0e260c5402087670e5a330c03680ab112e0a9424484a701420184097cd6716e604bc1c940418176000400e831500820c4404782df0a72070a020c0bb0002007418a875b0e5a0ae45cc8873054a0e9c63b8cc30e7a1c4c44b8b73091219cc02080a08177000400e8c95030202ec3b383110d0e098429c88970a2e019a05dc75b06224e7429c88970986019a00ec0010ebe1d8c340801d0cc2061405d85370d4d06164f7885905720e9c43940bb80021d7c3b1801d030a198405d8173011e070e0488b7281771d7c00e866100021a043b182b910e60e9c6cb86a70a52225a050ceed1e0e02ec50180a0803b1d8c64a815703021d7c00089ef003a42f496a8905179210740d3c361042d00763af8001030227bc00e80f79ace2dcc6a48327209e3e241859044803b1d7c000818113de2b0464a86810ec6003c111801d0d3e14a40778897051e365c32183ab02da0e842a582170c12115a00ec18113de2b0464a80b717f22bb42738223200e359c5b981a7250e007412b83ab0742085c0f1917b01ce0a8200ecc95030202dc4f78d6716e6069c34086a70cba18a40638d970f5e007403b80ab054a0a2c1ae80f7010e020c0e18217075a077c65241c38c12082c10483af03b217741c48c2f02e2165c48f8bb481ef060464a8eed01ee3b4a0d3c6810d4e1974063889701d643dc6cb804d074e0eac1cd83a106d2085c10485d103b2158c0fb8167105637044538caf194e114c64f41a38ce60104776418588d20124877417393de2b0411183c082c73bb43568eed10aa02ea0b0c68702bb14e4774414f9aaa052e96a841681f30eac9de40d98d0e098415984c30e4d034e92787272186441a055c0112a39028636a86170db1024616e88ba811f02dc167929a8117413482490472032194457886b1113501be2d0878e80d3059c2fc8c8d0bc9018682690192096411c32386b1181d01761d88eec8083214c824403385de43c4288400d83ae01ac33e400180820004006805d007200ca02ed3b70aee1ce42b5904c8087052c1144041800201743b38159000201743b3875f00c2213c00680410e261c441c28bdb13ee010c1928973078218640e8823905f219341d740418e263254295804101f21ec40e8821680bb0004427806900ba1d6c0308dd502ba1d6c6ea884f192a14ac3f9856480d30034055805d800201743b14061801a359a01bce391c6e070a000c00d000200dc60a80398dfe2244826403780021d9c0068d6725a22f6c01c94050a62010486e8037201a3b74808844b17f900de09387670e5a00dc17782ed02a23e4a01bd04d1dda412c8238647089600dc436404182ae325201cc039001a359c388838500024b445ed8767109e27dc02090031dba404409781351f063d0489892f3201a225c1e0844b00bf05d45fe4041a5a2010402182e505da40a485b86d3026a3d92021c84f209612bc335885d20a10106388838525a21d9c396884f192a0604295928d1dbe0a941e090b70c8a010417682f722620484a62866f086e4882020d04b1fb2411433a830506de094c7c487b3071a53148288437207900e6000800d0ebe00e2019c00d0aed000600680012026400c3a58c15001a000476e901320061d2c020875b201e04ec021803313ed010e801901316d6022c7e44041801a000476e804100660282020d01320061d2c5b589731856034a01cc0351829000600680010b1100d6618803920990006006884f0002010401a875b00860ae40ad8d7d071e359a021c661009e21cca588377008500d60208035001a1d8c0a8814b063e2f6a020c03500021984006884f0082017c3ad849d0cd224bc1e0405f80820ae401a872d001a017c0d389f680bf3c1c784847d05e219e4357833510c23bfc46881848083000433093c5006a0034427804f10e652c41bb83ad0082010e4b894591acd01060068b99059e013c330872d109e1d8c020804315da02cc075852909521a9c8dd893b0ac619fc0b385b907f61bcc10b404385d20c6c5ed404197320a9416783f8806b0004006904d006a010c02b804f282a3d4c1fb8c04806b) (ReplayFast.packedGroup 6 0x7bc112818502c60a7405191f90afe163c9f29162830b07bc11287591baa1b8c1e0412f800200140068759007e3754097417d82fa052401f8005001a1c4c000817d1ac21d5c01c805c82fb0004002800d007e1d646ea815b025e07bc1128d7d12561b8c2b2412f8442040e33383c081cb00d42348090812b1adc1dd80e522a5023638f8385044a1062021c2d3025d00360028001030a003471a804302f9003604a8185001a0014000866705aa1fa471a808d0172010c0308577009210bc0814095812a001400085891c6a003a04ac185001a00040028e35008602542bb814d0071069e35281ea811b0be401a808c830b00340008005030a16240078039012a07445e640958fd202520c9c6b70cce1ba20c2c6b70cf61a8439284d721860eea006c03f0002001438f871d001a058635b82210cce11d2021c0430eaa1d3c8254043a0921d44847403f8086105a01ac03f006a0582081c00f296a00e2021c185000200143ab8d67007205340818001000a010c3ab8d67001e0b4401c8049293210bc0c24043800200143ab82d5008506160008103030a0b4417c821882070004081935d030b000400287570085060681782ab1ed505b63db8b748207000400287570205031683d8f65091e41e204fc3ff080227fa01fc09f1e3900362c48b69001d0016006800500021af485e91a502da0b44062803f02fb003c2bb40c582da00340008005044a196c062416d801a000435e8005217a469416886e302da13743ae800f12e105b6112933082c7070493c938682c33e240969048813f3d4c0998f68800b00140068001013e0b4433382410092040e01c8d668187006c45f40c1a08e0af47f5409f800a010e0078d66800b0004006800500861fa4000836d05a21d7416a806116e6470c05e938726e23abc1bb8b8b183d010e0068001000a0b4432d8162800b001420b4035827204ac7cb4005800a00d40a6831f0086352201ac0050002027c3728425001a0b4c3ae8d6716e6058401a94df091e04e482790450f96345a04fc18104220604000875d001a027c0028185041a030406180230026006c11284dd02fa25cc08186c90cb61af4051845b08d6118ca428df526e6064c2e781a70b2a05b43bb83ae834f06d48d2839d0795061659681c0830325cc002800d0e36359c5b98b91019605820bec0010cb600340b1c6bd0de105867a98f4104ce3cba097c0b722cd040e6ee8e37057a3622030c061020641243468f02820704dc09c8eec813f35840a4831e800b00146b340619ea61a34752403f820604ba01cc09f00c2400a006c03f00720c64006851d029a0be201cc319001a147405c803906560c9ca64412fa09e1cdc825403f825e00fc3e3816100c200342c44161a00640648278eed2096027c39b8b1e82071cfc3a8909880c3027c030403f801a00fc09780010cce0884062d3cb266102e62918a4e815306a47b7407985563b92030c4491db90036097803f04420004333800d155a0f02006c001007e04bc030800d0eca01243338221048202a43a6807925de0e12054cac10781003602480c50c0e199c110875d0b92137436e91630fa200348a0406182c204bc18c87c70e5a058c08180a900c202e409a8ee505560fe205cc3190172285a081c09f02064054800900305d6285a0b1c12f000200fc33382210eba13741e0416180020b5401f414b9e4e3d9c2a98f70825f0c6405c8d488207027c8db8edd026a400a05dc49d1dda3d4c09b904881533dbc7a08f47163e3a92030c061200501e633382210dca1b748b180790fa213548a084350a75025617c851c811b13345094079a2c61172030d019209e2c7c776403f807e0c6405c8bda80bb0be45ed403f83de00140a981ef000a011401f800100d60c640078005278618d45b493b700ba19fc01a90231b3638dc73984e30ae101765b486a908d619f201fc1ef000a054c0f780050632011401f80b3012a534428980ea807f00040f78005001e1d7418c803f008a01ac01a84dd0cb60be450b8741018a003c00293c3209e3e2426281d70e2e45f44bb83c0807f2dcc6a483270073400c80c82fd209d00d6824829b201d003e3cb900326c6412a002c6bf007e400a000c001001e0184002803500721a1c33086a2800b0184000808d000a181c111808b00f24b5418780bb018a2b043eb800b266215fc2c98239279a006c054400580c20ae40468005024e003c00082230aee08440a9814902ae2b2c07c868705661cbc38c871f08ea19b42388d05011201740b140f9863a09a206ccc770061034e82790191f124124262810280c332540c08005001e0004030808c81770c443ea40618446022c03c92d5061e16243eb87d51aea2b040a981570afe1a248a083df00810016000800505720234030808b80f242f496a890480c3000400282b9192a0234045800f00c1022e01a8079862214e2030ca4f061e0244036807e806300c44124005801e00040458687062a02ec63b84c904c201e403b806122721eac8cc82170af20012030c00101161a1c05d8261112e003c06c84a7091202ac152816127820c5406980390e66018205dc00101160c54343800f04460c440c08067011a1c6438f872f08ea00e452780bb075644e410b40bb8cda1cbc02783151aea330c0558897054a08e424485b700c21504339408b801e000404580a184d2)) (q (ReplayFast.packedGroup 6 0x2dcc05d875d006500fe002800f062a0b8c187803b03de00049a980190cce088c0fc86dd0c8600bc1528a37278a1cb409381510eca2e44353843f007d00ee80c90451ea6413c81e80ad0d6600ea01fc33910ca218477390db111e234402587930a9e016c02e803f1edd01763e583f5144e102c81583bd20dd016e83c80c5080d012e3bd85cf0ac6059c7dd814b007e1f2c4cd824f07e900fe8199073077a23c201ac001001e001418781ef0cce0b8c018831500e6088ca1c8d970c661d9420c81511ace2dcc01f83ad0706010c01a803280873bb4825905101061ecc5674033815200cc09a82791ed500fe0a894390d1235d433393c500e648dc1d781f926a628dc4d1946f03aa071410586e5002a0f1c0f585d50ac20474268805c80673c147528ee51dfe02b43e5821c80630014007831500e60004019803105aa105c2c492d51b2e0102019c005001e0c540a74031800a003c18a822300020c3c0f78667082e4b5420c86332871007e2f48a3e803b00540268880801f001400f801d27821a1c9de800f25aa03da00fc033003a0004018803f0002003c00e8033003e010c002401f9a92007c5b9403180660074002851d082e022c01840398c4a00e2021c08b0062285a01fc091034635843ae8031007e2f6a019c01d001e001411180010d0e31dc13080211c6a00cc0218759034627dc020866716f1010e05c803f0b1100ce35b872316e61d640d1401f81223584018401d803e003c002800100b60284036801d237e01e43b284ab00860c7200ec005014201b402d801f001e00040348765018207bc35e81d1014a3cac04e91ab087e45f4294846708be121c00a802f003a07bc35e8d6716e6012c04a803301a6412c7ec864b01e2098c9e68625036a1bc42c082a501c903c61d08c0081cb098c1d793cd0c620d7c0da87c5046a08142f288430bf210a42a7840a81a7034c13a8f2f02563e02069cf6b02563e62060c42100920eb49a940a180b6007c002800101420b540208d670e2649e444480f88143016c00f800f000a088c000809116e627dc38980411582040a02dc00f000a105c02d806700d2007204ac2951c6d01e61d58cc280d301b41888cc303de0eac21040618afe05aa02dc00f000202e420b81a3012212ac96c853e809739a471c82751bbd00fe04882d50081007e000801f0eae2b043ae865b000a1a0400786a7007e2dcc07281a30f4e0c7201fc17301f100ee3e58288803f0004002868116d1003e000801f05aa00fc025800f1ac200c401d876502aa01045ed403b801e012c01f8735000a088c00086810cb6246c260804b003e00040078d610075003e025803f003e0184025803f0e6a007c002822300021a0432d800f27c645046cb87d10022006c3d2883f122e03c2007c0010cb6001434086a7009600fc39a801f0446003c12b831d0d7a222416986f105e63c4a007c03f1ace000432d80050d021a9c3ae868f05c6012c39a872d003e0b540638127044635d46cb873d00b615ec0078211172221bc36d84b10966128c48b846f0afe165c2d781670bde0c744449159075e07642b981f70efa20ac59088d5159e2a943da406182ae1d92007c2a505a6034c19c886121b60bec139800e809700fc39a8001003e0b5400282230d0e1d5c0258c77278209840208d6716f21b8c370886e809700fc0008757003e0b54389804b1acd00fe000801f00c2358401f80310a3900fe0308001003e0b540028687278200fc020858880c3000400f841700c242f46b7406180020b5404a804b0b11017624980688097054c020403f8d0e2da201cc62f0de100d60c0827900f23a92019c039208d007e01a8005003e09a401f80350002001400f80330eca00ec02e8d491ace0564222403b80623522019c6810eba2d4a00fc03b12e600fc01a80050002012c3b2853100c207bc79b86bd0de219940ac801f008200cc60280d115f1018633381f904821bc41d380110c5e098a025c6810cb61d740ad831d0b921cf442d804b0d920e848da86a6807700fc01a8ac1000a088c00086e3078200fc01a8005000200ec3b28d6700c20564020406185a20c7201dc6e50dba1b8c3968ac1024e088c340875d0c86056c18e854b084a1cf442d836d07421a9c21f846b08b616546ef8e751b3a362c7328e61007613142478659079100fe01a8005007e028202ec6bd05a2199c47a403f806a2b0400282230002105c96a84190c4a199c32d858904c601b40204039a10e09d47f54035800a000434380350eb2056c03693c104c60c440f7866700920e9c1214035800a00e40f78687000200d40b090c304221464891815a80731a1c188815c806b00040c981ee80673d4c78e8ea517863dba00fc0c11ecd003e7f982ff1f9d00367698ebf06ce3bea002c001000a00fc00687130e22017401a800f003e1b8c37084ca803f00fc002800d0e221c4c00780010eb2017400f8dd50e161adc997400f800a00040068757025e003c01f8713006a358402e87110eb21cb417c89e717b22f5c27c90491f2e423c4178033201d00d602e803f000a00343888713007204bc0f784cf00020014006812f0eae003c3ac803502c500e60068001000a1d643ab80610072058e4fb805d807e0014006871300021d5c0be816305aa35840a3800f00b9058e0be800d007e000400287591baa1c4c35b8211025e) (q (ReplayFast.packedGroup 6 0x182c5b9418780be03e20b2c83f030d030602f80c102ca4dac005841d1595074e1ec81f082cb03040b2820d00be4dac00591cf0fa61f5456587a50e2229ec1ac9220834f151c242416595520594305818187aa00020b2c05f153104f60ac846c82570f6400040f9a4ee32e206cc4e70dca06d2069d075081e1562062c0d905f1017e0d380c500be08340c085eb01f204ac1d3813d02ca068478880d3183625b45fe84190d3e2eb2069d24513fa139c27c81390b7a034ca344139827234220b2c20d03022fb466c81e30106039c2de8bc904721b8c0b3816501ea0b840638526827b29540eb8a1f0e26039c37181a102ce1d8c27390e2825708341d385eb027903e60d380c500be08340c08a81137a04ac56881d30e26039c11c86e31792059c17092d10ec603d4063869f09ce2acc043852680bf07640d380c50c1217ac30581df03ca0e9ca2180f9041a07ac4fb8c1b12e22fb43df81c523f21ec485e83c10342161405f8f1100bd07ae2f583a7041a07dc305820101060c9c0f59221038a1ec485e837902ce1c440bc86191d7907ae0418327035217ac66c8d17034207ac0ba8f111a11080652a8a53143e48840e2879f0342092419f816722b64a2c1cb41f7942e2f6c6318c97248a42f427c93fe81f32b4454b8a8103a62b3c10682390dc6168c3d890bd137a0b8407a8711064e031c07c8abc83bf07640d380c502a2074c0a8820d074e075c0ef81e303d6306c4b8896d078107ae2f58083064e06a41248abf248a2084273885104f61a3c3b386e51a2e265c4cc83c083c726144c383c119b1077e4be89790782325a0ebca55126e24d41e041d395a224fc4a183c082a3189c11c86e31bc504d663b891b0ebd03164b981d3034e031410685eb026a0e9c4628ad11836295466c924509ce13e42c88d26826b069c062820d0bd6182c1d3813502a1074e06283a7034e08342f5812b027b1f6c66b8c1714a6491427384f90b22349209ac1d314462fcc09a8cc0818b25cc0ec83a7034e0314462813c83ab3d5c58181df106d04f62f58ad11836325c66c85a50646083452a80cb03aa020c545924513fa342441084f91a2e204469394450279031630581e3041a075c0e9898b131a31ac5f98cc114460f0419180cb03aa03120f1c60b029e33b20f0cb0303bf0aec2a98f3283b30e9c09585a50fb6083466b8c9314a6204c60b40c599b603144fe8cdc83af25cc0a8c151000106a6a6a93590351075614093592825074e305814e839b2a140b341c5a88648848fc90bd06f60de42bf84af0abe158437180cf186d070e6348bd111c231820dad0cf105254245b38554835314149aa41a78346069c56581b529f206a469e81e524a233543cf81a124420cfc6478c1512420e5c43e8823157e083452741b5834e2b2c2f58ce9074e34f460a8cd50342070c1068a4f13fa06d20e1ccd5182a323c490820d07c2293c019928b157d06d69228f111a2613e468284311a4106a646793be834f069c28783a7018244ac46d914902ba2afca6441a78c16083405c41a38c16105a034c12700d1064e05a81a6831f17cc395418986221b3a0a3c147177906162588be8830319040c7417d831e06220b9c27110d905ae3bf876a82c71f3c3f141618cba1a9a0aec7df19ad044608c83850221055606386df05c105461eb8aa8829f0f5c0004139a182349a09bc7db19ad04d64fe924519ba13e44528cde825f247460b412b8fb62b3a092c5ab27a904162788c53287e471a081cfb320be154c83540f989f21c0a07bc41d01ce173c6f640f1a97a2d5a073c71307b60182072c10f25b10186389841d014e10642e7806081a7481438983da819f16bc20a40c58dc214a4208869f12f503063ef8ace8177083c57140798c022d445338b4d167a15142f6859f033e101403c40b1a6820fa2056c087089d02a65a789d7167e308453440a1883a173c8b04095a2ae059a045c1db16dd01fe06789d680f311ec21684e9118e22ac24b406d8f963be2034c1b701062f52033c17718b101760ed856e80b710b42d38601034a1e7c2e08cee80b30d0c652404b959e2b443ec8aca809334843ec8d2680871f645e3404183421e7c3fa403f9cfe28bc27d8f168077032c2b3403781ce016201acaa907d629ba019c79f073100c609981391d39003e09b8f1a801b032c3db4007800e020c0438ab0800f28c404489ba800b2fec53f400395062ffa000c005001e0004001800d21f618946aa831500e605340e48207000e02c41d5839b03de186405281251756144c1e5916d08a2176c50290f4800f1a24345862505aa01242c6842126a643bc03581d3006e041400391c4801b000c002800f061e01cc0a6807f00ce07ba001c005001e0c540398031000643ec6aa939d25aa1d940a883ab074e35245b98d67246e0c9c021400380620014007831504460004187803305aa052401a825927c641c41d183ab07360e845b98d67008215ec32d86a700063bb480c9045209e40f404187cb077a2aaa001c75d09ba05245b9838b01660cb44b986e5107e152c22a80eb009a000c09d82731fd9000e7698f091dca3bfc0068f011df619643598002806b003c002803300020b5403982232872365c3128633008210646b34033800a003c18782e300620c5400081ef006a0e2c12c93e307460eac1d3839b1ace07e4152803b007e) (ReplayFast.packedGroup 6 0x57490a83e31066452406987df159647a40b88f0d1a0a0494a6440d38bee34f4567861d09ee142469281811a0d018e060896713c625a401e80c100c60354069806101b106ee4c18cbb01ce317a0c0c5af081e147a01ec03d02ce166406081ff06be05fc0dd81810402076c93e822324f208a409b81a5043a392c6c6850b09f20fc40d48d171d06342210ec1a50b3205fc0ed927d0a8a03043c28b651a2a4abc09193951b4a10ac10e81a8844703040b3803d03fe0d7c0bf81bb030208043c981270452088c85e86f50e2222c4090920d1a4a31f466587851f41088e2cc817f03b649f430581371a9206945c083ed01f638fc28584f91b1a20d40d4878510be088a114c0c1007a049c3059206840353b472580d909f242f43888bb2830306ec0b381ff02fe0d7c01e8599018217ac0c0800b083a473c114821b040108a61af94ed18722e920c0c1ff0c1606040c3421d89ce4e0210dcdb707aa209c13f8a29242a318a0ddc1ff06be00f40b3860b01aa06ec20b800b1dbe42f40ae86f51162086c28e95050451086e0d2835f0b322e041f6850f279e36320ffc03d02ce1664060821d03fe086c5cb822d1936086462f927901f1086607d8e3f17020fb45c188350a1613e4654885f194a32ac289821917cd08b676f80f884530d2469042239a2a341c28986f5061a359a10ec03d02ce166406081ff193a2e5c10d80f90016473c20e8c9b06ea317c5c19395050e32a465594611949086e15181ff875a07fa0d4c1a91a4d086637a830c8413341c3ed8d08840b259c4b4850b09f22ebc2418bb283ff00f4072c12701822522031c0c10c1625cc0a78ba4807b0394031803d02ce182c95681ff03b608140bf8d2916e602e445e8edf24f228a450f9143142d081603180e5143507fe06089e281cb08440b3803d01ca08140ff820900c6172c6a191a326d508260bf85990f8e08649b583ab026e429c1f887a3034a20cc6c6820903f908663ed87c70c16067ca7383f31a9208641ec897311ba1edc8718927091e345210cc17f0b322a6a0ffc211018200f40ff80d8841321ec921420580c600f40d182039dbe4d22072c0e5042200f40ffcedf00c60eba072c0e500c632ea072c0630f8e03e2031c03d0182182c072806313c6076c5b98edf24f247e450f8a17101a27da031c0e5007a059c1d682031dbe49e46ec90bd23f2510c38587050e2215fc2c7879b0f4a458c32281ff03b60814a1282070f6e249c03190e3018e123c2018cc9122e5052103ca971546465c540420583b608140bc8e131036324c92d8cd6840b2a5453f9197154107fe06085eb03fe29bc5ba8bb30342249c08690e308062ebc2739464840703049b580d9033e45bc1d381370b7e249c957865500c5039630580e5017107de51091431431039601e816703ee0eb406085eb01ca2f041018edf19aa2b2c0d281792366249c32a80631a79080e06080e5178217ac69f8acd02f2067c1d38cd500c61e0c88740e581821f7c1d98203074e068c0728acf284a237c692420381820ecc3ef81a31dbe335c5679369192507fe0608b9e83ef182c3e3841683d72e8c5d841079a4e041c684403d82ce06ec01e81eb03ee07fc005841d239e08062cc8c9d19d633046358785034a0fb46c641ff82ce00f40f583a7075a33ac5548cc10b8645ba0fbc187007b07dc01e81bb02ce16640ff800b083a473c10083dd001610748e78c9b18be4854419887b0611080665c8c9319ae05fc1ea83e11a4507fe305818101f107de01e8167018207dc00591cf03fe2e5c43a8b9e83ff03045e241f7818203662308bc4807b0eb40ff81bb02ce0304305803d042e059c2cc80c10c1637641d3814f12e6509406c81f7242a0f8c3cf88331ad616fc43d84e7127e2a048bf861f0e261064371876283ef509455190e30f6e249c201848f03ed03660ee8acf19ae05e490a83e310624bac30e80d91a2900f6305814f26d600f46a1916f0f06018c1d3813683ff06ec0b383ad0182278c0ee80c10c160e9c0a7897314de2e7c87281a1124e20748718403105241d4a84848f176107de83a8cc883e3331c0378cc8837706ec1a241eb81822e920ddc1a30376002c8e7816701aa0a8c0ae817f07aa49b20f1c7df03c60a8c0ae81f3159d078e0608b9514da4cf45ce41df954645e464d41d781822e5c0ff8a6e83770d141d68167074e03540ae921507c620cc8a481bb21ca2b2a0ddc7df0b7e2b3a06ac0c1076502be1d38cd4807b0fac3dc81dd0b3215142f585fb02f231340cf861d106220cc9758829219e23248a495090aaa02bc0dd803d088e03544008ee70aae195420440378dce47d401b41d3984a487207fc4f901fe0c9c38141cd84060b82060c20b018105760ae8cd4836b17ac285853d120d061e30590de828700044b983d907ae3272060c05f1096030209cc57f0f4a1e1a060c05f01820eba09bc13719b103060d180c1030e05dc0ef820d0c16075c0a18c4b270a04e446d91490336359a09cc5eb238e0a0427c813903531f6c6924143a2f603d40d8860b1ace05dc0f2860b0106066c193881d104206a441490cf1022074c0a1897309ce13e4a21800113d206d472287db183a349c0e68d16836b26bc68a8d250dca2a140da816683bf0304106818703ae07662f5860b03be076496141df8bd6182c67581d983ba0f541468d6683af))))) (q (q (q (ReplayFast.packedGroup 6 0xf040e88001033a4fec0d3868f0d2e3b3411d82cf297e05ac5d48b39198a31bc0f69196834f16743da891310ee069c4e18b9318ba45fc64c41a7965e2b74a538b12833b00f459989d715c6282c58c41879dbe061a0c8c03d2979062e02a8203030b0eb41d380d3030a061e8fc879b01e205bc28e8fb9030106162e28139807a2be202ac055041648844c483af06f60de41bb820d23f215fc2b081c529f20a443df899d03ca256c0d38028821323f42ba85af286200a42b040559dbe015206dc10925ea036c11d942280ab06141d6813924f2084402a4139830a0eb4a21818703f60f048fc86290dc608440e58099a61a04e48b68e7b002a02640e641878b1203c40b781811402147204cd4b1013106161d780d30b1203c48fc879b02de06047dc80cf0a3906061d98bba82df057466840d3a4f2034a030c0610d51050e1f6824926f9010e5e08043178904be1f98b6c81ef1694a9740e7a44a228a014c0e7083e014401440e781d607343328028813316c451b951f0ac245b40c585d9214101562d8816f05164c241e3805506fe1dcc9c190770bc215740f382d70962291202ad3090b62547c89d8a3700aa482416b809905b103965f08be5196a1a5465140d38f7e07ec9ec91f9217a510c40f85930b1e1ea43d28ae9042e20fc11c82e10292054c45a40cf85164b6ca00837b06f20ddc89d856305b20b5c2d78184813312c4a77406fa886491a030c5af0cae18940c889650cae2434067402985ae0b8414986e8803f007c060806f030201845cb83d5178a168c0148bb103ba08440e989e280df018400f81810182050c0eb4061875a030400f83a7173e2f144b4896700522ec40698181007a17ac53787db178e01845c783e10b4625a44b3806f158a18345d984fd09062eba037c8d710ee00cc1248b74803f034c0c08029007a007c04c80e50366168c3ed80e701ee04bc0c3806f215206ec10c8a1a830f084400f412f995242a466440e799b242a465d40e58756007a04cc3ad003d01be50f8b0118c5007e0698181005203042f5801f00de1f1c2dd800b083a07ec07280e70b46183404c812f158a13f48548cab194a2604241409981323322073cacf19724cf466b40e58bd6235c46c8a29105248540ef406f81f236bc9b5401f8182182c10b83a7284a060403787db0b46034c0ee8029007a182c0a7897301ca007c6ec80e7025e0f8c90a879f1ad620cc10384e709d623548a4887b23d20e540ce8171067e1c443b187650d1e39443be8389227e0884a2b883f0b9e4292097d4250bd62a8c63183e7123213ac097401fa84a1f6c2d181dd0c1604dc9628ad11ace0f8c00f91971ad608246a484eb030d067663e94a71811061ea2081a8825f26144c38cd903e2120c66540e58302034c1d3806f0fb600a401e8cc9132e266468b921500c220cc639887b294e3012037c0d3030200a44d789ad1a2a2b3c2d2819f074e335c1f1921500de35ac41980e51a0e13ac43d8a531a4a51042418c93025e350a069c0c10766061c0c0802901a606740d982a3215205720d9c18103ba00a468a8cd7197248541ea88311052396c1088a52833b06740d940d3875a061c0c080290c16509406981b30b4602e40ae87df07c6344c2828d6a8367345469e8cd7159e140c4a840d3830e50940c080290c16105c0ae83e3242a20cc514887b11ae06cc2d187df1ad6344c56584eb09fa00cc69080d31cf2248428e41b39a2a34f456785032255061e06083b30c16061c2dd8416830f0ea40c38181074e06763ef8acb21960a8a0c3cd3d0fba350c0c383a90b75061e0c08d3d005234542818acf18a20e9c65c4181805200f40608ba5131a262c66e8ceb0b460d140c08cc10fb60694676806118d60fb45c0806f09d6336c2418cde830306042dd8186830333ac0608ba503b6262c4c6803d068a0e9c66087db0f3e33b403081b2828716ec06c4099995207cc55b402983c607fc0ed80290132002c6758345239e10740ce40998052061a031c19f12e900a60ff81e300c600f42fb80c103fa00a43e386070016107450391cf013206ec65c8c9b050e168c6528b8128c213e46554099807a17ac10d81711e1a06048548204805307f40ff81e300c600f4305814301f21b940ec936b013200a41004099a406026431f855a83fb07fc0f18063007a17ac0d1800b0546473c1ea815d07c642a490a81a5145207f446b8171090100a62f59215005228a43dc88d7120e3422102ccc7050e318a100c3ab026d07fe0608ba503c6018c01e80c10bd62e5c4b480d9178a0ecc00580e7239e168c5c78b9f040a0f841a0860d11ae21dc1c88b7483c70eb40728062830300f46838d43050e039c64940d5a94e2b3a069cd050fbe341a031c0c101a6018c4f18a231436035400591cf143e42a452940d58c162dcc031c21100c5034e1d680638bd6018c069818101aa288c4de8a1b09da07cc52a85bb143d035630581430dca00f429880d48303182c069806301720d140c0800b239e0a8c0f1815d03e62b2a0c0c5eb0c165254a4983d509da31445b88d4109ee14241f39491293e453c5c640d380c6076c01e860b01a6060449b83a713ee287c5298b730f3e039c443418183b600f4305818112e6053c4c6818719d6039c1d3819c830314c437280d5a0ea1d9c3f2840f2399034e031860b068a02e401e83a7284a) (ReplayFast.packedGroup 6 0x29f45358a7114e6232c53b407ba3f215fc1d787bf0faa1ea40838e210f4a163c2c9881f00464f64a2180f722d6146c05286a900f623f41c08377046e0f44075897d02d602b419380cd233e2fd44ca40ad926224b40a1893280cb47e43d287a90f36163c2bf802d04260ebc3df881f00464f643ea944301a607ec35a915507821c1441f823915860b840e68167286a4b840288065101214cc237406591fa52144fd875b07120cfc4eb80ad15b2167c04181bf00ca206c586887703162ca459540d395f200b410983af0f7e1f548fc87a9020e4f6406d80d30f4a163c2bf8023020a020c07b860f27ee0402083d0d50e4a0f1c35b88b68203029435480e1108a3bd207bd4430c263b142e685d122da4c24461837721aa137c53c80df87be23f206dca5914ca297452b814314b5034e4e089bf139227140a189d2815b295c5308a5f14c6040405640bf95f2010c2df804a813f012c2cf805e80ef097c12e8d750d124d9403b90d8813b27943ec89e081330b4416784bc80f3268c08d406f8c520d62035c3270652292202ac05511fa382c0358ed7013900de14591ad062e1c5408e402d806e00b4304820b288601bc03c809905c60a2c4ce820d26120f1c2ed87c1013e0e2c8bd81b1270a41c41a880f502220e1437a8ac9149a304c1a58d1d1a6e05dc0cd881b103a22bc867950f2312340420b8d2b0b5e47140b2409f806e01bc69d8cd10f4600b41058ac90342079404c820d149a304c04189a705160f1c4ce87c126b60cfc03c9443075e34dc0678377069a38f40b382d701be206c0bc889710ee46fc1cb8ebd04ce3ae204cc07900de00b4a2181e5041600dc04c820d22f606c41d389a300022b245268c131a6e32244d38cb1064e020c0bb819b103a208441490cf102246244f48d2b22ee344420b8a85023e18641ab8ebc81330264037802d0416304c69b8c891592334448e81a110fa208c72a81bc813301bc01b8d3a80df00b40608078805b00b4145809f16ae0f1c0378099019e0ddc0b382d7018e061c5dd4099878e0ebc1cd831701ea2b2469b8bbb196216ac04c406f806e00b4145809f16ae0f1c19f83ad075601bc0b38d3b1a6e2eec6588cd10f3a46240d283f1228a22f204fc037005a01e401e806f019e0a2c1e383af20e20d441cd8353062e03d404f9443082e1f6c38489af01b6085a04fcbc715a232ec2d28099833e47740bb912e80df033c14583c72612072c12a402d806e01bc01680991826352469b8bbb1a762b242d5879d03b60fcca259197278e32c204cc02d16ad018655187a3040d00b601b8d6700f200dc01683a700c100b603c803d00de00dc1d7944301f2105c9b58d4901b205dc07b8e1307e6206c40e9149042e26c4514882911b6245449c91dd272e44ac68b81a901ea031c27384fd0e1a056c6848107278200b446087ac80f300dc5c8406f806e0eac0378b571ace352469b8cd125463ee45dd406f875600dc5c88d6700c3352406c813703b6465c96287a31a85017e59989d716c62c644098a6880ab4ef434c40378f7e01540118edf00de082c0f29221133a025c10681af075e0dec1bc8377006e07140308108806f47e40378edf04160ebc910837703ca1efc4ce81af0f62083402a80970f4a16143ea94430c0e02fc01b871115d205d430c800711fa1d6c0328b5f00be25fc52540378f7e3b7c037820b075e207c910837706f207944ce81af0f62083402a809723f253e43d4858f0b0a15fc3ea895b162204548ba8037030223f2037d1f90f4a1ea43cd858f0afe1efc3ea8edf00460154a21806f05161c7c38c850d15120e146c18239075a033c48880c7030a4c1c0b381570d964f9404c8ae100f22d1a04cc03d17721edc563406fa3f21e943d4858f0afe1efc3ea8edf28864f64037809904220ebc0698061013606440a6815302b20b5c170809f21aa1b7c26f85cd1145026e1c0838306ee45b489d409980de47e43d287a91dbe510c04d81fb107e085c0e583ad0131026e2c480551dbe34dc8fc879b0a3a026c05c406f8f7e3b7c9ec91f90f3601540ae83ad01a601bc082803d1772333c7dc8c86820b0414570415d9dbe0ebc1088edf23f21e6c02a8d37007a2bdc09ccb3113aa2b845058b168137057450583b2812f30440608af6805b16bc4b1809b012e06b40168351074904165988b5902862c5a07fcc93028634f2037cc11007a2bda011c0270036004c011806e80ab510c3df860700aa04e410581e5244226744c483af06f60ddc3ea91f9041a1ec437a858501ea02fc0cb84af0e221b940ba82e1018e041434780ff182606cc5268c891a3a069c68041b3952626e455d880f155d069e1938b0681ff030407f41058ece129c33740ff82ce179c07f8a5915d62bbc5ea810481ff059c2f3859d13ae2c6407f8b4e832f04e40f291f90b0a1efc3ea80550c0e1ec405f87a90b1e15fc10692211312082c1d7837706f2207c4ce81af29f2256c588811522ea00dc0c0819191fa16220c0c5750302065a01bc7bf2796195c01b806e831709241cb4181882611b209cc05502ce510c3df813924f20a2c3428c4f078e079c3ea91f92a0a1c6473d8475075a360c063819101e206040c3c7b71591061644b8cc327d104e602a818500aa061c09c8c12830f3b7c3df91f90f4a2a243cd858f0afe4f6402a83af0316059ca21818703f6)) (q (ReplayFast.packedGroup 6 0x46468e91851a0201ec0b3943121ee1404688407b8a8a17bc263896a80f301ac032802300f20eb410b85bd070a29344d28cd11a6e2b2468e84190b56020c31286270c5208e45458821115220448c28d0100f634d441f948525a101ee4d2833109f64d540a281551a2101e6011806b00ca0024005841d02de02e498895050faa1c746728d35196234dc68e887506621a4c1a084fb02ce410481f890d29e101ae5ab80658012007c0168009003e2e44004802300ca0eb400f82170b7a2ccc4eb8b5f12b229a45a780f102fa13e40b385e724890196032801f1721019600f800b083a0502011c009004601940354073a586338a032c06500e30e9c02a406b8012008c5ab8065803e00b64928b90804700240168b57004601540a8806516e635241938cd10492018402f4065934a269c1e0406187de2eda02fd005120a31dc6aa901b20b20c0c7c5402d8012007c0118b9100c20544016805f1412092459b83e10fde4012030c3af0016072c10587d30f361e9409c819d261a168c5a48b191666275c5c18ae280bf25f44a383c0805b25344a583c08047002402f8023082e14740b78249005a2824802405f803e050202ac001006f33941ea8cb0805b339464483e119a1008e0358a1106623212004c02d042a002414583c7288600b40118061074e0d3c1bb82d705b2017c032800905160f1c030837705ae00b4a218023074e0d3c16c805f01660d3403886b7006e044408c8909144a1c8201bc00900c20a2c1e3837705ae008c06380cf02ce015401b8a8115f21edc021406180aa00dc004828b078e00b41d7820f20e20e7c1cd831713460184039816680ef174c60c407395f22dd460b8a8123462f9a01bc02d042a002414583c7288600b40118055006e0e9c1a6834f06ee0b5c16c805f0166051c039807100cb083c0324073862a4232038c28b131e46b4512890904b500de02a802300120a2c1e3802d075e083c838839f06a60e6c18b80f5134601840b380370096167c038804300ee294c0398b5e80ef1f649698b5b279e20b2039c083059501c60148b62806f0a2c18b89a328861c2401b86e300224bb437d8b8901d5019605986e50dc6225c420811d1b2e4a4202fc31d00be1b8c38440618c06151c2d6915709ae01c202fc31d062e1a1c35b8d7519861c8486b889680ab084c016402380120a2ca21802d041e1efc342950522e2084c8fc87d500460ebc1c287a50e32143448881851b050026004820f005900260168215001100a66a18cbb23462f1a004c02d00120e9c1d5917100522a0457c8b7517ce305c2fe87ea805300241d3802d0052015402f808300c22f145cb8b8f02ee0c9c0cd881d1042433c408918902ce455c273913526aa2ecc28a8bb080c3020c1d3802d03b6019465c806118bd01960ed81770336206c40e8a29105247748bb80fb241a324c63991a30a2a0252030c0fb0b5650aa02fc055005200244f1802d22e20e9c0ed8a1b14aa285c529817707e63bca02ac029001200b48b889d715c6067c58c8b6317962d7a014c02d00120e9c1d59171137a29bc54b8ad1064e03ec1f98f8b204e048403c887f009601cc8c1873b04850026016821300ca00a402a800900be059c2f9915722c2148454089f716ea30246108bfc80bf2be43108a8080ab00a40168213075e180c02a81670a8e16b42f9915701364e6c8aa9161158602943ae88fc80ab00a4032802d04260ebc2a7807700c2167c02a838106ee487c8b683c722c20b4416780a5026a021c041805f02f23b1c75d8ec31d3e125450e405580c2167c01680650052153c03b8213075e024c043808300aa23f403d805f02f206e440d881d1452433c2aa81eb033e076c8ee854301f631ca02ac25f18ee246c12e86890eca02b4008861100a9021e4eb89e3033e021c493853300f6500a043c54f033e50744934061805a0194014854f00ee084c1d789bd14d22a5c193806107020e0c1bb921f078e0b3c0434061805a084c0328a6f0a9e26f454b80fb064e00a41d7809300c2246c6aa8f8f1d6209dc7bf40879eae033455b40618a9e00b410983af00ca00a404988fd00f629a44de807703b601841938a9680c323f48669183010e3bc40308ab8810f2a3c04383ed153d024e03b82130aea3cac53c92e10a6616cc03d90c505ae0b843b2829309fe0a6203dd44322c2251434e869f0ba245b41a788c280ef42ec29686e50bea109c3b187e50d822c12014c065005a084c1d7802902ce01dc00480be80ef00b410983af0052059c0328099013e034c04181790372206c51480770086067c0ed85bf23ba04bc2a18c7280ef0ebc85d85f5014a1aa403d88fd18ee355403b89a11d923ab475e8ec10e7e024a069c02d0426012a056c21f1ab502664de809913ad00a601686030b5a17cc8ab8c57013602740148ac303d2291204ec4a511a502660bc859f0132076c8c9881b145207dc8538a1e813302744ef407b86ee20642288099078d01960168213075e510c3df91f927b2008c40f857f0f361ea43d2806500f607ec8aa83c1107e08e41708ac3018e50d49708167015a05b454040ad815a034c0bc80831d723af41338eba81a729bc0ed8206815b26f43db89e280f701948fc87a90afe1efc01187d5005a084c1d781071c4201ec4fb80ad01a6059c2f980e727b6063a069cb75033e076c2a18c04815b) (q (ReplayFast.packedGroup 6 0x244b9802d003e3b7c1d383ab01260f6407c40938bd6030406c80f926d61694033402d8c1600b2048d05d1f62154c833406b80d60c72043cf391ae61ff2040c13d08e501f6757838680f717dca1b4003800627e203cc785182d01d62fb951e80e7076c90892ce80d7043c4ee406593aa030452540618d2a341a02fcb23007a32c202acb1d07e22b5a005c00b083900fe1f683f1192d00ce5db806107ca319a011c7bf22120f32004c023042a002401f801f1826008c1068055074e0eb4004803f003e33945648cd11a6e2eec0ee85ab034248543cf83e31066000495c914910f638f4019839500fa091c13683b725fe460c167901a80ab00fc004801f00a900fe011820d172200fc1d38af9075a01e40118a6912b225745998b5f15c62b640a09215106645240928b3f078214dc460403f9722212c108802380ca008c01f83a717d900fe011805f007e01940048bf300d601cc040807b22ae083c2f985ad0a8e06dc30189f7075e306c2e985330a4214b4052888b04fa2b0c43c8091286e01d43c884da80f700fc02f8023001201945f9808100e606dc0b3819502f207d43c98fc3041e53b2039ca8107562fb2035c02300ca24945f64065807e017c011806500e601ac1d6808702ce16b48ab807b0342306c4fb85d322aa14841078c05181215b45ba40879502306c938820f16e902061ea8be680e7017c011820f16ea008c60b805f010201941f1803f0b7e059c0398c5707fa455c2f985ad00464854419887b22920e2c8f4803302e2024c232849f070602744b689f7180a2f6c1e08b7b12410206011807300f70eb4540407380be01ae1c5807080cb008c0048bf280bf008c0048034807f008c57c403595f2007c6094029a5a6294a011c05f00460024035803f074e0eac039820f00f600a465c8acf1a862f140bb8c4d2162066a014c3a70756083c03d81dd006a16ac014808100ca2e5c1ea828d266e17c40b395311761020602185ab07d6512c3ec8cb68053020c0ee8cbb178e00a41ea94f702ce0a3469385ad0be2388468b4035874e0eac107807b03ba180c5688a99006a0f5499b804b02ce151c2d685f322ae4584290888d010101ee5548c9d19d62e9404185ab02ee076c8d194f72326059c66f881d0b5a3884414917719b901ce52a8a53137a286c51185ab041e1ef44f1403f80d6017c011800900e60eb40438099013601ec66b8acf07ca068401f8d3d041e2f1485385bf1066059c8a485f301ae4584683403f875a2b3c04183e50f720cc41078eef178a15d44af803f0dea475c692407b875a026c962809f014201ec1078b9f284a486c626407b8b56020c3dc85ff03ba0f9454588b91036207449188ad0f9a083c03d81670b5a455c62b91550a42100c56a407b8dea06842a1807b1762166c5d940a1a58a1ee40ee83ad15460f941078a6f284a429c41888ad0142059c2d6915718ae45542908403156e126455e40a1a14e20e4418895f0bfe15142f7859d0246171c21584c708f2152455e409f8fb2012c66a80831172083c5e0409b9a86336456881a11caa206c5149215041e2f1a04ccaa9198233ac67680831172083c5d2408794aa287c52989bd14460684969820f13c6429c938883302ce45242f9812522c228ca035c05f0046083c49280870426212c035809917822e7c53789e312ce2f144b483310342020c72a8419104208e4428881124c2091ca3b90bb0a0e2ec204cc00900be008c1078925010e084c04c884b00d6026c04f80830142335466b8331007e466c4ed8cca8143020c01183e3242a42cc4198167229246a4049409fa84a0a945678acb127e250c5518693066210641f190550c4a08e4354890d16d2197c7ed843f2176416c82b9053156e239462a409b83ba084c4928a1f14a626f41f185ab0b7e4ae40b38171012502665118aa9174a33ac04181db0b5650aca7b80f525b2337a049c06b0b5a17cc8ab8c57093e11941fe83830832027401280e6810f008c107805f001201cc1d68087013207ec0a8809307810266107809917822e7c5c78a6f13c62f140d082491caa4984428882081330264a1281dd041e48fc419887b0136027c6318cd705ce2a8a04fd425247e20cc43d91490c06027c0b385470b5a4e6c0508e5501fd0286567879f040d027e2a785bf01aa187a04dca17143e529c529409987ce0f8c631408794462e946608c6b03b60fb40434093804a005c110822526ea03ac37282d8810f4724419914910f6021c0e18a8b0ad2465a043caa7294e2a32039c0710045017e02f80230012083c1098b5f13ae2cdc5b18a6915c60196626819f2435017e0118009041e017c109884b074e2cdc03580651662255c4aa89d514ce2b845ac841901060cc401f83e30c4a08e47778b4d0dee0324a3b406b874e1ad4050841d0e26029c1c287bb07b64cc42bf87a9107e08e48aa875f05c20b640e68161009a005422c838880cb275c5348b3300d62b8a02fc023001201cc1d3807900ca2cc458b89d504920f84193805e80cb01e40118073075a083c032407980122cda039c5bb00e3084c1d7406b834a446a032cb1913ae29a41738ae280470024032806b00e201ac0328023001201e402a83ad16e601cc0ee8d3b19a234dc56492c50bfe0f943dc85ab01062a2c45c881b103a20845dd8877115e248c45480330f9a091c37a831f01ea) (ReplayFast.packedGroup 6 0x3c02b8521001205548ab818302ce10ec219908304261384361805d00264d9c21195170ece018c33386631e6e20dc3d995191eae07840a5400f80ae148400481552a2e455c0c181670afa10ec2199083219a084c07c84e100ba4d9c0618031025e003c3be89e313ae45bc4de40f98a421ad42a88132806303e4084400f801e057c018812d1d61015e290871500ae04ca086c10d20c1003e098800e81ff043c08b80ff1da1045e15f82c31da5043e77b8ed905763c1a086c2c91fb903fe1648eec80af043c02b800902121af438a80ff0cb64a42084cf39010e545c02888ec81ff14842cd80630ec503e635e80f78cb6018a02bc0bd0e2a148402b876302de066202bc5210e2a03e40878117017a1a4414b80f700ae018c29094d281f3199c0e54057844a1e642fa895308fe160c21c8667096e043402b810881ef0894027948b01ee17d407c80ff10320402099c4e309c215f4947403180621a6c0af40318d3600c2096c133025a3a8a098c1310399003e7c6813b001d073634d8f8d02523d6208dc1cd0236415c154903682370b0c08d41cda0fe40a41569044806f00dc5ab405d8d8601720e5c6610ec1071633380b313d5070e8228f65055640a20e0c3d719c904e6a698138837f056ca7c41a38346009a09ac2a50269001e1528006837b0a9475a41bb854a2052067c2a5019d06e61529110836f0a9414140e7854a039a010c2a5004106ce152934a80fb0a9403e41b1854a13ca043c2a5010d0026004897280730a9401c40b1854a02c20d7c2a5285d06b6152911c83570a941e740ab854a02aa0d4c2a51539064e1528192834f0a945c54189854a06220d2c2a5120106861528636833f0a94a27419d854a09120cdc2a523e50436152810c832f0a945844191854a1c020c7c2a50381062e1528746830f0a943d04185854a21ba0c1c2a5100d0606152934482fb0a948c84177854a1a92079c2a501e505c61528bee82df0a949c3416d854a253a029c2a500a505ae15286ba82cb0a948a94161854a211a0aec2a522a1056e15293be82b30a94a5c4155854a1b1a0a8c2a5252d053615292a0828f0a9495e4145854a2e620a1c2a5251904fe1529234827b0a940fc4139854a4bea09bc2a5170d042e15284be81eb0a9487440ef854a08fa059c2a5048102be152823c81430a943774063854a1bc202ec2a5053d01262ff87a30342451c62140279a6a085400480a101de2d6c1098acb027e25cc0138049041e1bbc7b680b303b63504689805d2476396c66a8d21104e20ac514914923ba03d486283a71a0a018c65b4049827a00244b98b5b014208540138213159604fc1ec8cb71a8234f468981390092042c2f993f7026e22e4057413f842a293a09ccafd093648ec07e880b0586461a050c21300962d6c00489730272032c09e81db021642ec2d691571c42139c09f8d031a3e0214050413f80923084682413d841e010a09cc215005104de56580851a0904d68d28318825f00244b9856102050496023812505520a9c6ee41259c6e0abc6eb412381ae12ac79b412182324b043d982b720d5001e35490bb0b150016003800482370adc80d41198232046c831411985520b0c81c410382ce026608c809905820b0c7ba8f790aa63ca2049c78d01263f2c0a582ab1f5a154c815409982060b347ab4093812602647ab411f842a359a08dc2b7204104667e5814b058a3f048448553213904565c98cb307e23262088d0911fda0afc82440eba6d62b22074c009217a49e4382829e80cf03a4075806680330064998410d803211da06ec01901b9042600c81aa820f006448b410580320f02080c01928f503fe00c870681f700648ac40f980322a1207bc019221103c600c916281db00643214067842208545648b5701da019c1068bbb033e03c496785bf106634ac8a483a719a247a40b88f0d1a0222546b340f187e24f1a076c215001225cc5ab812b196103ae07487db00cf085469d85a304222b44004897316c617ac0608bc701d603e41ec806681d708545b18d3b01822f1c0ed802d19b24b142f5803d042a105c1088ad11a7650c460d8d09021a465c0d494a11a9103a668b82150fb63442030c0611a7a1a5c68240618d260182073c62d2859036e00489730002105c0a091f907ae02e206ac0d5007a036c34a869319fd008e00c802281b72c2c69940d781ae3fbc135904a81af035c15d82c920c5035e7fd82c31fbd03560708b590d2a2cf2069c2a91d9d015602a8b24819f00641e080b10c4a189c38991a50542006c13140cd80121bc2064c5f72626158a05fc0f9196102e61a28ce481672f043668bb0815b002437740279476032c5ee4025844a08849ba8182802f005c00489731302089411383c700020f4c4c54017801225cc1128221002e009401392ba814303f409f92dc813f189498f402b8b9e1102010c1f9047a013c15c401980420854004897300420e1400c84010c720ffc315809f0a42258440386f1299a09041584027842a03a2010c0090c7a18ac1c28019080218e4015864107fe009c31980211b7a269c4d789ab1c8a1f6c050945f15d203b437890bd1aa20ae2050c38507fe49cc4d8409f801218e431580a10dd6027a050c0091b8d027e00c802701d23ce44b9409d85a6462a04dc4ab21d502661548f230aa63d2a049c2c1056a3eac2a9901c805b)))) (q (q (ReplayFast.packedGroup 6 0xe4008809d074e019403e805504c631fc5c88319003e00ca03ec1c3012a3d52032c0190c76018a02bc023001e07ba017c00f0046199c0f7400f8046002435e800f005e015c0508063001201f432d866700f2019203ec15b029a05bc05e8bc880cb00243338803041a083c000806500fa025c19687cb1e5a01c43ab81ab01534dbc79b40578d7a015a03ecb61018234e2017c009001e083403e400f805e003c10a808b801201f603e8b9b1691003e017800f011601bc9bb400f805e1af4011800900c6199c33186651bee059c00781d50295003e01786bd0012018c33186651bee0854050800f04264d9c9b2811d0012084c35e80630cc619946fb9367031e4d940ca865b0cce028401c8215074e098c18f87590152072423840a986e623f460b402f81521af401740a9815a02a410b86bd00460024031865b0cc6199403c8b5f1a6e04ac01e818d003502a635e8023019a199c32d8663015201e603c8008817741241638fdc8153198c33386450422008c00480a10e5a20dc5af8d151a6e2b3c5e2812b01a200b43db878b1006335c48583f112521f8204ec3c700bb00241bb813c806b02cc004402f80ba0022011c0090046054ca8b40238012061c0c29517015a00e40db80230cc6018c35e9313042a0e9c1bd8263005e00240db80232a2e198c03186bd26260e9c0764023815a002401c95170422061c0c581850046073c0268379042a0e9c04e8263005e0f1c004800117220f5c86f402f85aa0f1c01a88fd0cb60412011c0ad001206dc01c95170e5a0b54093818703160614054821501f20e9c13180bb02c603f485e8023020a00040b28759005e19140248fd5105e11340b940fd8012545c076c2150012545c16a8039030a098c0b18c7f023e092447e81491a92069419040bb801202b401c8185074e098ca8b8215036e0b540c386bd016e03a4076865b017503e610a8211075e16ec00d80f78012034e00083d91721030e417874f1fa902a605483a7267d02a600d835b06d1012602482bb015102ee47e8d668153034c768409585820aa47a440939e323c1415b8eea811701bc004807f192a07bc35e86ed0cb6198c03c407f80120854a8b407d973601fa03cc8370f663cda037c01300120854a8b805500de00dc64a86bd02c101c67b78f3b05763d7a037c21500260024a8b805500de325441b86bd0f6603dc79b406f801201640b3921f00a6026435e805d8cce018a02cc0090b5a17cc02e4055802607bc15c8667006e01542f9916109b501560f7800902ce487c0298092806f06f40044021835e1a8200dc01b00b201c200dc01b006e008402a81ef26120f1c03e8059001201e4093821702ee545c9c184b12a3e017a010c01b0042002200ac0af01de00540374037806e0002042c2bb1fa1008601085a880ab006c01080088037002400d808b02da32540048059011605b400d808500fa02dc0b88159083a3fdc02a88168117006c0428009011605740de81b3033e0252045c0090036021403e8059192a3fdc05b80e9022a015602c800900f2049ca8b811300aa106c01e401b97ce002409e8085003606ac3ab81d111f9006e03c8009027a1af40428059015206ec3bc816f003602f409a80011b2e074404540a9a17a02fa045c08b1e6d029e0ce862921410256004809916ee04ba045c32d01163cb413b8ea281170b1c7bf81291da1021603e93b900f101f659180c11961016602c802d041e32c202cc3ab00fa2c8c02c8533012a01e400481270061016603c8127010a455c2908058810b01e400481270062059a03ec02d196101e650d80790016085405f4079841a0854108884b00f100de01b801f164501e662f8b23196232ec5cb802d03b6326c2728be680e702f40c740599532286c02c8b9680670e2c019401d809e0072030c0610c09017603e81b080b7069c004405782c2002200ec35f003900eea2d84710d3e03ea009c013042a294c10a803b00ae004c29689d7012a083c4f1805b2346287c1d38a1a80b74a7c04a403b802600ec10a8a5480af004c10a8213137901264338ed0808f011c02482a9056e3902024ce37055a39b2009c20f2176004c093852d08fe17d48ab86130b3615f42a64013807601246938bb31a4a2d3c109801300ae2af46658085117101260248057807617d4296821322c202540098d09175e2cfc559929f198d012601d852d085a015c5e28bc70b4e084c537809500262b8c2a28b9f02f2012202bcc3318422b3c07e84f500b62a8c009c3a7002500ee8aa857f0a5a455c2fa91610d6a015c0b385ef00ba05e403c800923f2083c053803b18e231f46148b8e8077032c192808b00762ecc66f83e700e5022e66d8baf07ae09fa01dcc29010a13d401d8ba480f3002402e91550a5a455c02b8167042a15fc0bc85ef0d6a47e410780a713c6288c90683d70115017610a91550b6a26f4004805722aa16d41078a6f22aa15fc05391f9019616d42fa91610d6a076c5488a9715522acc55e83e7064a13d49f04057817608548aa85b50bea458435a80a88027004c59182150a5a025400985f50a9e06543c9916106e62d7c57c8a6913ae1e14041817b1d95004e00480130a5a08548ab820f032a1e4c0b3803107b205fc7d28fc3045601e2018cb971532003450d40138a5a28dc00989eb097221cc3b34013946e06cc09e84b8801f) (ReplayFast.packedGroup 6 0x2405b9517035a03a400686bd1ac21b8425984a3006e4c3c10b860900b603ec3878b73172203ac19680c101063bbc0368d3a801b00140048003016e06b40008007003e03a400a80ff16e62e446b383d90106006c1d680ea800f000c00a8007192a1af400780050012007c027803128ea199403c84171a6e05040df803d00ea085a003c005002a0024003800118f2007c20b814101b606fc3df83d90afe085c0cb83ad00bd001e0018009000a007c003815b082d001e00186bd001e02dc0028015001202ac08981ad042e00041d683ab083601dc3c981a1035e51d401e801d04c623f457340058006005400486030042083c0088007016e545c0cd8113000a026c2bc8055009e0e22003c60b0032083c0108011004e084c00a8009192a003c0038f370e9e00d42528c57001a059a008c0150012004c00795171929000e00a802f001e002400181a103de04946a68023003e0044023820f0049008e004801503de00bc0018177001e12cc063805703420f1c03e8023079a021c98781e511060112011cd4d024a178c3df816b0186068a001c02f001e004c00f86e10db60054004800103de015c6a694432612128c258802b006e085c037930f00b6012401d805900060304011806914d100de007801300120eb4014402f802a16a2014c01700c6021200ac009264a00540be8213005e059c00c820f001b00a41328043001a012a00ac01f005e00541d68377261e0f2c3df8416802b002401081b3002900be017801f00124c94110805d001e199c09e82d5038a00b41d38037038e0eb41e381a722da041498784b7020214a40b3854517222dcc63f80eb009a00f468e80411a01017600481bd005e007c004805d011e00b4029c009264a014c8b680990ac6059a02ec2b900c206a40a29517000205d408c87b314a6305c5af8d37036a341a026c089172100be01b80090026545c007932502fa059c0298098805b0ddc00a402b8f7e00ba00ac009002a013402e800100ee00b4045802a80bb059c004815d0f2a05a402e8098811704f4004404d80be0056004800100ee0054026801b05450056004800100ee00b400a404d8012022c0008077005a00ae0488093033e00ac160804c81274d440044091859a0b0c0488f5106c60d9479281371ec1024616182cd01ea029c7b083711e4901de03b8cb0811700240ae801f001e054406485f70ac61dbc0d0801b23f203da00fc0010116007c59b408b8022000400483d71721015e0f784ab0b51015602a8056806b00d49a74089807a34da01ac03505760b0479a40879a9a04940c0408581a6006a03fd35f05520212008c0190002002403f801f166e2d5c4ac802d020a2ccc312862900ca021c96880110cc216a2043c0b116320f8408d401f8012007c0e0407f800202e41eb814080fb0eb41d5835880ef0f645ab406f9e5606b2028c0d91775013e33180308043008400480ef041e0854004804f010e32540029516809f0084004800f0026013c255803103dd013e00c860b001e004c0138009009e001c061404f801200c635e889e80430024010819f004200240d98009004206440b3866b0cce057404c40218062084c01083ae8063085400480310cbe19746fb820f042632540639517002601160b380190086012c3db82648063189c00c8009042a3254a8b80130c4a00c402287210c16009c06b875120c900c63378c95042a00240288086804318a431280170cc60194007865b0cca503400782130032085485d85f50c16009c0048603041e008430980c3009e06540b3857902de00c41b4839b0786015ca3b807900ed00c6072803101220cbc4e34065820e003a031c6e102090186031948300c241aa031d48305860aa481d4061856e409202dcaf90182304a02ccbb5010628b202bc889078a093202ac5e30bae17742e883c301e5013e05b91e4809b41ac7d9836b2085011e35c87c4808b42ec8d7851522ae489a01cc111021a0b0c15d8ff8806b02ec7ac402fa17a1f4c35b80f08007000c0178a3501062ad2017c003150602244de402b90e23ca200cc009005e0164029802b243e00dc00c8103005601fa017c02b003201fc64a402b8032083c017802b0066001410a802f005600cc00c80870011001606390bb0026084c00480e3008a013407f888302ce1aa400280d701c21aac3db8a75159500ce0278034805f42ec2fa80190012325415c8059103212f42c3805b239e0ddc00a402b8056189400c86070072002402780af074e14bc10990bb014a051401b84a70a2a17d400986110156044c047813f087a098c05a802f0236011c18b80330602474c0628f85024100e685d801300320024354806101ad00ae2fa8019001243ac2bc857f23f21f4c2f1802b0c9219b40a385a8803300240078213002617d485d80390342085400c89250cca199ca0683af004243ac2bf91f90fa6177c25b817706ba50d41c44021801200840078061024500e600780130cc6006600480e703720062019c473000a00be0308092804b064c12640238f8e008c014806f14a5008e3e38b728023089400493e3019d003e0198023001e004401781ef0cce022c10a802500322e42019c023001e004400481ef01160854068814f013a3372017c023001e07bc333803300110046004802f002200ce35b8062802302b402b802f001e008c004813d0166)) (q (ReplayFast.packedGroup 4 0x7c00481bd00a5001e00082d50006001400f8157000e00cc1bb866d22da0f1c22884b51c35001e00081b3001100060008005842a000a000c0010b52325405b801f001603a400380050012000c0ab80391fee04e41d3805118fe0fc46a18d271a7613ac033400b8006000464a815702a600242d4801f082e162406d90bd0afe163c0c4814301be0232000c00b000200346b0800900e6063c0078489003e510c002800304221b8408291c300ce028ca18804c801b003c244801f000e00140018211001649e4a508067159e0e9c0288b91009a4ac469b8d2528620b6c30e400b803e000c00480010d7a227c3329475001e105c2c491f9217a15fc2c7818900f6020447e80d502a63cda000c00f003e510c0038005000600240f7805726120f1c89480010962038c0a9814906f20dec1a7834d00fe0374515800b00d60c5c0b2868708e2030c7ea806501aa15da005d4430016018c015809f2179002e028803f18fd001e1068002800b00240028007003600041518076800f007c3df8017001247e485e8edf025605043d287a900162a2403281431929001600480d3017d000e00480050006089400a800d192a003c0038063000200dc10b805b16e62e4401480cb065a03041d388031e5a34ec3e580710eae042c054400d800e001400f8003044a) (q (ReplayFast.packedGroup 1 0x7c0008007005a11441e3916d0012000c3f493250979000e002801f00160004003802d08a245b400180090a624c9425b400b801e00140008007005a) (ReplayFast.packedGroup 0 0xb000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33205 : (runProg 6 (evenMask 217) (s33205,get4 s33205 0) p33205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h62 h64 h78 h80 h84 h92 h96 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u32 := (R u96 Z1625 96)
  have u95 := (R u96 (R u92 (R u80 Z1657 80) 92) 96)
  have u94 := (R u96 (R u92 (R u80 Z1663 80) 92) 96)
  have u88 := (R u96 (R u92 (R u80 Z1668 80) 92) 96)
  have u128 := (R u96 (R u92 (R u80 Z1670 80) 92) 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s33205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R Z7492 u94 94),(R u1 Z3 1)⟩,⟨(R Z749 u16 16),Z4804,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5391 u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6370 u95 95),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z151,Z3591,(R (R Z7773 u94 94) u95 95),Z151⟩,⟨Z1063,(R (R (R Z4950 u62 62) u84 84) u126 126),Z1063,Z1063⟩,⟨(R u109 Z1925 109),Z5573,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),(R Z6618 u95 95),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z320,Z3821,Z320,Z320⟩,⟨Z1163,(R Z5094 u78 78),Z1163,Z1163⟩,⟨Z2062,(R (R Z5809 u62 62) u126 126),Z2062,Z2062⟩,⟨Z2811,(R Z6849 u94 94),Z2811,Z2811⟩⟩,⟨⟨Z480,(R (R Z4462 u62 62) u126 126),Z480,Z480⟩,⟨(R u92 Z1347 92),Z5218,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2230 107),Z6022,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2956,(R Z7073 u94 94),Z2956,Z2956⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3436,(R Z7573 u88 88),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4848,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1778,(R (R Z5441 u62 62) u126 126),Z1778,Z1778⟩,⟨(R u49 Z2502 49),(R Z6416 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3641,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1093,(R Z4999 u124 124),Z1093,Z1093⟩,⟨Z1976,Z5621,Z1976,Z1976⟩,⟨(R Z2675 u124 124),Z6717,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z350,Z3875,Z350,Z350⟩,⟨(R Z1200 u95 95),(R Z5119 u78 78),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2083,(R (R Z5848 u62 62) u126 126),Z2083,Z2083⟩,⟨Z2834,Z6902,Z2834,Z2834⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4688 u62 62) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1394 92),Z5262,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2247 43),Z6142,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3015 43),(R Z7150 u95 95),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3493,(R Z7638 u88 88),(R u1 Z44 1)⟩,⟨(R Z932 u84 84),Z4882,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1838,(R Z5485 u124 124),Z1838,Z1838⟩,⟨(R u113 Z2520 113),(R Z6478 u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3710,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1109,(R Z5044 u124 124),Z1109,Z1109⟩,⟨Z1996,(R (R Z5661 u62 62) u126 126),Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R Z6756 u95 95),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4115 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1255,(R Z5164 u78 78),Z1255,Z1255⟩,⟨Z2100,(R (R Z5871 u62 62) u126 126),Z2100,Z2100⟩,⟨Z2850,(R Z6950 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4752 u78 78) u84 84),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1490,(R (R Z5308 u62 62) u126 126),Z1490,Z1490⟩,⟨(R u45 Z2306 45),(R Z6204 u95 95),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 Z3150 109),(R Z7261 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3545,(R Z7674 u88 88),(R u1 Z100 1)⟩,⟨(R Z985 u84 84),(R Z4913 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1877,Z5521,Z1877,Z1877⟩,⟨(R u113 Z2552 113),(R Z6576 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z285,Z3764,Z285,Z285⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5070 u78 78) u124 124),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2046,(R (R Z5741 u62 62) u126 126),Z2046,Z2046⟩,⟨Z2772,Z6801,Z2772,Z2772⟩⟩,⟨⟨(R u1 Z411 1),Z4220,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1312,(R (R Z5191 u78 78) u124 124),Z1312,Z1312⟩,⟨Z2205,Z5988,Z2205,Z2205⟩,⟨(R Z2889 u88 88),(R Z6980 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4781 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1583,(R Z5343 u84 84),Z1583,Z1583⟩,⟨(R u109 Z2326 109),(R Z6318 u95 95),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 (R (R Z3286 u32 32) u62 62) 64),(R Z7430 u88 88),(R u64 (R (R Z3286 u32 32) u62 62) 64),(R u64 (R (R Z3286 u32 32) u62 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R Z7513 u94 94),(R u1 Z9 1)⟩,⟨(R Z776 u95 95),(R Z4810 u124 124),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1754,(R (R (R Z5401 u62 62) u84 84) u126 126),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6382,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z161,Z3602,(R Z7778 u94 94),Z161⟩,⟨Z1068,Z4961,Z1068,Z1068⟩,⟨Z1943,(R (R Z5579 u62 62) u126 126),Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z6638,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z332,Z3842,Z332,Z332⟩,⟨Z1167,(R (R (R Z5100 u62 62) u78 78) u126 126),Z1167,Z1167⟩,⟨Z2066,(R (R Z5816 u62 62) u126 126),Z2066,Z2066⟩,⟨Z2817,(R Z6853 u94 94),Z2817,Z2817⟩⟩,⟨⟨Z495,Z4512,Z495,Z495⟩,⟨(R Z1358 u94 94),Z5224,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2235 107),(R Z6066 u94 94),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2971 u62 62),(R (R Z7109 u88 88) u94 94),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3452,(R (R Z7597 u94 94) u95 95),(R u65 Z31 65)⟩,⟨Z883,Z4869,Z883,Z883⟩,⟨Z1782,(R (R Z5452 u62 62) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2508 113),Z6426,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3656,Z194,Z194⟩,⟨Z1097,(R (R Z5010 u62 62) u126 126),Z1097,Z1097⟩,⟨Z1984,(R (R Z5630 u62 62) u126 126),Z1984,Z1984⟩,⟨(R (R Z2679 u84 84) u124 124),Z6725,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z354,Z3889,Z354,Z354⟩,⟨Z1208,(R Z5129 u78 78),Z1208,Z1208⟩,⟨Z2087,(R Z5854 u124 124),Z2087,Z2087⟩,⟨Z2838,Z6913,Z2838,Z2838⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4715 u62 62) u126 126),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1442 92),Z5280,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2251 43),Z6160,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3042 107),(R Z7206 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R (R Z7654 u88 88) u94 94),(R u65 Z64 65)⟩,⟨Z941,Z4894,Z941,Z941⟩,⟨Z1852,(R Z5491 u124 124),Z1852,Z1852⟩,⟨(R u49 Z2524 49),(R Z6502 u95 95),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z258,Z3719,Z258,Z258⟩,⟨Z1113,(R (R Z5049 u62 62) u126 126),Z1113,Z1113⟩,⟨Z2017,(R (R Z5685 u62 62) u126 126),Z2017,Z2017⟩,⟨Z2731,Z6761,Z2731,Z2731⟩⟩,⟨⟨(R u80 Z381 80),(R Z4136 u78 78),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1279,(R (R (R Z5170 u62 62) u78 78) u126 126),Z1279,Z1279⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5960,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u64 Z2854 64),(R Z6963 u95 95),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4756 u78 78),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z5319 u84 84),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u109 Z2313 109),Z6218,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3213 64),(R Z7402 u94 94),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3551,(R Z7682 u88 88),(R u65 Z115 65)⟩,⟨Z992,(R (R (R Z4919 u62 62) u78 78) u126 126),Z992,Z992⟩,⟨Z1882,(R Z5539 u124 124),Z1882,Z1882⟩,⟨(R u113 Z2556 113),(R Z6584 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3773,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1151,(R (R Z5077 u78 78) u84 84),Z1151,Z1151⟩,⟨Z2050,(R (R Z5748 u62 62) u126 126),Z2050,Z2050⟩,⟨(R Z2781 u126 126),Z6812,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4248 u62 62) u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1316,(R Z5199 u84 84),Z1316,Z1316⟩,⟨(R u43 Z2213 43),(R Z5998 u95 95),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2893,(R Z7003 u94 94),Z2893,Z2893⟩⟩,⟨⟨(R u109 Z664 109),(R Z4788 u84 84),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1587,(R Z5357 u84 84),Z1587,Z1587⟩,⟨(R u45 Z2331 45),Z6332,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3322,(R (R Z7453 u94 94) u95 95),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,(R Z7534 u94 94),(R u65 Z19 65)⟩,⟨(R u96 (R u80 Z820 80) 96),Z4821,(R u96 (R u80 Z820 80) 96),(R u96 (R u80 Z820 80) 96)⟩,⟨Z1769,(R (R Z5409 u84 84) u124 124),Z1769,Z1769⟩,⟨(R u80 Z2479 80),Z6390,(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨Z165,Z3610,(R Z7783 u94 94),Z165⟩,⟨Z1076,Z4972,Z1076,Z1076⟩,⟨Z1959,Z5583,Z1959,Z1959⟩,⟨Z2645,Z6674,Z2645,Z2645⟩⟩,⟨⟨Z340,Z3854,Z340,Z340⟩,⟨Z1187,(R Z5108 u78 78),Z1187,Z1187⟩,⟨Z2072,(R (R Z5830 u62 62) u126 126),Z2072,Z2072⟩,⟨Z2821,Z6869,Z2821,Z2821⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4616 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1381 u28 28),Z5234,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u107 Z2239 107),Z6110,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7119 u94 94),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3462,(R Z7601 u94 94),(R u1 Z36 1)⟩,⟨Z906,(R Z4873 u124 124),Z906,Z906⟩,⟨(R u43 Z1801 43),Z5458,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2512 113),Z6440,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3682,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1101,(R Z5026 u124 124),Z1101,Z1101⟩,⟨Z1988,(R (R Z5645 u62 62) u126 126),Z1988,Z1988⟩,⟨(R u49 Z2688 49),(R Z6736 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z360,Z4004,Z360,Z360⟩,⟨Z1220,(R (R Z5135 u78 78) u124 124),Z1220,Z1220⟩,⟨Z2091,(R (R Z5862 u62 62) u126 126),Z2091,Z2091⟩,⟨(R u64 Z2842 64),(R Z6938 u95 95),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4732 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1466,(R (R Z5290 u62 62) u126 126),Z1466,Z1466⟩,⟨(R u107 Z2272 107),Z6178,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3053 64),(R Z7233 u88 88),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3512,(R (R Z7658 u88 88) u94 94),(R u65 Z68 65)⟩,⟨Z959,Z4900,Z959,Z959⟩,⟨Z1862,(R (R Z5501 u62 62) u126 126),Z1862,Z1862⟩,⟨(R u49 Z2528 49),Z6516,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z267,Z3735,Z267,Z267⟩,⟨Z1128,(R (R Z5056 u62 62) u126 126),Z1128,Z1128⟩,⟨Z2026,(R (R Z5700 u62 62) u126 126),Z2026,Z2026⟩,⟨(R Z2756 u62 62),(R Z6781 u88 88),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u80 Z388 80),(R Z4156 u78 78),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1292,(R (R Z5180 u78 78) u124 124),Z1292,Z1292⟩,⟨Z2174,Z5972,Z2174,Z2174⟩,⟨(R u64 Z2858 64),(R Z6971 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u92 (R u80 Z608 80) 92),(R Z4763 u78 78),(R u92 (R u80 Z608 80) 92),(R u92 (R u80 Z608 80) 92)⟩,⟨(R Z1518 u95 95),(R Z5329 u84 84),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u109 Z2317 109),Z6296,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3258 u128 128),(R Z7415 u95 95),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3559,(R Z7701 u94 94),(R u65 Z125 65)⟩,⟨Z999,(R Z4938 u84 84),Z999,Z999⟩,⟨Z1886,(R (R Z5557 u62 62) u126 126),Z1886,Z1886⟩,⟨Z2575,(R Z6588 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R Z298 u78 78),Z3800,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1155,(R (R Z5082 u78 78) u84 84),Z1155,Z1155⟩,⟨Z2054,Z5792,Z2054,Z2054⟩,⟨(R Z2785 u126 126),(R Z6822 u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z459,(R (R (R Z4308 u62 62) u84 84) u126 126),Z459,Z459⟩,⟨Z1326,(R Z5204 u84 84),Z1326,Z1326⟩,⟨(R u43 Z2219 43),Z6006,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u113 Z2924 113),(R Z7007 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4794 u84 84),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1591,(R Z5364 u84 84),Z1591,Z1591⟩,⟨(R u45 Z2338 45),Z6340,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3328,(R Z7457 u94 94),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3418,(R (R Z7569 u88 88) u94 94),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4825,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1774,(R (R Z5416 u84 84) u124 124),Z1774,Z1774⟩,⟨(R u49 Z2492 49),(R Z6402 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z176,Z3633,(R Z7788 u94 94),Z176⟩,⟨Z1088,(R (R Z4989 u62 62) u126 126),Z1088,Z1088⟩,⟨Z1965,Z5593,Z1965,Z1965⟩,⟨Z2650,Z6694,Z2650,Z2650⟩⟩,⟨⟨Z346,Z3861,Z346,Z346⟩,⟨(R (R Z1196 u88 88) u95 95),(R (R (R Z5113 u62 62) u78 78) u126 126),(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨Z2079,(R (R Z5841 u62 62) u126 126),Z2079,Z2079⟩,⟨Z2828,Z6874,Z2828,Z2828⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4644 u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1385 u28 28),Z5247,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u43 Z2243 43),Z6126,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7140 u94 94),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3467,Z7623,(R u1 Z40 1)⟩,⟨Z927,Z4878,Z927,Z927⟩,⟨(R u107 Z1827 107),(R Z5478 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2516 113),(R (R Z6460 u88 88) u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3690,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1105,Z5035,Z1105,Z1105⟩,⟨Z1992,(R (R (R Z5650 u62 62) u124 124) u126 126),Z1992,Z1992⟩,⟨(R u113 Z2712 113),Z6749,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z369,Z4056,Z369,Z369⟩,⟨(R Z1225 u32 32),(R Z5160 u78 78),(R Z1225 u32 32),(R Z1225 u32 32)⟩,⟨Z2095,(R Z5867 u124 124),Z2095,Z2095⟩,⟨Z2846,Z6942,Z2846,Z2846⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4746,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1474,(R Z5304 u124 124),Z1474,Z1474⟩,⟨(R Z2294 u124 124),Z6190,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u45 Z3121 45),Z7246,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z87,Z3522,(R (R Z7664 u88 88) u95 95),Z87⟩,⟨Z980,(R (R Z4905 u78 78) u84 84),Z980,Z980⟩,⟨Z1870,(R (R Z5508 u62 62) u126 126),Z1870,Z1870⟩,⟨(R u49 Z2532 49),Z6526,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z273,Z3759,Z273,Z273⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5061 u78 78),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2038,(R (R Z5707 u62 62) u126 126),Z2038,Z2038⟩,⟨(R Z2760 u62 62),Z6789,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u80 Z397 80),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1304,(R (R Z5187 u78 78) u124 124),Z1304,Z1304⟩,⟨Z2201,Z5980,Z2201,Z2201⟩,⟨Z2869,(R Z6976 u88 88),Z2869,Z2869⟩⟩,⟨⟨Z618,(R Z4767 u78 78),Z618,Z618⟩,⟨Z1536,(R Z5335 u84 84),Z1536,Z1536⟩,⟨(R u109 Z2322 109),(R Z6304 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3269 64),(R (R Z7425 u88 88) u94 94),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3574,(R (R Z7769 u94 94) u95 95),(R u65 Z130 65)⟩,⟨Z1008,(R Z4946 u84 84),Z1008,Z1008⟩,⟨Z1890,Z5568,Z1890,Z1890⟩,⟨(R u49 Z2588 49),(R Z6596 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z307,Z3816,Z307,Z307⟩,⟨Z1159,(R (R (R (R Z5086 u62 62) u78 78) u84 84) u126 126),Z1159,Z1159⟩,⟨Z2058,(R (R Z5800 u62 62) u126 126),Z2058,Z2058⟩,⟨Z2801,(R Z6826 u88 88),Z2801,Z2801⟩⟩,⟨⟨Z472,(R (R Z4414 u62 62) u126 126),Z472,Z472⟩,⟨(R u92 Z1336 92),Z5210,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2226 107),Z6012,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2937 113),Z7032,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z697 u16 16),(R Z4798 u84 84),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R Z1597 u32 32),(R Z5386 u84 84),(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6358,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,⟨Z3357,Z7475,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3376,(R (R Z7503 u88 88) u94 94),(R u1 Z4 1)⟩,⟨Z750,Z4805,Z750,Z750⟩,⟨Z1731,(R Z5393 u84 84),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6372 u95 95),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z158,Z3595,(R (R Z7774 u94 94) u95 95),Z158⟩,⟨Z1064,(R Z4951 u84 84),Z1064,Z1064⟩,⟨(R u109 Z1930 109),(R (R Z5575 u62 62) u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2612 113),(R Z6620 u95 95),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z323,Z3823,Z323,Z323⟩,⟨Z1164,(R Z5095 u78 78),Z1164,Z1164⟩,⟨Z2063,(R Z5811 u124 124),Z2063,Z2063⟩,⟨Z2812,(R Z6850 u94 94),Z2812,Z2812⟩⟩,⟨⟨Z484,(R (R Z4464 u62 62) u126 126),Z484,Z484⟩,⟨(R u92 Z1348 92),(R Z5219 u124 124),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2232 107),Z6044,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2960,(R Z7086 u94 94),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3437,(R Z7574 u88 88),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4857 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1779,Z5443,Z1779,Z1779⟩,⟨(R u49 Z2505 49),(R Z6418 u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3652,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1094,(R (R Z5000 u62 62) u126 126),Z1094,Z1094⟩,⟨Z1979,(R Z5622 u124 124),Z1979,Z1979⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6719 u88 88),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨Z351,Z3880,Z351,Z351⟩,⟨Z1202,(R (R (R Z5125 u62 62) u78 78) u126 126),Z1202,Z1202⟩,⟨Z2084,Z5849,Z2084,Z2084⟩,⟨Z2835,Z6904,Z2835,Z2835⟩⟩,⟨⟨(R u43 Z528 43),Z4696,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u92 Z1395 92),Z5263,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2248 43),Z6150,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3018 43),Z7191,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3495,(R Z7639 u88 88),(R u1 Z45 1)⟩,⟨(R Z933 u84 84),Z4885,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1841,(R (R Z5486 u62 62) u126 126),Z1841,Z1841⟩,⟨(R u113 Z2521 113),(R Z6480 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3713,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1110,(R (R Z5045 u62 62) u126 126),Z1110,Z1110⟩,⟨Z2003,Z5662,Z2003,Z2003⟩,⟨(R u113 Z2720 113),Z6757,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4116 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1275,(R Z5165 u78 78),Z1275,Z1275⟩,⟨Z2102,(R (R (R Z5872 u62 62) u124 124) u126 126),Z2102,Z2102⟩,⟨(R u64 Z2851 64),Z6954,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z596 80),(R Z4753 u78 78),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1509,Z5309,Z1509,Z1509⟩,⟨(R u45 Z2308 45),Z6206,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u109 Z3151 109),(R Z7263 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3546,(R Z7678 u88 88),(R u1 Z101 1)⟩,⟨(R Z986 u84 84),(R Z4914 u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1879,(R (R Z5530 u62 62) u126 126),Z1879,Z1879⟩,⟨(R u113 Z2553 113),(R Z6578 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z286,Z3765,Z286,Z286⟩,⟨Z1148,(R (R (R Z5071 u62 62) u78 78) u126 126),Z1148,Z1148⟩,⟨Z2047,(R Z5744 u124 124),Z2047,Z2047⟩,⟨Z2773,(R Z6806 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z414 1),Z4224,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1313,(R (R (R Z5192 u62 62) u78 78) u126 126),Z1313,Z1313⟩,⟨Z2206,(R Z5993 u94 94),Z2206,Z2206⟩,⟨(R (R Z2890 u88 88) u128 128),Z6988,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4782 u62 62) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1584,(R Z5348 u84 84),Z1584,Z1584⟩,⟨(R u109 Z2327 109),(R Z6320 u95 95),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3317,(R Z7432 u88 88),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,(R (R Z7531 u94 94) u95 95),(R u1 Z12 1)⟩,⟨(R u96 (R u80 Z809 80) 96),(R (R Z4811 u62 62) u126 126),(R u96 (R u80 Z809 80) 96),(R u96 (R u80 Z809 80) 96)⟩,⟨Z1755,(R Z5403 u84 84),Z1755,Z1755⟩,⟨Z2435,Z6384,Z2435,Z2435⟩⟩,⟨⟨Z162,Z3603,(R Z7779 u94 94),Z162⟩,⟨Z1070,(R (R Z4964 u62 62) u126 126),Z1070,Z1070⟩,⟨Z1950,Z5580,Z1950,Z1950⟩,⟨(R u113 Z2617 113),Z6642,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z333,Z3845,Z333,Z333⟩,⟨Z1168,(R Z5101 u78 78),Z1168,Z1168⟩,⟨Z2067,Z5819,Z2067,Z2067⟩,⟨Z2818,(R Z6854 u94 94),Z2818,Z2818⟩⟩,⟨⟨Z500,(R (R Z4546 u62 62) u126 126),Z500,Z500⟩,⟨Z1360,Z5229,Z1360,Z1360⟩,⟨(R u107 Z2236 107),(R Z6068 u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2972 u62 62),(R (R Z7110 u88 88) u95 95),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3454,(R Z7598 u94 94),(R u65 Z32 65)⟩,⟨Z894,Z4870,Z894,Z894⟩,⟨Z1784,Z5455,Z1784,Z1784⟩,⟨(R u113 Z2509 113),Z6430,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1098,Z5011,Z1098,Z1098⟩,⟨Z1985,(R (R Z5636 u62 62) u126 126),Z1985,Z1985⟩,⟨(R (R Z2680 u84 84) u124 124),Z6726,(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z356,(R Z3980 u78 78),Z356,Z356⟩,⟨Z1211,(R Z5130 u78 78),Z1211,Z1211⟩,⟨Z2088,(R (R Z5855 u62 62) u126 126),Z2088,Z2088⟩,⟨Z2839,Z6933,Z2839,Z2839⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4716 u62 62) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u96 (R u92 Z1445 92) 96),Z5281,(R u96 (R u92 Z1445 92) 96),(R u96 (R u92 Z1445 92) 96)⟩,⟨(R u43 Z2252 43),Z6162,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3044 107),(R Z7215 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,(R (R Z7655 u88 88) u94 94),(R u65 Z65 65)⟩,⟨Z945,(R Z4895 u124 124),Z945,Z945⟩,⟨Z1853,(R (R Z5492 u62 62) u126 126),Z1853,Z1853⟩,⟨(R u49 Z2525 49),(R Z6504 u95 95),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z261,Z3721,Z261,Z261⟩,⟨Z1114,(R (R Z5052 u62 62) u126 126),Z1114,Z1114⟩,⟨Z2018,(R (R Z5691 u62 62) u126 126),Z2018,Z2018⟩,⟨Z2734,Z6762,Z2734,Z2734⟩⟩,⟨⟨Z383,(R Z4142 u78 78),Z383,Z383⟩,⟨Z1281,(R Z5174 u78 78),Z1281,Z1281⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5962,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u64 Z2855 64),Z6964,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u92 (R u80 Z603 80) 92),(R Z4759 u78 78),(R u92 (R u80 Z603 80) 92),(R u92 (R u80 Z603 80) 92)⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z5324 u84 84) u124 124),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u109 Z2314 109),Z6222,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3220 64),Z7406,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3553,(R Z7683 u88 88),(R u65 Z116 65)⟩,⟨Z993,(R Z4921 u84 84),Z993,Z993⟩,⟨Z1883,(R (R Z5540 u62 62) u126 126),Z1883,Z1883⟩,⟨(R u113 Z2557 113),(R Z6585 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3793,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1152,(R (R Z5079 u78 78) u84 84),Z1152,Z1152⟩,⟨Z2051,(R (R (R Z5750 u62 62) u124 124) u126 126),Z2051,Z2051⟩,⟨(R Z2782 u126 126),Z6813,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4252,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1317,(R Z5201 u84 84),Z1317,Z1317⟩,⟨(R u43 Z2214 43),(R Z6000 u95 95),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2898 49),(R Z7004 u94 94),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4790 u84 84),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1588,(R Z5358 u84 84),Z1588,Z1588⟩,⟨(R u45 Z2333 45),Z6334,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3324,(R Z7454 u94 94),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3399,(R Z7535 u94 94),(R u65 Z20 65)⟩,⟨(R u96 (R u80 Z822 80) 96),Z4822,(R u96 (R u80 Z822 80) 96),(R u96 (R u80 Z822 80) 96)⟩,⟨Z1770,(R (R (R Z5410 u62 62) u84 84) u126 126),Z1770,Z1770⟩,⟨(R Z2482 u128 128),Z6392,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z166,Z3613,(R Z7784 u94 94),Z166⟩,⟨Z1077,Z4974,Z1077,Z1077⟩,⟨Z1961,(R (R (R Z5584 u62 62) u124 124) u126 126),Z1961,Z1961⟩,⟨Z2646,Z6678,Z2646,Z2646⟩⟩,⟨⟨Z343,Z3858,Z343,Z343⟩,⟨Z1190,(R Z5110 u78 78),Z1190,Z1190⟩,⟨Z2076,(R (R Z5833 u62 62) u126 126),Z2076,Z2076⟩,⟨Z2822,Z6870,Z2822,Z2822⟩⟩,⟨⟨(R Z507 u78 78),Z4628,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1382 u28 28),Z5242,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2240 107),Z6114,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7137 u94 94) u95 95),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3463,(R Z7602 u94 94),(R u1 Z37 1)⟩,⟨Z907,(R (R Z4874 u62 62) u126 126),Z907,Z907⟩,⟨(R u107 Z1815 107),(R (R Z5462 u62 62) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2513 113),Z6442,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3683,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1102,(R (R Z5027 u62 62) u126 126),Z1102,Z1102⟩,⟨Z1989,Z5646,Z1989,Z1989⟩,⟨(R u49 Z2694 49),(R Z6739 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z363,Z4036,Z363,Z363⟩,⟨(R Z1222 u32 32),(R (R (R Z5136 u62 62) u78 78) u126 126),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2092,(R Z5863 u124 124),Z2092,Z2092⟩,⟨Z2843,Z6939,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z558 107),(R Z4733 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1467,(R (R Z5296 u62 62) u126 126),Z1467,Z1467⟩,⟨(R u107 Z2273 107),Z6180,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u64 Z3063 64),(R Z7234 u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R (R Z7660 u88 88) u95 95),(R u65 Z69 65)⟩,⟨Z960,(R (R (R Z4901 u62 62) u124 124) u126 126),Z960,Z960⟩,⟨Z1863,(R Z5503 u124 124),Z1863,Z1863⟩,⟨(R u49 Z2529 49),Z6518,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z268,Z3741,Z268,Z268⟩,⟨Z1131,(R (R Z5057 u78 78) u84 84),Z1131,Z1131⟩,⟨Z2028,Z5701,Z2028,Z2028⟩,⟨Z2757,(R Z6784 u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u80 Z390 80),(R Z4168 u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1293,(R (R (R Z5181 u62 62) u78 78) u126 126),Z1293,Z1293⟩,⟨Z2175,Z5974,Z2175,Z2175⟩,⟨Z2859,(R (R Z6973 u88 88) u94 94),Z2859,Z2859⟩⟩,⟨⟨(R u80 Z609 80),(R Z4764 u78 78),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1524,(R Z5331 u84 84),Z1524,Z1524⟩,⟨(R u109 Z2319 109),Z6298,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3260 u95 95) u128 128),Z7417,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3564,(R Z7702 u94 94),(R u65 Z126 65)⟩,⟨Z1001,(R Z4940 u84 84),Z1001,Z1001⟩,⟨Z1887,(R (R Z5564 u62 62) u126 126),Z1887,Z1887⟩,⟨(R u49 Z2576 49),(R Z6590 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3810,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1156,(R (R Z5083 u78 78) u84 84),Z1156,Z1156⟩,⟨Z2055,(R (R Z5794 u62 62) u126 126),Z2055,Z2055⟩,⟨(R Z2786 u126 126),(R Z6823 u88 88),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z460,(R (R Z4362 u62 62) u126 126),Z460,Z460⟩,⟨Z1327,(R (R Z5205 u84 84) u124 124),Z1327,Z1327⟩,⟨(R u43 Z2223 43),Z6007,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2928 113),(R Z7010 u95 95),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4795 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1592,(R (R (R Z5371 u62 62) u84 84) u126 126),Z1592,Z1592⟩,⟨(R u109 Z2356 109),Z6350,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3339,(R Z7458 u94 94),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3432,(R (R Z7570 u88 88) u95 95),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4836 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1775,(R (R (R Z5417 u62 62) u84 84) u126 126),Z1775,Z1775⟩,⟨(R u49 Z2495 49),(R Z6404 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z180,Z3635,(R Z7791 u94 94),Z180⟩,⟨Z1089,Z4990,Z1089,Z1089⟩,⟨Z1967,(R (R Z5596 u62 62) u126 126),Z1967,Z1967⟩,⟨Z2651,Z6702,Z2651,Z2651⟩⟩,⟨⟨Z347,Z3863,Z347,Z347⟩,⟨(R Z1197 u88 88),(R Z5114 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2080,(R Z5844 u124 124),Z2080,Z2080⟩,⟨Z2830,(R Z6889 u88 88),Z2830,Z2830⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4666 u62 62) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1388 92),Z5253,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u43 Z2244 43),(R Z6134 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2999,(R Z7141 u94 94),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,Z7628,(R u1 Z41 1)⟩,⟨Z928,Z4879,Z928,Z928⟩,⟨(R u107 Z1828 107),(R (R Z5479 u62 62) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2517 113),(R (R Z6464 u88 88) u95 95),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3691,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1106,Z5037,Z1106,Z1106⟩,⟨Z1993,(R (R Z5652 u62 62) u126 126),Z1993,Z1993⟩,⟨(R u113 Z2713 113),Z6750,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z372,(R Z4060 u84 84),Z372,Z372⟩,⟨(R Z1226 u32 32),(R Z5161 u78 78),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2097,(R (R Z5868 u62 62) u126 126),Z2097,Z2097⟩,⟨Z2847,Z6943,Z2847,Z2847⟩⟩,⟨⟨(R Z587 u16 16),(R Z4748 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1475,(R (R Z5305 u62 62) u126 126),Z1475,Z1475⟩,⟨(R u45 Z2299 45),(R Z6198 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3143 109),(R (R Z7257 u94 94) u95 95),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z88,Z3524,(R (R Z7665 u88 88) u95 95),Z88⟩,⟨Z981,(R Z4907 u78 78),Z981,Z981⟩,⟨Z1873,Z5509,Z1873,Z1873⟩,⟨(R u113 Z2549 113),Z6528,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z276,Z3760,Z276,Z276⟩,⟨(R Z1144 u88 88),(R Z5065 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2041,(R (R Z5723 u62 62) u126 126),Z2041,Z2041⟩,⟨Z2763,(R Z6794 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4183 u62 62) u78 78) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1305,(R (R (R Z5188 u62 62) u78 78) u126 126),Z1305,Z1305⟩,⟨Z2202,(R Z5982 u88 88),Z2202,Z2202⟩,⟨Z2872,(R Z6977 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u45 Z622 45),Z4769,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1540 u32 32),(R (R (R Z5338 u62 62) u84 84) u126 126),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u109 Z2323 109),Z6306,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3270 64),(R (R Z7426 u88 88) u95 95),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨Z139,Z3575,(R (R Z7770 u94 94) u95 95),Z139⟩,⟨(R Z1014 u28 28),(R Z4947 u84 84),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u45 Z1892 45),(R Z5569 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),(R Z6604 u95 95),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z308,Z3817,Z308,Z308⟩,⟨Z1160,(R (R Z5087 u78 78) u84 84),Z1160,Z1160⟩,⟨Z2059,(R (R Z5805 u62 62) u126 126),Z2059,Z2059⟩,⟨Z2807,(R Z6830 u94 94),Z2807,Z2807⟩⟩,⟨⟨Z475,(R (R Z4415 u62 62) u126 126),Z475,Z475⟩,⟨(R u92 Z1337 92),Z5213,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2227 107),Z6014,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2942,(R Z7044 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),Z4799,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5387 u84 84) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6360,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3359,Z7479,Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3378,(R (R Z7504 u88 88) u95 95),(R u1 Z5 1)⟩,⟨(R u80 Z751 80),Z4806,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨Z1742,(R (R (R Z5395 u62 62) u84 84) u126 126),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6374,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z159,Z3598,(R Z7776 u94 94),Z159⟩,⟨Z1065,Z4957,Z1065,Z1065⟩,⟨(R u109 Z1931 109),Z5577,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),(R Z6624 u95 95),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z329,Z3825,Z329,Z329⟩,⟨Z1165,(R Z5096 u78 78),Z1165,Z1165⟩,⟨Z2064,(R (R Z5812 u62 62) u126 126),Z2064,Z2064⟩,⟨Z2815,(R Z6851 u94 94),Z2815,Z2815⟩⟩,⟨⟨Z485,(R (R Z4506 u62 62) u126 126),Z485,Z485⟩,⟨(R u92 Z1349 92),(R (R Z5220 u62 62) u126 126),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2233 107),Z6050,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2962,Z7092,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3439,(R Z7576 u88 88),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4858,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1780,Z5447,Z1780,Z1780⟩,⟨(R u113 Z2506 113),(R Z6420 u95 95),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3653,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1095,Z5001,Z1095,Z1095⟩,⟨Z1981,(R (R Z5623 u62 62) u126 126),Z1981,Z1981⟩,⟨(R Z2677 u84 84),(R Z6722 u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z352,Z3881,Z352,Z352⟩,⟨Z1204,(R Z5126 u78 78),Z1204,Z1204⟩,⟨Z2085,(R (R (R Z5850 u62 62) u124 124) u126 126),Z2085,Z2085⟩,⟨Z2836,(R Z6905 u88 88),Z2836,Z2836⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4702 u62 62) u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1412 u95 95),(R (R Z5266 u62 62) u126 126),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u43 Z2249 43),Z6152,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3037 107),(R Z7193 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3496,(R (R (R Z7652 u88 88) u94 94) u95 95),(R u65 Z62 65)⟩,⟨Z934,(R (R Z4887 u62 62) u126 126),Z934,Z934⟩,⟨Z1849,Z5487,Z1849,Z1849⟩,⟨Z2522,(R Z6484 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z244,Z3715,Z244,Z244⟩,⟨Z1111,Z5046,Z1111,Z1111⟩,⟨Z2006,Z5675,Z2006,Z2006⟩,⟨(R u113 Z2725 113),Z6758,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4124 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1276,(R Z5168 u78 78),Z1276,Z1276⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5956,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2852,(R Z6959 u88 88),Z2852,Z2852⟩⟩,⟨⟨(R u92 (R u80 Z597 80) 92),(R Z4754 u78 78),(R u92 (R u80 Z597 80) 92),(R u92 (R u80 Z597 80) 92)⟩,⟨Z1510,(R (R (R Z5310 u62 62) u124 124) u126 126),Z1510,Z1510⟩,⟨(R u45 Z2310 45),Z6214,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3153 u126 126),Z7398,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3547,(R Z7679 u88 88),(R u1 Z102 1)⟩,⟨Z988,(R Z4917 u78 78),Z988,Z988⟩,⟨Z1880,Z5531,Z1880,Z1880⟩,⟨(R u113 Z2554 113),(R Z6580 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z289,Z3767,Z289,Z289⟩,⟨Z1149,(R (R Z5074 u78 78) u84 84),Z1149,Z1149⟩,⟨Z2048,(R (R Z5745 u62 62) u126 126),Z2048,Z2048⟩,⟨Z2776,(R Z6809 u94 94),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z434 65),Z4232,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1314,(R Z5194 u84 84),Z1314,Z1314⟩,⟨(R u43 Z2210 43),(R Z5994 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7001 u94 94) u95 95),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u109 Z660 109),Z4783,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1585,(R (R Z5349 u84 84) u124 124),Z1585,Z1585⟩,⟨(R u109 Z2328 109),Z6322,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,(R Z7435 u94 94),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3393,(R Z7532 u94 94),(R u1 Z14 1)⟩,⟨(R u96 (R u80 Z811 80) 96),Z4817,(R u96 (R u80 Z811 80) 96),(R u96 (R u80 Z811 80) 96)⟩,⟨Z1756,(R (R (R Z5406 u62 62) u84 84) u126 126),Z1756,Z1756⟩,⟨(R Z2457 u16 16),Z6386,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z163,Z3604,(R Z7780 u94 94),Z163⟩,⟨Z1071,Z4968,Z1071,Z1071⟩,⟨Z1955,(R Z5581 u124 124),Z1955,Z1955⟩,⟨Z2626,Z6646,Z2626,Z2626⟩⟩,⟨⟨Z335,Z3847,Z335,Z335⟩,⟨Z1173,(R Z5106 u78 78),Z1173,Z1173⟩,⟨Z2068,(R (R Z5821 u62 62) u126 126),Z2068,Z2068⟩,⟨Z2819,(R Z6857 u95 95),Z2819,Z2819⟩⟩,⟨⟨Z501,(R (R Z4548 u62 62) u126 126),Z501,Z501⟩,⟨Z1371,Z5231,Z1371,Z1371⟩,⟨(R u107 Z2237 107),Z6084,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2992,(R Z7112 u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3458,(R Z7599 u94 94),(R u65 Z34 65)⟩,⟨Z904,Z4871,Z904,Z904⟩,⟨(R u43 Z1789 43),Z5456,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2510 113),Z6434,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1099,Z5023,Z1099,Z1099⟩,⟨Z1986,(R (R Z5641 u62 62) u126 126),Z1986,Z1986⟩,⟨Z2681,Z6731,Z2681,Z2681⟩⟩,⟨⟨Z357,Z3984,Z357,Z357⟩,⟨Z1213,(R Z5131 u78 78),Z1213,Z1213⟩,⟨Z2089,(R (R Z5858 u62 62) u126 126),Z2089,Z2089⟩,⟨Z2840,(R Z6934 u88 88),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4722 u62 62) u124 124) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u96 (R u92 Z1451 92) 96),(R Z5282 u124 124),(R u96 (R u92 Z1451 92) 96),(R u96 (R u92 Z1451 92) 96)⟩,⟨(R u107 Z2269 107),Z6174,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3045 107),(R Z7218 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3503,(R (R Z7656 u88 88) u94 94),(R u65 Z66 65)⟩,⟨Z957,(R (R Z4896 u62 62) u126 126),Z957,Z957⟩,⟨Z1856,Z5494,Z1856,Z1856⟩,⟨(R u49 Z2526 49),Z6506,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z262,Z3724,Z262,Z262⟩,⟨Z1115,Z5053,Z1115,Z1115⟩,⟨Z2020,(R (R Z5696 u62 62) u126 126),Z2020,Z2020⟩,⟨Z2750,Z6779,Z2750,Z2750⟩⟩,⟨⟨(R u80 Z384 80),(R Z4144 u78 78),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1286,(R (R Z5175 u78 78) u124 124),Z1286,Z1286⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5964,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,Z6967,Z2856,Z2856⟩⟩,⟨⟨(R u92 Z605 92),(R Z4760 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R (R Z5325 u62 62) u84 84) u126 126),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u109 Z2315 109),Z6226,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3237,(R Z7411 u88 88),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3555,(R (R Z7697 u94 94) u95 95),(R u65 Z117 65)⟩,⟨Z995,(R Z4934 u124 124),Z995,Z995⟩,⟨Z1884,Z5541,Z1884,Z1884⟩,⟨(R u113 Z2558 113),(R Z6586 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z296,Z3794,Z296,Z296⟩,⟨Z1153,(R (R Z5080 u78 78) u84 84),Z1153,Z1153⟩,⟨Z2052,(R (R Z5752 u62 62) u126 126),Z2052,Z2052⟩,⟨Z2783,(R (R Z6820 u88 88) u94 94),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4306 u62 62) u84 84) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1324,(R Z5202 u84 84),Z1324,Z1324⟩,⟨(R u43 Z2216 43),Z6002,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u49 Z2902 49),(R Z7005 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z679,(R Z4791 u84 84),Z679,Z679⟩,⟨Z1589,(R (R (R Z5361 u62 62) u84 84) u126 126),Z1589,Z1589⟩,⟨(R u45 Z2334 45),Z6336,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3325,(R Z7455 u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,(R Z7536 u94 94),(R u65 Z21 65)⟩,⟨(R u96 (R u80 Z823 80) 96),(R Z4823 u124 124),(R u96 (R u80 Z823 80) 96),(R u96 (R u80 Z823 80) 96)⟩,⟨Z1771,(R (R (R Z5413 u62 62) u84 84) u126 126),Z1771,Z1771⟩,⟨(R u49 Z2490 49),Z6394,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z167,Z3620,(R Z7785 u94 94),Z167⟩,⟨Z1082,(R Z4976 u124 124),Z1082,Z1082⟩,⟨Z1962,(R Z5585 u124 124),Z1962,Z1962⟩,⟨Z2647,Z6682,Z2647,Z2647⟩⟩,⟨⟨Z344,Z3859,Z344,Z344⟩,⟨Z1193,(R Z5111 u78 78),Z1193,Z1193⟩,⟨Z2077,(R (R (R Z5835 u62 62) u124 124) u126 126),Z2077,Z2077⟩,⟨Z2823,Z6871,Z2823,Z2823⟩⟩,⟨⟨(R Z508 u78 78),(R Z4640 u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1383 u28 28),(R Z5244 u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2241 107),Z6118,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z2996 u124 124),(R Z7138 u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3464,(R Z7603 u94 94),(R u1 Z38 1)⟩,⟨Z908,Z4875,Z908,Z908⟩,⟨(R u107 Z1818 107),Z5463,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2514 113),(R Z6452 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1103,Z5028,Z1103,Z1103⟩,⟨Z1990,(R Z5647 u124 124),Z1990,Z1990⟩,⟨(R u49 Z2700 49),(R Z6740 u95 95),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z365,(R (R Z4042 u62 62) u126 126),Z365,Z365⟩,⟨(R Z1223 u32 32),(R Z5144 u78 78),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2093,(R (R Z5864 u62 62) u126 126),Z2093,Z2093⟩,⟨Z2844,Z6940,Z2844,Z2844⟩⟩,⟨⟨Z559,Z4737,Z559,Z559⟩,⟨Z1468,Z5299,Z1468,Z1468⟩,⟨(R u107 Z2275 107),Z6182,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z3076 u28 28),(R Z7236 u88 88),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,(R (R Z7662 u88 88) u95 95),(R u65 Z70 65)⟩,⟨Z962,(R (R Z4903 u62 62) u126 126),Z962,Z962⟩,⟨Z1866,(R (R Z5504 u62 62) u126 126),Z1866,Z1866⟩,⟨(R u49 Z2530 49),Z6520,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z270,Z3756,Z270,Z270⟩,⟨Z1140,(R Z5058 u78 78),Z1140,Z1140⟩,⟨Z2029,(R (R Z5703 u62 62) u126 126),Z2029,Z2029⟩,⟨(R Z2758 u62 62),Z6787,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z392,(R (R Z4178 u78 78) u124 124),Z392,Z392⟩,⟨Z1301,(R Z5183 u78 78),Z1301,Z1301⟩,⟨Z2177,Z5976,Z2177,Z2177⟩,⟨(R u64 Z2860 64),(R (R Z6974 u88 88) u95 95),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u92 (R u80 Z610 80) 92),(R (R Z4765 u78 78) u124 124),(R u92 (R u80 Z610 80) 92),(R u92 (R u80 Z610 80) 92)⟩,⟨Z1525,(R Z5332 u84 84),Z1525,Z1525⟩,⟨(R u109 Z2320 109),Z6300,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3261 u95 95) u128 128),Z7418,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3569,(R Z7703 u94 94),(R u65 Z127 65)⟩,⟨Z1002,(R Z4943 u84 84),Z1002,Z1002⟩,⟨Z1888,Z5566,Z1888,Z1888⟩,⟨(R u49 Z2579 49),(R Z6592 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z300,Z3811,Z300,Z300⟩,⟨Z1157,(R (R Z5084 u78 78) u84 84),Z1157,Z1157⟩,⟨Z2056,Z5796,Z2056,Z2056⟩,⟨Z2787,(R Z6824 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z470,(R (R Z4364 u62 62) u126 126),Z470,Z470⟩,⟨(R Z1330 u28 28),(R (R (R Z5206 u62 62) u84 84) u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2224 43),Z6008,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2930 113),Z7018,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4796 u84 84) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1594 u32 32),(R Z5382 u84 84),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u109 Z2357 109),Z6352,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3345,(R Z7459 u94 94),Z3345,Z3345⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3433,(R Z7571 u88 88),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4838,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1776,Z5424,Z1776,Z1776⟩,⟨(R u49 Z2496 49),Z6406,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3637,(R Z7792 u94 94),(R Z188 u84 84)⟩,⟨Z1090,Z4991,Z1090,Z1090⟩,⟨Z1973,(R (R Z5606 u62 62) u126 126),Z1973,Z1973⟩,⟨Z2660,Z6713,Z2660,Z2660⟩⟩,⟨⟨Z348,Z3866,Z348,Z348⟩,⟨(R (R Z1198 u88 88) u95 95),(R Z5115 u78 78),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2081,(R (R Z5845 u62 62) u126 126),Z2081,Z2081⟩,⟨Z2831,(R Z6892 u94 94),Z2831,Z2831⟩⟩,⟨⟨Z512,(R (R Z4668 u62 62) u126 126),Z512,Z512⟩,⟨(R u92 Z1389 92),(R Z5255 u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u43 Z2245 43),(R Z6136 u94 94),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3005 43),(R Z7142 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,(R (R Z7634 u88 88) u94 94),(R u1 Z42 1)⟩,⟨(R Z930 u84 84),(R Z4880 u124 124),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1833,Z5482,Z1833,Z1833⟩,⟨(R u113 Z2518 113),(R Z6472 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3707,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,(R (R Z5040 u62 62) u126 126),Z1107,Z1107⟩,⟨Z1994,Z5658,Z1994,Z1994⟩,⟨(R u113 Z2714 113),(R Z6752 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4100,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1227 u32 32),(R (R Z5162 u78 78) u124 124),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2098,(R (R (R Z5869 u62 62) u124 124) u126 126),Z2098,Z2098⟩,⟨(R u64 Z2848 64),Z6944,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R Z4749 u62 62) u126 126),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1477,Z5306,Z1477,Z1477⟩,⟨(R u45 Z2300 45),(R Z6200 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3145 109),(R Z7258 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3525,(R Z7668 u88 88),(R u1 Z89 1)⟩,⟨(R Z983 u84 84),(R Z4909 u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1875,Z5516,Z1875,Z1875⟩,⟨(R u113 Z2550 113),(R (R Z6570 u94 94) u95 95),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z277,Z3761,Z277,Z277⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5068 u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2043,(R (R Z5730 u62 62) u126 126),Z2043,Z2043⟩,⟨Z2764,(R Z6797 u94 94),Z2764,Z2764⟩⟩,⟨⟨Z406,(R (R (R Z4184 u62 62) u78 78) u126 126),Z406,Z406⟩,⟨Z1306,(R Z5189 u78 78),Z1306,Z1306⟩,⟨Z2203,(R Z5984 u88 88),Z2203,Z2203⟩,⟨Z2878,(R Z6978 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u45 Z628 45),Z4773,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1541 u32 32) u62 62),(R Z5339 u84 84),(R (R Z1541 u32 32) u62 62),(R (R Z1541 u32 32) u62 62)⟩,⟨(R u109 Z2324 109),(R Z6314 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3272 64),(R Z7428 u88 88),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨Z141,Z3578,(R (R Z7771 u94 94) u95 95),Z141⟩,⟨Z1042,(R Z4948 u84 84),Z1042,Z1042⟩,⟨(R u45 Z1904 45),(R (R Z5570 u62 62) u126 126),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2603 113),(R Z6610 u95 95),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z309,Z3818,Z309,Z309⟩,⟨Z1161,(R Z5090 u78 78),Z1161,Z1161⟩,⟨Z2060,Z5807,Z2060,Z2060⟩,⟨Z2809,Z6833,Z2809,Z2809⟩⟩,⟨⟨Z477,(R (R Z4416 u62 62) u126 126),Z477,Z477⟩,⟨Z1342,Z5214,Z1342,Z1342⟩,⟨(R u107 Z2228 107),Z6016,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2946,(R Z7045 u95 95),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),Z4801,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5388 u62 62) u84 84) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6366 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3372,Z7483,Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3384,(R Z7507 u88 88),(R u1 Z8 1)⟩,⟨(R u80 Z752 80),Z4809,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1753,(R Z5397 u84 84),Z1753,Z1753⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6378,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z160,Z3601,(R Z7777 u94 94),Z160⟩,⟨Z1067,Z4960,Z1067,Z1067⟩,⟨Z1939,(R Z5578 u124 124),Z1939,Z1939⟩,⟨(R u113 Z2614 113),Z6634,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z330,Z3830,Z330,Z330⟩,⟨Z1166,(R (R Z5099 u78 78) u124 124),Z1166,Z1166⟩,⟨Z2065,(R (R (R Z5814 u62 62) u124 124) u126 126),Z2065,Z2065⟩,⟨Z2816,(R Z6852 u94 94),Z2816,Z2816⟩⟩,⟨⟨Z489,(R (R Z4508 u62 62) u126 126),Z489,Z489⟩,⟨Z1353,Z5223,Z1353,Z1353⟩,⟨(R u107 Z2234 107),(R Z6056 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2968 u62 62),(R Z7098 u94 94),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3451,Z7584,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4868,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1781,(R Z5451 u124 124),Z1781,Z1781⟩,⟨(R u113 Z2507 113),Z6422,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3654,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1096,(R Z5009 u124 124),Z1096,Z1096⟩,⟨Z1982,Z5627,Z1982,Z1982⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6723 u95 95),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z353,Z3885,Z353,Z353⟩,⟨Z1207,(R Z5127 u78 78),Z1207,Z1207⟩,⟨Z2086,(R (R Z5852 u62 62) u126 126),Z2086,Z2086⟩,⟨Z2837,(R Z6908 u94 94),Z2837,Z2837⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4704 u62 62) u126 126),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u96 (R u92 Z1440 92) 96),Z5267,(R u96 (R u92 Z1440 92) 96),(R u96 (R u92 Z1440 92) 96)⟩,⟨(R u43 Z2250 43),Z6158,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3041 107),Z7200,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,(R (R Z7653 u88 88) u94 94),(R u65 Z63 65)⟩,⟨Z936,(R (R Z4892 u62 62) u126 126),Z936,Z936⟩,⟨Z1850,Z5490,Z1850,Z1850⟩,⟨(R u49 Z2523 49),(R Z6498 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z247,Z3716,Z247,Z247⟩,⟨Z1112,(R Z5048 u124 124),Z1112,Z1112⟩,⟨Z2008,(R (R Z5678 u62 62) u126 126),Z2008,Z2008⟩,⟨(R u113 Z2726 113),Z6760,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z380,(R Z4134 u78 78),Z380,Z380⟩,⟨Z1278,(R (R Z5169 u78 78) u124 124),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5958,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2853,(R Z6962 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R u92 Z599 92),(R Z4755 u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z5312 u62 62) u126 126),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u45 Z2312 45),Z6216,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,(R Z7399 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z113,Z3550,(R Z7680 u88 88),Z113⟩,⟨Z990,(R (R Z4918 u78 78) u124 124),Z990,Z990⟩,⟨Z1881,Z5537,Z1881,Z1881⟩,⟨(R u113 Z2555 113),(R Z6582 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z292,Z3769,Z292,Z292⟩,⟨Z1150,(R (R Z5075 u78 78) u84 84),Z1150,Z1150⟩,⟨Z2049,Z5746,Z2049,Z2049⟩,⟨Z2779,(R Z6810 u95 95),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4246 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1315,(R Z5196 u84 84),Z1315,Z1315⟩,⟨(R u43 Z2212 43),(R Z5996 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7002 u94 94),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4785 u84 84),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1586,(R (R (R Z5350 u62 62) u84 84) u126 126),Z1586,Z1586⟩,⟨(R u45 Z2330 45),Z6330,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3321,Z7442,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3394,(R Z7533 u94 94),(R u1 Z18 1)⟩,⟨(R u96 (R u80 Z813 80) 96),Z4819,(R u96 (R u80 Z813 80) 96),(R u96 (R u80 Z813 80) 96)⟩,⟨Z1768,(R Z5408 u84 84),Z1768,Z1768⟩,⟨(R u80 Z2476 80),Z6388,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨Z164,Z3606,(R Z7782 u94 94),Z164⟩,⟨Z1072,Z4970,Z1072,Z1072⟩,⟨Z1956,(R (R Z5582 u62 62) u126 126),Z1956,Z1956⟩,⟨Z2628,Z6664,Z2628,Z2628⟩⟩,⟨⟨Z336,Z3848,Z336,Z336⟩,⟨Z1186,(R Z5107 u78 78),Z1186,Z1186⟩,⟨Z2069,(R (R Z5826 u62 62) u126 126),Z2069,Z2069⟩,⟨Z2820,Z6863,Z2820,Z2820⟩⟩,⟨⟨Z505,Z4600,Z505,Z505⟩,⟨Z1378,(R (R Z5233 u62 62) u126 126),Z1378,Z1378⟩,⟨(R u107 Z2238 107),Z6102,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7113 u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z3460,(R Z7600 u94 94),Z35⟩,⟨Z905,Z4872,Z905,Z905⟩,⟨(R u43 Z1793 43),Z5457,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2511 113),Z6438,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3680,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1100,Z5024,Z1100,Z1100⟩,⟨Z1987,(R Z5644 u124 124),Z1987,Z1987⟩,⟨(R u49 Z2682 49),Z6735,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z359,(R Z3988 u84 84),Z359,Z359⟩,⟨Z1217,(R Z5133 u78 78),Z1217,Z1217⟩,⟨Z2090,(R (R (R Z5860 u62 62) u124 124) u126 126),Z2090,Z2090⟩,⟨Z2841,(R Z6937 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4724 u62 62) u124 124) u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R Z5283 u62 62) u126 126),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R u107 Z2270 107),Z6176,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3047 u124 124),(R (R Z7229 u88 88) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3506,(R (R Z7657 u88 88) u94 94),(R u65 Z67 65)⟩,⟨Z958,(R (R Z4899 u62 62) u126 126),Z958,Z958⟩,⟨Z1859,(R (R Z5497 u62 62) u126 126),Z1859,Z1859⟩,⟨(R u49 Z2527 49),Z6514,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z263,Z3733,Z263,Z263⟩,⟨Z1127,(R (R (R Z5054 u62 62) u124 124) u126 126),Z1127,Z1127⟩,⟨Z2021,(R Z5699 u124 124),Z2021,Z2021⟩,⟨(R Z2755 u62 62),Z6780,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z386,(R Z4148 u78 78),Z386,Z386⟩,⟨Z1287,(R (R (R Z5176 u62 62) u78 78) u126 126),Z1287,Z1287⟩,⟨Z2155,Z5970,Z2155,Z2155⟩,⟨(R u64 Z2857 64),Z6969,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4761 u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1517 u94 94),(R Z5328 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2316 109),Z6294,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3248,(R Z7414 u94 94),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3557,(R Z7698 u94 94),(R u65 Z118 65)⟩,⟨Z996,(R (R Z4935 u62 62) u126 126),Z996,Z996⟩,⟨Z1885,Z5554,Z1885,Z1885⟩,⟨Z2574,(R Z6587 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R Z297 u78 78),Z3799,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1154,(R (R Z5081 u78 78) u84 84),Z1154,Z1154⟩,⟨Z2053,Z5789,Z2053,Z2053⟩,⟨(R Z2784 u126 126),(R (R Z6821 u88 88) u95 95),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z455,(R (R (R Z4307 u62 62) u84 84) u126 126),Z455,Z455⟩,⟨Z1325,(R Z5203 u84 84),Z1325,Z1325⟩,⟨(R u43 Z2218 43),Z6005,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2921 113),(R Z7006 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z688,(R Z4793 u84 84),Z688,Z688⟩,⟨Z1590,(R Z5362 u84 84),Z1590,Z1590⟩,⟨(R u45 Z2336 45),Z6338,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3326,(R Z7456 u94 94),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3417,(R Z7537 u94 94),(R u65 Z22 65)⟩,⟨(R u80 (R Z825 u78 78) 80),(R (R Z4824 u62 62) u126 126),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1772,(R (R (R (R Z5415 u62 62) u84 84) u124 124) u126 126),Z1772,Z1772⟩,⟨(R u49 Z2491 49),Z6396,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z174,Z3632,(R Z7787 u94 94),Z174⟩,⟨Z1083,(R (R Z4977 u62 62) u126 126),Z1083,Z1083⟩,⟨Z1964,(R (R Z5586 u62 62) u126 126),Z1964,Z1964⟩,⟨Z2648,Z6690,Z2648,Z2648⟩⟩,⟨⟨Z345,Z3860,Z345,Z345⟩,⟨(R (R Z1195 u88 88) u95 95),(R (R Z5112 u78 78) u124 124),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2078,(R (R Z5837 u62 62) u126 126),Z2078,Z2078⟩,⟨Z2827,Z6872,Z2827,Z2827⟩⟩,⟨⟨Z509,(R (R Z4642 u62 62) u126 126),Z509,Z509⟩,⟨(R Z1384 u28 28),(R (R Z5245 u62 62) u126 126),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2242,(R Z6124 u88 88),Z2242,Z2242⟩,⟨(R Z2997 u126 126),(R Z7139 u94 94),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3465,(R Z7608 u95 95),(R u1 Z39 1)⟩,⟨Z926,Z4876,Z926,Z926⟩,⟨(R u107 Z1819 107),Z5477,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2515 113),(R (R Z6458 u88 88) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3688,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1104,(R (R Z5034 u62 62) u126 126),Z1104,Z1104⟩,⟨Z1991,(R (R Z5648 u62 62) u126 126),Z1991,Z1991⟩,⟨(R u113 Z2708 113),Z6742,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z366,(R (R Z4044 u62 62) u126 126),Z366,Z366⟩,⟨Z1224,(R (R (R Z5146 u62 62) u78 78) u126 126),Z1224,Z1224⟩,⟨Z2094,(R (R (R Z5866 u62 62) u124 124) u126 126),Z2094,Z2094⟩,⟨(R u64 Z2845 64),Z6941,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z565,Z4745,Z565,Z565⟩,⟨Z1471,(R (R Z5301 u62 62) u126 126),Z1471,Z1471⟩,⟨(R u107 Z2277 107),(R Z6188 u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3105,(R Z7239 u94 94),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3521,(R (R Z7663 u88 88) u95 95),(R u65 Z71 65)⟩,⟨Z979,(R Z4904 u78 78),Z979,Z979⟩,⟨Z1869,(R (R (R Z5506 u62 62) u124 124) u126 126),Z1869,Z1869⟩,⟨(R u49 Z2531 49),Z6522,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z272,Z3758,Z272,Z272⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5060 u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2032,(R (R (R Z5705 u62 62) u124 124) u126 126),Z2032,Z2032⟩,⟨(R Z2759 u62 62),Z6788,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u80 Z394 80),(R (R Z4180 u78 78) u124 124),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1302,(R (R (R Z5185 u62 62) u78 78) u126 126),Z1302,Z1302⟩,⟨Z2178,Z5978,Z2178,Z2178⟩,⟨Z2867,(R Z6975 u88 88),Z2867,Z2867⟩⟩,⟨⟨(R u92 Z611 92),(R (R (R Z4766 u62 62) u78 78) u126 126),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1527,(R Z5333 u84 84),Z1527,Z1527⟩,⟨(R u109 Z2321 109),(R Z6302 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3262 u95 95) u128 128),Z7419,(R (R Z3262 u95 95) u128 128),(R (R Z3262 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3572,(R Z7708 u95 95),(R u65 Z128 65)⟩,⟨Z1005,(R Z4944 u84 84),Z1005,Z1005⟩,⟨Z1889,Z5567,Z1889,Z1889⟩,⟨(R u49 Z2586 49),(R Z6594 u94 94),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z304,Z3813,Z304,Z304⟩,⟨Z1158,(R (R (R Z5085 u78 78) u84 84) u124 124),Z1158,Z1158⟩,⟨Z2057,Z5798,Z2057,Z2057⟩,⟨Z2795,(R Z6825 u88 88),Z2795,Z2795⟩⟩,⟨⟨Z471,Z4394,Z471,Z471⟩,⟨(R u92 Z1335 92),(R Z5207 u84 84),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2225 43),Z6010,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2934 113),Z7023,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4797 u62 62) u84 84) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1596 u32 32),(R Z5384 u84 84),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u109 Z2360 109),(R Z6356 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3353,(R Z7464 u95 95),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3434,(R Z7572 u88 88),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4847 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1777,(R (R Z5429 u62 62) u126 126),Z1777,Z1777⟩,⟨(R u49 Z2499 49),(R Z6414 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z189,Z3639,Z189,Z189⟩,⟨Z1091,Z4993,Z1091,Z1091⟩,⟨Z1975,Z5620,Z1975,Z1975⟩,⟨Z2666,Z6714,Z2666,Z2666⟩⟩,⟨⟨Z349,Z3868,Z349,Z349⟩,⟨(R (R Z1199 u88 88) u95 95),(R Z5116 u78 78),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2082,(R Z5847 u124 124),Z2082,Z2082⟩,⟨Z2833,Z6895,Z2833,Z2833⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4686 u62 62) u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1390 92),(R (R Z5256 u62 62) u126 126),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2246 43),(R Z6138 u95 95),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3009 43),(R Z7143 u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3491,(R Z7637 u88 88),(R u1 Z43 1)⟩,⟨(R Z931 u84 84),(R (R Z4881 u62 62) u126 126),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1837,Z5484,Z1837,Z1837⟩,⟨(R u113 Z2519 113),(R Z6476 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3708,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,Z5042,Z1108,Z1108⟩,⟨Z1995,(R Z5660 u124 124),Z1995,Z1995⟩,⟨(R u113 Z2718 113),(R Z6755 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4114 u62 62) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1254,(R (R (R Z5163 u62 62) u78 78) u126 126),Z1254,Z1254⟩,⟨Z2099,(R Z5870 u124 124),Z2099,Z2099⟩,⟨(R u64 Z2849 64),(R Z6947 u88 88),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4751 u78 78),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1489,(R Z5307 u124 124),Z1489,Z1489⟩,⟨(R u45 Z2301 45),(R Z6202 u95 95),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3147 109),(R Z7259 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3540,(R Z7669 u88 88),(R u1 Z91 1)⟩,⟨(R Z984 u84 84),(R Z4912 u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1876,(R (R Z5519 u62 62) u126 126),Z1876,Z1876⟩,⟨(R u113 Z2551 113),(R Z6574 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z283,Z3763,Z283,Z283⟩,⟨(R Z1146 u94 94),(R Z5069 u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2044,(R (R Z5736 u62 62) u126 126),Z2044,Z2044⟩,⟨Z2770,Z6800,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z408 1),(R Z4188 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1307,(R (R (R (R Z5190 u62 62) u78 78) u124 124) u126 126),Z1307,Z1307⟩,⟨Z2204,Z5986,Z2204,Z2204⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z6979 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4780,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1545 u32 32) u62 62),(R Z5341 u84 84),(R (R Z1545 u32 32) u62 62),(R (R Z1545 u32 32) u62 62)⟩,⟨(R u109 Z2325 109),(R Z6316 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3281 64),(R Z7429 u88 88),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨Z148,Z3589,(R (R Z7772 u94 94) u95 95),Z148⟩,⟨Z1044,(R (R Z4949 u84 84) u124 124),Z1044,Z1044⟩,⟨(R u109 Z1918 109),Z5571,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2604 113),(R Z6612 u95 95),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z310,Z3820,Z310,Z310⟩,⟨Z1162,(R Z5093 u78 78),Z1162,Z1162⟩,⟨Z2061,(R Z5808 u124 124),Z2061,Z2061⟩,⟨Z2810,(R (R Z6848 u94 94) u95 95),Z2810,Z2810⟩⟩,⟨⟨Z478,(R (R Z4461 u62 62) u126 126),Z478,Z478⟩,⟨Z1343,Z5215,Z1343,Z1343⟩,⟨(R u107 Z2229 107),Z6018,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2949,(R Z7070 u88 88),Z2949,Z2949⟩⟩,⟨⟨(R Z748 u16 16),Z4802,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5389 u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6368 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3373,(R Z7489 u88 88),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33205 ok33205)
