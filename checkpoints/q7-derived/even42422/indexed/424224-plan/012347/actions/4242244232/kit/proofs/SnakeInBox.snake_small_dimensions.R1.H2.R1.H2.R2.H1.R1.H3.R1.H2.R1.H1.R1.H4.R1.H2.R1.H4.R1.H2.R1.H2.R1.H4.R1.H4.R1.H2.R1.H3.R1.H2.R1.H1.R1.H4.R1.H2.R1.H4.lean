import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28021 : Store4 := (node (node (node (node (node (node (lf 4650039322884967428) (lf 26213896222) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 62740111) (lf 17062862815256) (lf 62740111) (lf 62740111)) (node (lf 109267) (lf 13768878751802) (lf 109267) (lf 109267)) (node (lf 31779385) (lf 21513662484) (lf 31779385) (lf 31779385))) (node (node (lf 53287563) (lf 14593536337978) (lf 53287563) (lf 53287563)) (node (lf 8739115545) (lf 26862452764) (lf 8739115545) (lf 8739115545)) (node (lf 63069) (lf 8741144852742220) (lf 63069) (lf 63069)) (node (lf 211225) (lf 16793901000772) (lf 211225) (lf 211225))) (node (node (lf 6565383) (lf 11548688) (lf 6565383) (lf 6565383)) (node (lf 101059) (lf 7895064474849310) (lf 101059) (lf 101059)) (node (lf 8530729332999330) (lf 8313700577454088) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 203089) (lf 14318905096248) (lf 203089) (lf 203089))) (node (node (lf 18979) (lf 17481623703568) (lf 18979) (lf 18979)) (node (lf 14651005509) (lf 15418152481836) (lf 14651005509) (lf 14651005509)) (node (lf 121579) (lf 14315162738700) (lf 121579) (lf 121579)) (lf 26220194832))) (node (node (node (lf 68101) (lf 17064349200414) (lf 68101) (lf 68101)) (node (lf 16016933) (lf 8740313239693336) (lf 16016933) (lf 16016933)) (node (lf 8600133718083732) (lf 8950874281383994) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 128699) (lf 13076581085204) (lf 128699) (lf 128699))) (node (node (lf 27417449604) (lf 30115938368) (lf 27417449604) (lf 27417449604)) (node (lf 33738290859) (lf 17069842143260) (lf 33738290859) (lf 33738290859)) (node (lf 128667) (lf 15352396292104) (lf 128667) (lf 128667)) (node (lf 218399) (lf 8597240898675748) (lf 218399) (lf 218399))) (node (node (lf 9857674860046344) (lf 15414394371088) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 30791801541) (lf 24441804840) (lf 30791801541) (lf 30791801541)) (node (lf 64342693) (lf 8385306272746504) (lf 64342693) (lf 64342693)) (node (lf 211297) (lf 8317830725410876) (lf 211297) (lf 211297))) (node (node (lf 30644978820) (lf 20417886232) (lf 30644978820) (lf 30644978820)) (node (lf 31867640461) (lf 14595931543596) (lf 31867640461) (lf 31867640461)) (node (lf 62770895) (lf 6626363069977612) (lf 62770895) (lf 62770895)) (lf 33317488144))) (node (node (node (lf 51726981) (lf 42762284) (lf 51726981) (lf 51726981)) (node (lf 10844766130430996) (lf 24979722268) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 126675) (lf 14183613110336) (lf 126675) (lf 126675)) (node (lf 33353327) (lf 16239850215460) (lf 33353327) (lf 33353327))) (node (node (lf 54345359) (lf 17482160576547) (lf 54345359) (lf 54345359)) (node (lf 8740166173) (lf 17063668109342) (lf 8740166173) (lf 8740166173)) (node (lf 48719) (lf 29980442686) (lf 48719) (lf 48719)) (node (lf 214327) (lf 8317827504185380) (lf 214327) (lf 214327))) (node (node (lf 15481371) (lf 27400362000) (lf 15481371) (lf 15481371)) (node (lf 8106588688450694) (lf 27400372264) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 16267921993) (lf 8386818101245960) (lf 16267921993) (lf 16267921993)) (lf 207213)) (node (node (lf 14103628297) (lf 14588952203288) (lf 14103628297) (lf 14103628297)) (node (lf 32132404879) (lf 7190418176373814) (lf 32132404879) (lf 32132404879)) (node (lf 121553) (lf 7331287467587596) (lf 121553) (lf 121553)) (lf 14044985595928))) (node (node (node (lf 9804456457) (lf 14044993460278) (lf 9804456457) (lf 9804456457)) (node (lf 17068599) (lf 34124355612) (lf 17068599) (lf 17068599)) (node (lf 31765065) (lf 7895344989902920) (lf 31765065) (lf 31765065)) (node (lf 199939) (lf 13080633310258) (lf 199939) (lf 199939))) (node (node (lf 76309) (lf 17484863044704) (lf 76309) (lf 76309)) (node (lf 34275686071) (lf 7893827524258846) (lf 34275686071) (lf 34275686071)) (node (lf 54887) (lf 6694669693491208) (lf 54887) (lf 54887)) (node (lf 209221) (lf 6909079025907754) (lf 209221) (lf 209221))) (node (node (lf 81439) (lf 14043757704208) (lf 81439) (lf 81439)) (node (lf 31327621769) (lf 17482429013032) (lf 31327621769) (lf 31327621769)) (node (lf 29152811) (lf 5780426305054732) (lf 29152811) (lf 29152811)) (lf 210303)) (node (node (lf 14641547789) (lf 7049401782529048) (lf 14641547789) (lf 14641547789)) (node (lf 13040390673) (lf 8739492632498230) (lf 13040390673) (lf 13040390673)) (node (lf 126583) (lf 16239308625934) (lf 126583) (lf 126583)) (lf 26221245468)))) (node (node (node (node (lf 83589) (lf 21223196190) (lf 83589) (lf 83589)) (node (lf 15494707) (lf 7472851201331224) (lf 15494707) (lf 15494707)) (node (lf 109141) (lf 15418152484922) (lf 109141) (lf 109141)) (node (lf 17144231350488) (lf 16376749153300) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 53302923) (lf 17067437518906) (lf 53302923) (lf 53302923)) (node (lf 95803) (lf 30089969692) (lf 95803) (lf 95803)) (node (lf 63051) (lf 8951426721556558) (lf 63051) (lf 63051)) (node (lf 218393) (lf 16799269709932) (lf 218393) (lf 218393))) (node (node (lf 14433815) (lf 26862434320) (lf 14433815) (lf 14433815)) (node (lf 11428729413) (lf 7895339352758302) (lf 11428729413) (lf 11428729413)) (node (lf 27576901) (lf 21510516744) (lf 27576901) (lf 27576901)) (node (lf 217429) (lf 13494536666168) (lf 217429) (lf 217429))) (node (node (lf 84643) (lf 17482160576528) (lf 84643) (lf 84643)) (node (lf 5984586550283113540) (lf 27400372268) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 121549) (lf 16789063919628) (lf 121549) (lf 121549)) (lf 42762256))) (node (node (node (lf 9705989) (lf 17480961031198) (lf 9705989) (lf 9705989)) (node (lf 30696997) (lf 8953893374980120) (lf 30696997) (lf 30696997)) (node (lf 45591) (lf 7895892866672698) (lf 45591) (lf 45591)) (node (lf 65922747) (lf 8597925945964564) (lf 65922747) (lf 65922747))) (node (node (lf 10607664651) (lf 34142485568) (lf 10607664651) (lf 10607664651)) (node (lf 8809175004828826) (lf 17070110579740) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 25475661) (lf 11288806443020) (lf 25475661) (lf 25475661)) (node (lf 202023) (lf 15964957601828) (lf 202023) (lf 202023))) (node (node (lf 9857679021582344) (lf 24979722256) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8036082504795268) (lf 27400362024) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 29150759) (lf 6626912288924680) (lf 29150759) (lf 29150759)) (node (lf 218465) (lf 8390123615475772) (lf 218465) (lf 218465))) (node (node (lf 48057991) (lf 14588952197144) (lf 48057991) (lf 48057991)) (node (lf 8318657665534092) (lf 14596199980076) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 122575) (lf 8385581687526412) (lf 122575) (lf 122575)) (lf 34124367376))) (node (node (node (lf 10231303) (lf 27431573548) (lf 10231303) (lf 10231303)) (node (lf 8470687271) (lf 30089957404) (lf 8470687271) (lf 8470687271)) (node (lf 126663) (lf 17482160576576) (lf 126663) (lf 126663)) (node (lf 17557085609182) (lf 22322114598) (lf 17557085609182) (lf 17557085609182))) (node (node (lf 10876100105) (lf 14596229081166) (lf 10876100105) (lf 10876100105)) (node (lf 8740697655) (lf 13765120645150) (lf 8740697655) (lf 8740697655)) (node (lf 114383) (lf 29973573668) (lf 114383) (lf 114383)) (node (lf 219451) (lf 6626366559638566) (lf 219451) (lf 219451))) (node (node (lf 49102491) (lf 33317476368) (lf 49102491) (lf 49102491)) (node (lf 14112034313) (lf 33317486632) (lf 14112034313) (lf 14112034313)) (node (lf 12673603213496360) (lf 8177086256685064) (lf 12673603213496360) (lf 12673603213496360)) (lf 209263)) (node (node (lf 10492234942923786) (lf 12527360038936) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 8389164252630158) (lf 8738530559816758) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64349875) (lf 7331424906542092) (lf 64349875) (lf 64349875)) (lf 15415080173592))) (node (node (node (lf 4758337233296296964) (lf 15417633194038) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8739122729) (lf 14043220831260) (lf 8739122729) (lf 8739122729)) (node (lf 56994505) (lf 8951013599386696) (lf 56994505) (lf 56994505)) (node (lf 209815) (lf 26348652600) (lf 209815) (lf 209815))) (node (node (lf 22297109) (lf 20412641296) (lf 22297109) (lf 22297109)) (node (lf 50163359) (lf 7190414955148318) (lf 50163359) (lf 50163359)) (node (lf 124645) (lf 8313150821636104) (lf 124645) (lf 124645)) (node (lf 214345) (lf 8386822664648746) (lf 214345) (lf 214345))) (node (node (lf 10069198377856014) (lf 17479744648208) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 8177644761352328) (lf 17484844941352) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62248619) (lf 6624851241478156) (lf 62248619) (lf 62248619)) (lf 201089)) (node (node (lf 97963) (lf 8738251655375896) (lf 97963) (lf 97963)) (node (lf 54894285) (lf 7895342573983798) (lf 54894285) (lf 54894285)) (node (lf 65400563) (lf 11701384664078) (lf 65400563) (lf 65400563)) (lf 26894700572)))) (node (node (node (node (lf 83591) (lf 13770109259806) (lf 83591) (lf 83591)) (node (lf 16655125669538) (lf 7473126079240216) (lf 16655125669538) (lf 16655125669538)) (node (lf 6128983214411523092) (lf 7472855764734010) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33484820696) (lf 6625951826855956) (lf 33484820696) (lf 33484820696))) (node (node (lf 6047408653) (lf 26886312000) (lf 6047408653) (lf 6047408653)) (node (lf 5660817894048289818) (lf 14183076237340) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 113363) (lf 8741145926484052) (lf 113363) (lf 113363)) (node (lf 215325) (lf 6626366291203108) (lf 215325) (lf 215325))) (node (node (lf 48050839) (lf 30089951248) (lf 48050839) (lf 48050839)) (node (lf 11428727301) (lf 8739901728136222) (lf 11428727301) (lf 11428727301)) (node (lf 62247653) (lf 16239307053064) (lf 62247653) (lf 62247653)) (node (lf 214359) (lf 16248963387448) (lf 214359) (lf 214359))) (node (node (lf 84517) (lf 15421642156048) (lf 84517) (lf 84517)) (node (lf 28105348749) (lf 33317486636) (lf 28105348749) (lf 28105348749)) (node (lf 17074802255) (lf 6696319497816076) (lf 17074802255) (lf 17074802255)) (lf 27431573520))) (node (node (node (lf 39129733) (lf 51150888) (lf 39129733) (lf 39129733)) (node (lf 30702137) (lf 13765120637980) (lf 30702137) (lf 30702137)) (node (lf 60951) (lf 8952248670928954) (lf 60951) (lf 60951)) (node (lf 64338621) (lf 11704364717092) (lf 64338621) (lf 64338621))) (node (node (lf 10611334663) (lf 15420057501768) (lf 10611334663) (lf 10611334663)) (node (lf 17070651) (lf 17483234322460) (lf 17070651) (lf 17070651)) (node (lf 24418845) (lf 13487829714956) (lf 24418845) (lf 24418845)) (node (lf 212269) (lf 6697971986495524) (lf 212269) (lf 212269))) (node (node (lf 14864921996436) (lf 27669319696) (lf 14864921996436) (lf 14864921996436)) (node (lf 20746823) (lf 33317476392) (lf 20746823) (lf 20746823)) (node (lf 61198023) (lf 14311925772296) (lf 61198023) (lf 61198023)) (lf 207203)) (node (node (lf 7661178405) (lf 6414433812757528) (lf 7661178405) (lf 7661178405)) (node (lf 14919441935) (lf 15421642156076) (lf 14919441935) (lf 14919441935)) (node (lf 62773993) (lf 13487825776652) (lf 62773993) (lf 62773993)) (lf 13421544225816))) (node (node (node (lf 39657095) (lf 30115938348) (lf 39657095) (lf 39657095)) (node (lf 5588619561984085014) (lf 24979724316) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 111193) (lf 17482429013056) (lf 111193) (lf 111193)) (node (lf 8989227831901374) (lf 22858985514) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 18702439554060) (lf 15421659725908) (lf 18702439554060) (lf 18702439554060)) (node (lf 17062723127) (lf 15414394378270) (lf 17062723127) (lf 17062723127)) (node (lf 25473617) (lf 29980392504) (lf 25473617) (lf 25473617)) (node (lf 213313) (lf 8175715893671974) (lf 213313) (lf 213313))) (node (node (lf 8194897429) (lf 13768341875728) (lf 8194897429) (lf 8194897429)) (node (lf 14114132489) (lf 15420031537192) (lf 14114132489) (lf 14114132489)) (node (lf 61198025) (lf 8389841758244872) (lf 61198025) (lf 61198025)) (lf 213369)) (node (node (lf 8199099941) (lf 14039194294296) (lf 8199099941) (lf 8199099941)) (node (lf 13040393805) (lf 14592978747446) (lf 13040393805) (lf 13040393805)) (node (lf 31779413) (lf 8388193027661836) (lf 31779413) (lf 31779413)) (lf 17480959458328))) (node (node (node (lf 26879528068) (lf 17479217511478) (lf 26879528068) (lf 26879528068)) (node (lf 16255315497) (lf 17066889341980) (lf 16255315497) (lf 16255315497)) (node (lf 65389273) (lf 8952250549977160) (lf 65389273) (lf 65389273)) (node (lf 197903) (lf 13081975487548) (lf 197903) (lf 197903))) (node (node (lf 14588969297028) (lf 13764315328528) (lf 14588969297028) (lf 14588969297028)) (node (lf 17480431529118) (lf 8949633572697118) (lf 17480431529118) (lf 17480431529118)) (node (lf 124647) (lf 11015016163336) (lf 124647) (lf 124647)) (node (lf 212301) (lf 13080607617074) (lf 212301) (lf 212301))) (node (node (lf 7824008820894862) (lf 28476211216) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 20748875) (lf 14180660309036) (lf 20748875) (lf 20748875)) (node (lf 61707947) (lf 8384069859026956) (lf 61707947) (lf 61707947)) (lf 42743824)) (node (node (lf 85647) (lf 7190414149841944) (lf 85647) (lf 85647)) (node (lf 30253882057) (lf 8739904949361718) (lf 30253882057) (lf 30253882057)) (node (lf 66973427) (lf 7331287736023054) (lf 66973427) (lf 66973427)) (lf 28496930844)))) (node (node (node (node (lf 99979) (lf 14594742986782) (lf 99979) (lf 99979)) (node (lf 16020019) (lf 7473263518194712) (lf 16020019) (lf 16020019)) (node (lf 32939281045) (lf 7262024408537146) (lf 32939281045) (lf 32939281045)) (node (lf 32302651) (lf 6626913899537428) (lf 32302651) (lf 32302651))) (node (node (lf 10346576397) (lf 27700010048) (lf 10346576397) (lf 10346576397)) (node (lf 25416263339) (lf 17481623703580) (lf 25416263339) (lf 25416263339)) (node (lf 108235) (lf 9639002118152) (lf 108235) (lf 108235)) (node (lf 210207) (lf 8385584908751908) (lf 210207) (lf 210207))) (node (node (lf 48049799) (lf 21223193616) (lf 48049799) (lf 48049799)) (node (lf 5840189336935760900) (lf 8951420279105566) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64346853) (lf 7329637663262728) (lf 64346853) (lf 64346853)) (node (lf 215387) (lf 8316593774820412) (lf 215387) (lf 215387))) (node (node (lf 5263725831013024772) (lf 17484844941328) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 28105345677) (lf 15420031537196) (lf 28105345677) (lf 28105345677)) (node (lf 25168269069390) (lf 8385169370662924) (lf 25168269069390) (lf 25168269069390)) (lf 30107549712))) (node (node (node (lf 43326085) (lf 34142485544) (lf 43326085) (lf 43326085)) (node (lf 16009749) (lf 17063668104220) (lf 16009749) (lf 16009749)) (node (lf 111303) (lf 14595394670656) (lf 111303) (lf 111303)) (node (lf 33616410812) (lf 13078754262052) (lf 33616410812) (lf 33616410812))) (node (node (lf 27824823947) (lf 14595952257100) (lf 27824823947) (lf 27824823947)) (node (lf 16021021) (lf 21217955870) (lf 16021021) (lf 16021021)) (node (lf 58043085) (lf 29973626916) (lf 58043085) (lf 58043085)) (node (lf 219445) (lf 8316453114640420) (lf 219445) (lf 219445))) (node (node (lf 79387) (lf 24441804816) (lf 79387) (lf 79387)) (node (lf 52792967) (lf 24981304360) (lf 52792967) (lf 52792967)) (node (lf 60657319) (lf 6697968228399112) (lf 60657319) (lf 60657319)) (lf 209257)) (node (node (lf 14107824679) (lf 20412649496) (lf 14107824679) (lf 14107824679)) (node (lf 6020685853485732878) (lf 17484844941356) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 122601) (lf 16374054809612) (lf 122601) (lf 122601)) (lf 13425302336536))) (node (node (node (lf 3359904263) (lf 26220199990) (lf 3359904263) (lf 3359904263)) (node (lf 16930540709014) (lf 27669321756) (lf 16930540709014) (lf 16930540709014)) (node (lf 23374361) (lf 17072526508096) (lf 23374361) (lf 23374361)) (node (lf 31769153) (lf 16240655521834) (lf 31769153) (lf 31769153))) (node (node (lf 40708755) (lf 17483252431956) (lf 40708755) (lf 40708755)) (node (lf 17062196767) (lf 12528167971870) (lf 17062196767) (lf 17062196767)) (node (lf 15491736383696) (lf 5779876012365832) (lf 15491736383696) (lf 15491736383696)) (node (lf 220481) (lf 13491852308522) (lf 220481) (lf 220481))) (node (node (lf 9998691925767188) (lf 17066889341968) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 5912387943877871624) (lf 15420568410152) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 17073763371208) (lf 9776970865676) (lf 17073763371208) (lf 17073763371208)) (lf 221561)) (node (node (lf 14645746219) (lf 17062862805016) (lf 14645746219) (lf 14645746219)) (node (lf 13040393745) (lf 7191380249055286) (lf 13040393745) (lf 13040393745)) (node (lf 65399509) (lf 6624851509913614) (lf 65399509) (lf 65399509)) (lf 51140636))) (node (node (node (lf 11279883) (lf 13770116599866) (lf 11279883) (lf 11279883)) (node (lf 31752761) (lf 14593515615260) (lf 31752761) (lf 31752761)) (node (lf 65385113) (lf 8951014136257612) (lf 65385113) (lf 65385113)) (node (lf 213265) (lf 16243339876414) (lf 213265) (lf 213265))) (node (node (lf 28494080644) (lf 17062862794768) (lf 28494080644) (lf 28494080644)) (node (lf 21998972991544) (lf 14589757521950) (lf 21998972991544) (lf 21998972991544)) (node (lf 120483) (lf 6624850704607240) (lf 120483) (lf 120483)) (node (lf 213327) (lf 8597929972496434) (lf 213327) (lf 213327))) (node (node (lf 30107057304) (lf 14045636759568) (lf 30107057304) (lf 30107057304)) (node (lf 61710027) (lf 24981304364) (lf 61710027) (lf 61710027)) (node (lf 14656248365) (lf 21511565324) (lf 14656248365) (lf 14656248365)) (lf 26213891088)) (node (node (lf 122511) (lf 8949632767390744) (lf 122511) (lf 122511)) (node (lf 15421268400328) (lf 8951423500331062) (lf 15421268400328) (lf 15421268400328)) (node (lf 64868023) (lf 11291507836948) (lf 64868023) (lf 64868023)) (lf 33328787484))))) (node (node (node (node (node (lf 69253) (lf 21918930974) (lf 69253) (lf 69253)) (node (lf 62750375) (lf 17475181248536) (lf 62750375) (lf 62750375)) (node (lf 108227) (lf 14043757707322) (lf 108227) (lf 108227)) (node (lf 16271069753) (lf 12940775290900) (lf 16271069753) (lf 16271069753))) (node (node (lf 40705675) (lf 14594750326842) (lf 40705675) (lf 40705675)) (node (lf 16257413673) (lf 27400372252) (lf 16257413673) (lf 16257413673)) (node (lf 47643) (lf 8952251086848076) (lf 47643) (lf 47643)) (node (lf 213273) (lf 16245755795536) (lf 213273) (lf 213273))) (node (node (lf 14430743) (lf 24441796624) (lf 14430743) (lf 14430743)) (node (lf 102083) (lf 8739489411272734) (lf 102083) (lf 102083)) (node (lf 117349) (lf 8384069322156040) (lf 117349) (lf 117349)) (node (lf 211285) (lf 15968178829368) (lf 211285) (lf 211285))) (node (node (lf 20003) (lf 14183613110288) (lf 20003) (lf 20003)) (node (lf 10891856397) (lf 17067426214956) (lf 10891856397) (lf 10891856397)) (node (lf 62248653) (lf 15964430192652) (lf 62248653) (lf 62248653)) (lf 25007256592))) (node (node (node (lf 3412485) (lf 17063668123166) (lf 3412485) (lf 3412485)) (node (lf 16016917) (lf 8951419473799192) (lf 16016917) (lf 16016917)) (node (lf 48729) (lf 7473268081597498) (lf 48729) (lf 48729)) (node (lf 66975475) (lf 14313536385044) (lf 66975475) (lf 66975475))) (node (node (lf 53549706) (lf 33328787520) (lf 53549706) (lf 53549706)) (node (lf 25684694683) (lf 17482160576540) (lf 25684694683) (lf 25684694683)) (node (lf 8811378329097370) (lf 14519710525452) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 220447) (lf 12941289091108) (lf 220447) (lf 220447))) (node (node (lf 9857679021583380) (lf 17063668104208) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 28642216581) (lf 24979724328) (lf 28642216581) (lf 28642216581)) (node (lf 60132005) (lf 11700579357704) (lf 60132005) (lf 60132005)) (node (lf 213345) (lf 8388199470112828) (lf 213345) (lf 213345))) (node (node (lf 10351220159693830) (lf 13764315330584) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 8318658068976836) (lf 15420568410156) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 122599) (lf 6696731814679564) (lf 122599) (lf 122599)) (lf 33337176080))) (node (node (node (lf 6907426824589445) (lf 17596460) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 10844766128850964) (lf 16797724) (lf 10844766128850964) (lf 10844766128850964)) (node (lf 108183) (lf 14595931543616) (lf 108183) (lf 108183)) (node (lf 33349183) (lf 16377289169956) (lf 33349183) (lf 33349183))) (node (node (lf 14177456166022) (lf 17482170301516) (lf 14177456166022) (lf 14177456166022)) (node (lf 16013853) (lf 17475986542622) (lf 16013853) (lf 16013853)) (node (lf 65119) (lf 31730778220) (lf 65119) (lf 65119)) (node (lf 219447) (lf 8319476771639332) (lf 219447) (lf 219447))) (node (node (lf 15482395) (lf 27669321744) (lf 15482395) (lf 15482395)) (node (lf 102985) (lf 27669332008) (lf 102985) (lf 102985)) (node (lf 14119375401) (lf 7331424369671176) (lf 14119375401) (lf 14119375401)) (lf 197999)) (node (node (lf 14107824649) (lf 15413589069848) (lf 14107824649) (lf 14107824649)) (node (lf 8389164252632262) (lf 7260786921075766) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 119505) (lf 8175712404011020) (lf 119505) (lf 119505)) (lf 14182424550424))) (node (node (node (lf 9808650761) (lf 14182432414774) (lf 9808650761) (lf 9808650761)) (node (lf 14970409) (lf 12806265531420) (lf 14970409) (lf 14970409)) (node (lf 23368217) (lf 8739769926326344) (lf 23368217) (lf 23368217)) (node (lf 203659) (lf 16241729263666) (lf 203659) (lf 203659))) (node (node (lf 7614997) (lf 17488075881592) (lf 7614997) (lf 7614997)) (node (lf 50165407) (lf 8738252460682270) (lf 50165407) (lf 50165407)) (node (lf 6381115388755739682) (lf 6905775927597064) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 209223) (lf 7331291494119466) (lf 209223) (lf 209223))) (node (node (lf 10069194215795726) (lf 14593515615248) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8177645701663940) (lf 15421642156072) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62773995) (lf 5991532539160588) (lf 62773995) (lf 62773995)) (lf 211867)) (node (node (lf 14645746189) (lf 7190139271932952) (lf 14645746189) (lf 14645746189)) (node (lf 11827525788405776) (lf 8950598866604086) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 33354359) (lf 6625951021549582) (lf 33354359) (lf 33354359)) (lf 42762268)))) (node (node (node (node (lf 99973) (lf 21918941214) (lf 99973) (lf 99973)) (node (lf 25146779283) (lf 7895063669542936) (lf 25146779283) (lf 25146779283)) (node (lf 15725791765) (lf 17067426218042) (lf 15725791765) (lf 15725791765)) (node (lf 33484826856) (lf 16789066016788) (lf 33484826856) (lf 33484826856))) (node (node (lf 72205) (lf 17068651507770) (lf 72205) (lf 72205)) (node (lf 16525326907) (lf 33317486620) (lf 16525326907) (lf 16525326907)) (node (lf 38427) (lf 8741145121177678) (lf 38427) (lf 38427)) (node (lf 220441) (lf 11429459545124) (lf 220441) (lf 220441))) (node (node (lf 40185491) (lf 27400353808) (lf 40185491) (lf 40185491)) (node (lf 13576213061) (lf 8739764289181726) (lf 13576213061) (lf 13576213061)) (node (lf 27576869) (lf 12940772145160) (lf 27576869) (lf 27576869)) (node (lf 218453) (lf 14319173532728) (lf 218453) (lf 218453))) (node (node (lf 85667) (lf 14596199980048) (lf 85667) (lf 85667)) (node (lf 5984022775292528652) (lf 27669332012) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62245581) (lf 5992632050796556) (lf 62245581) (lf 62245581)) (lf 17596432))) (node (node (node (lf 18094597) (lf 42752040) (lf 18094597) (lf 18094597)) (node (lf 30696981) (lf 21216902172) (lf 30696981) (lf 30696981)) (node (lf 42567) (lf 8740317803096122) (lf 42567) (lf 42567)) (node (lf 65918651) (lf 8317825356701716) (lf 65918651) (lf 65918651))) (node (node (lf 10607664647) (lf 14045667956808) (lf 10607664647) (lf 10607664647)) (node (lf 8809037429298330) (lf 17482429013020) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 25475613) (lf 12938073896972) (lf 25475613) (lf 25475613)) (node (lf 208167) (lf 16239836557348) (lf 208167) (lf 208167))) (node (node (lf 29165431433) (lf 16797712) (lf 29165431433) (lf 29165431433)) (node (lf 8036632260609156) (lf 27669321768) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27037223) (lf 7330599735944200) (lf 27037223) (lf 27037223)) (lf 220075)) (node (node (lf 60649127) (lf 15413589063704) (lf 60649127) (lf 60649127)) (node (lf 8318658068973708) (lf 15420836846636) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 66969323) (lf 12250872046604) (lf 66969323) (lf 66969323)) (lf 34142485520))) (node (node (node (lf 18632199) (lf 28496930860) (lf 18632199) (lf 18632199)) (node (lf 8470160935) (lf 33317474332) (lf 8470160935) (lf 8470160935)) (node (lf 102039) (lf 14596199980096) (lf 102039) (lf 102039)) (node (lf 17557085600958) (lf 15965240741926) (lf 17557085600958) (lf 17557085600958))) (node (node (lf 10876099081) (lf 15420862808142) (lf 10876099081) (lf 10876099081)) (node (lf 8740697631) (lf 14039999600670) (lf 8740697631) (lf 8740697631)) (node (lf 130783) (lf 29977243698) (lf 130783) (lf 130783)) (node (lf 220475) (lf 12941557526566) (lf 220475) (lf 220475))) (node (node (lf 49100435) (lf 34124355600) (lf 49100435) (lf 49100435)) (node (lf 14114132549) (lf 34124365864) (lf 14114132549) (lf 14114132549)) (node (lf 12674634408824872) (lf 8317823746088968) (lf 12674634408824872) (lf 12674634408824872)) (lf 218023)) (node (node (lf 49108619) (lf 12802238994456) (lf 49108619) (lf 49108619)) (node (lf 8389164117101710) (lf 8949636793922614) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 64874163) (lf 8316587332369420) (lf 64874163) (lf 64874163)) (lf 15419375140888))) (node (node (node (lf 27017941639) (lf 15419383005238) (lf 27017941639) (lf 27017941639)) (node (lf 8739122713) (lf 14180660309020) (lf 8739122713) (lf 8739122713)) (node (lf 65385173) (lf 8740319682144328) (lf 65385173) (lf 65385173)) (node (lf 222127) (lf 31180509240) (lf 222127) (lf 222127))) (node (node (lf 28628560531) (lf 12527360028688) (lf 28628560531) (lf 28628560531)) (node (lf 66944695) (lf 7471889933956126) (lf 66944695) (lf 66944695)) (node (lf 117443) (lf 8383519566338056) (lf 117443) (lf 117443)) (node (lf 216393) (lf 8316591358901290) (lf 216393) (lf 216393))) (node (node (lf 5155429569463331854) (lf 26862452752) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8177645701663880) (lf 17488066179112) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65920747) (lf 6695219986180108) (lf 65920747) (lf 65920747)) (lf 205185)) (node (node (lf 87695) (lf 8949357889481752) (lf 87695) (lf 87695)) (node (lf 30253883081) (lf 8739767510407222) (lf 30253883081) (lf 30253883081)) (node (lf 66974455) (lf 6626363338413070) (lf 66974455) (lf 66974455)) (lf 27423184924)))) (node (node (node (node (lf 99975) (lf 14044987168798) (lf 99975) (lf 99975)) (node (lf 16654588003474) (lf 7895338547451928) (lf 16654588003474) (lf 16654588003474)) (node (lf 6128982939130169364) (lf 7895068232945722) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 33484296408) (lf 8596276678510612) (lf 33484296408) (lf 33484296408))) (node (node (lf 10342375949) (lf 26894700608) (lf 10342375949) (lf 10342375949)) (node (lf 25685227187) (lf 14595394670620) (lf 25685227187) (lf 25685227187)) (node (lf 113355) (lf 8952252160589908) (lf 113355) (lf 113355)) (node (lf 217373) (lf 6696735035905060) (lf 217373) (lf 217373))) (node (node (lf 41758355) (lf 33317468176) (lf 41758355) (lf 41758355)) (node (lf 5840189336936548930) (lf 8951007962242078) (lf 5840189336936548930) (lf 5840189336936548930)) (node (lf 64344805) (lf 16789062871048) (lf 64344805) (lf 64344805)) (node (lf 221527) (lf 16386939738168) (lf 221527) (lf 221527))) (node (node (lf 11817509) (lf 17070915889168) (lf 11817509) (lf 11817509)) (node (lf 31863445189) (lf 34124365868) (lf 31863445189) (lf 31863445189)) (node (lf 25168269071462) (lf 7329638200133644) (lf 25168269071462) (lf 25168269071462)) (lf 27700010000))) (node (node (node (lf 43324037) (lf 26894700584) (lf 43324037) (lf 43324037)) (node (lf 14961173) (lf 14039999593500) (lf 14961173) (lf 14961173)) (node (lf 6165082517612825622) (lf 8953897938382906) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33618516188) (lf 12254120535076) (lf 33618516188) (lf 33618516188))) (node (node (lf 9501844199707654) (lf 17069324955720) (lf 9501844199707654) (lf 9501844199707654)) (node (lf 8740173357) (lf 17072526508060) (lf 8740173357) (lf 8740173357)) (node (lf 59095765) (lf 16236615345676) (lf 59095765) (lf 59095765)) (node (lf 211253) (lf 6909078220601380) (lf 211253) (lf 211253))) (node (node (lf 14863981684872) (lf 28476198928) (lf 14863981684872) (lf 14863981684872)) (node (lf 5876288089845695494) (lf 34124355624) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 61197991) (lf 15961199505416) (lf 61197991) (lf 61197991)) (lf 209251)) (node (node (lf 5513169417) (lf 7892177451498520) (lf 5513169417) (lf 5513169417)) (node (lf 14918915599) (lf 17070915889196) (lf 14918915599) (lf 14918915599)) (node (lf 62773969) (lf 14312462643212) (lf 62773969) (lf 62773969)) (lf 21917358104))) (node (node (node (lf 52240007) (lf 33337176108) (lf 52240007) (lf 52240007)) (node (lf 33199842983) (lf 16799772) (lf 33199842983) (lf 33199842983)) (node (lf 25473621) (lf 15421642156096) (lf 25473621) (lf 25473621)) (node (lf 33354337) (lf 12942120613930) (lf 33354337) (lf 33354337))) (node (node (lf 18702439554056) (lf 15421668114516) (lf 18702439554056) (lf 18702439554056)) (node (lf 17062723103) (lf 17063668111390) (lf 17062723103) (lf 17062723103)) (node (lf 12391577405141072) (lf 13081955302460) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 215361) (lf 8316453383075878) (lf 215361) (lf 215361))) (node (node (lf 8194894349) (lf 14043220831248) (lf 8194894349) (lf 8194894349)) (node (lf 5912387943877872708) (lf 17069305270312) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 65393381) (lf 11014211902476) (lf 65393381) (lf 65393381)) (lf 214393)) (node (node (lf 6051088909) (lf 14176633772056) (lf 6051088909) (lf 6051088909)) (node (lf 10892384785) (lf 15417615614006) (lf 10892384785) (lf 10892384785)) (node (lf 65399539) (lf 8319473550413836) (lf 65399539) (lf 65399539)) (lf 21918923804))) (node (node (node (lf 26883461766) (lf 17480967322678) (lf 26883461766) (lf 26883461766)) (node (lf 16255315481) (lf 17479207775260) (lf 16255315481) (lf 16255315481)) (node (lf 59093657) (lf 8953899817431112) (lf 59093657) (lf 59093657)) (node (lf 206095) (lf 14318926078012) (lf 206095) (lf 206095))) (node (node (lf 28494080658) (lf 14039194284048) (lf 28494080658) (lf 28494080658)) (node (lf 17071677) (lf 13765120655390) (lf 17071677) (lf 17071677)) (node (lf 118467) (lf 5780425768183816) (lf 118467) (lf 118467)) (node (lf 216397) (lf 16241715605554) (lf 216397) (lf 216397))) (node (node (lf 7824008685366414) (lf 30089969680) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 54368971) (lf 15417615608876) (lf 54368971) (lf 54368971)) (node (lf 8812479994762410) (lf 11291505739788) (lf 8812479994762410) (lf 8812479994762410)) (lf 17578000)) (node (node (lf 122535) (lf 7471889128649752) (lf 122535) (lf 122535)) (node (lf 54893257) (lf 8951011183467574) (lf 54893257) (lf 54893257)) (node (lf 64874167) (lf 8175712672446478) (lf 64874167) (lf 64874167)) (lf 28505319452)))) (node (node (node (node (lf 83603) (lf 15415081746462) (lf 83603) (lf 83603)) (node (lf 14968357) (lf 8739900922829848) (lf 14968357) (lf 14968357)) (node (lf 8600134121530564) (lf 7473130642643002) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 130811) (lf 8315763772384276) (lf 130811) (lf 130811))) (node (node (lf 4830534739116168196) (lf 28496930880) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 25416263323) (lf 14183613110300) (lf 25416263323) (lf 25416263323)) (node (lf 128723) (lf 18275397640) (lf 128723) (lf 128723)) (node (lf 213279) (lf 12254093272100) (lf 213279) (lf 213279))) (node (node (lf 78361) (lf 13765120637968) (lf 78361) (lf 78361)) (node (lf 28642218693) (lf 8741138678726686) (lf 28642218693) (lf 28642218693)) (node (lf 62245573) (lf 8385168833792008) (lf 62245573) (lf 62245573)) (node (lf 218459) (lf 7331843665856572) (lf 218459) (lf 218459))) (node (node (lf 43336836) (lf 17488066179088) (lf 43336836) (lf 43336836)) (node (lf 29717011085) (lf 17069305270316) (lf 29717011085) (lf 29717011085)) (node (lf 66969323) (lf 11426238319628) (lf 66969323) (lf 66969323)) (lf 30115938320))) (node (node (node (lf 51714693) (lf 24470383660) (lf 51714693) (lf 51714693)) (node (lf 30702117) (lf 17475986537500) (lf 30702117) (lf 30702117)) (node (lf 126681) (lf 15420031537216) (lf 126681) (lf 126681)) (node (lf 32811104444) (lf 13491071125540) (lf 32811104444) (lf 32811104444))) (node (node (lf 54337163) (lf 14595960645708) (lf 54337163) (lf 54337163)) (node (lf 8202770973) (lf 21223198750) (lf 8202770973) (lf 8202770973)) (node (lf 113365) (lf 28364587050) (lf 113365) (lf 113365)) (node (lf 220469) (lf 8386821859342372) (lf 220469) (lf 220469))) (node (node (lf 8141339) (lf 24979724304) (lf 8141339) (lf 8141339)) (node (lf 60661447) (lf 14043757704232) (lf 60661447) (lf 60661447)) (node (lf 8671741968485542) (lf 7331286930716680) (lf 8671741968485542) (lf 8671741968485542)) (lf 199021)) (node (node (lf 14103629321) (lf 12527360036888) (lf 14103629321) (lf 14103629321)) (node (lf 6020685853485730830) (lf 17488066179116) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 122577) (lf 16786373242892) (lf 122577) (lf 122577)) (lf 21917368344))) (node (node (node (lf 3359904261) (lf 13768365740086) (lf 3359904261) (lf 3359904261)) (node (lf 16929599868054) (lf 28476200988) (lf 16929599868054) (lf 16929599868054)) (node (lf 25473609) (lf 17484844941376) (lf 25473609) (lf 25473609)) (node (lf 51571114048) (lf 16790411339818) (lf 51571114048) (lf 51571114048))) (node (node (lf 47000211) (lf 17072537792608) (lf 47000211) (lf 47000211)) (node (lf 17062194719) (lf 7049402587835422) (lf 17062194719) (lf 17062194719)) (node (lf 15491736383648) (lf 5990982246471688) (lf 15491736383648) (lf 15491736383648)) (node (lf 222127) (lf 15965762908202) (lf 222127) (lf 222127))) (node (node (lf 9998691925767180) (lf 17479207775248) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 31327621829) (lf 17482160576552) (lf 31327621829) (lf 31327621829)) (node (lf 29153899) (lf 6624438924614668) (lf 29153899) (lf 29153899)) (lf 199555)) (node (node (lf 14641550861) (lf 17475181238296) (lf 14641550861) (lf 14641550861)) (node (lf 13040392777) (lf 7261748993757238) (lf 13040392777) (lf 13040392777)) (node (lf 33484557013) (lf 6695220254615566) (lf 33484557013) (lf 33484557013)) (lf 24470383644))) (node (node (node (lf 37558923) (lf 14043780519994) (lf 37558923) (lf 37558923)) (node (lf 14963225) (lf 15418152481820) (lf 14963225) (lf 14963225)) (node (lf 48733) (lf 7895895282591820) (lf 48733) (lf 48733)) (node (lf 215313) (lf 16793095694398) (lf 215313) (lf 215313))) (node (node (lf 77335) (lf 17475181228048) (lf 77335) (lf 77335)) (node (lf 99907) (lf 17063668121630) (lf 99907) (lf 99907)) (node (lf 124611) (lf 6695219449309192) (lf 124611) (lf 124611)) (node (lf 215375) (lf 8601228507404338) (lf 215375) (lf 215375))) (node (node (lf 58802846) (lf 14595394670608) (lf 58802846) (lf 58802846)) (node (lf 8247326714725514) (lf 13768878748716) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 25028547102796) (lf 12940773193740) (lf 25028547102796) (lf 25028547102796)) (lf 42749968)) (node (node (lf 50157223) (lf 13764315349016) (lf 50157223) (lf 50157223)) (node (lf 43603) (lf 8741141899952182) (lf 43603) (lf 43603)) (node (lf 8953906156129462) (lf 11428946791444) (lf 8953906156129462) (lf 8953906156129462)) (lf 33337176092))))) (node (node (node (node (node (lf 71301) (lf 26213898270) (lf 71301) (lf 71301)) (node (lf 16380781481102) (lf 7191376222523416) (lf 16380781481102) (lf 16380781481102)) (node (lf 124627) (lf 14181197185082) (lf 124627) (lf 124627)) (node (lf 31773241) (lf 13490531108884) (lf 31773241) (lf 31773241))) (node (node (lf 53288587) (lf 15418170064954) (lf 53288587) (lf 53288587)) (node (lf 16257413657) (lf 27669331996) (lf 16257413657) (lf 16257413657)) (node (lf 42571) (lf 8953900354302028) (lf 42571) (lf 42571)) (node (lf 214297) (lf 16248977021032) (lf 214297) (lf 214297))) (node (node (lf 8138259) (lf 24979716112) (lf 8138259) (lf 8138259)) (node (lf 104131) (lf 8950595645378590) (lf 104131) (lf 104131)) (node (lf 28627557) (lf 11291504691208) (lf 28627557) (lf 28627557)) (node (lf 212309) (lf 16243057784888) (lf 212309) (lf 212309))) (node (node (lf 22051) (lf 14595931543568) (lf 22051) (lf 22051)) (node (lf 14651005453) (lf 17479744648236) (lf 14651005453) (lf 14651005453)) (node (lf 121573) (lf 16239308101644) (lf 121573) (lf 121573)) (lf 26221245456))) (node (node (node (lf 18092549) (lf 17068644167710) (lf 18092549) (lf 18092549)) (node (lf 30702131) (lf 8741137873420312) (lf 30702131) (lf 30702131)) (node (lf 45639) (lf 8739905486232634) (lf 45639) (lf 45639)) (node (lf 66975467) (lf 16237689073684) (lf 66975467) (lf 66975467))) (node (node (lf 53549700) (lf 33337176128) (lf 53549700) (lf 53549700)) (node (lf 6697975103968410) (lf 14596199980060) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 113245) (lf 21511579148) (lf 113245) (lf 113245)) (node (lf 198949) (lf 13078728568868) (lf 198949) (lf 198949))) (node (node (lf 5047131659050690568) (lf 17475986537488) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8036632798268098) (lf 16799784) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 29151847) (lf 6626362533106696) (lf 29151847) (lf 29151847)) (node (lf 215393) (lf 8319479992864828) (lf 215393) (lf 215393))) (node (node (lf 5299825683971458054) (lf 14039194286104) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 7754883078391948) (lf 17069842143276) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 66969295) (lf 7330050516997132) (lf 66969295) (lf 66969295)) (lf 34124350992))) (node (node (node (lf 3936775) (lf 51150892) (lf 3936775) (lf 3936775)) (node (lf 10844766130423828) (lf 27400359964) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 126687) (lf 15420568410176) (lf 126687) (lf 126687)) (node (lf 6885977045520137278) (lf 16789606033444) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 2285640201) (lf 17482160576579) (lf 2285640201) (lf 2285640201)) (node (lf 96954) (lf 12803044300830) (lf 96954) (lf 96954)) (node (lf 48671) (lf 31733923948) (lf 48671) (lf 48671)) (node (lf 210235) (lf 8390120394250276) (lf 210235) (lf 210235))) (node (node (lf 41760403) (lf 28476200976) (lf 41760403) (lf 41760403)) (node (lf 14112034373) (lf 28476211240) (lf 14112034373) (lf 14112034373)) (node (lf 16267907625) (lf 7331836686534664) (lf 16267907625) (lf 16267907625)) (lf 203119)) (node (node (lf 87595) (lf 17062862802968) (lf 87595) (lf 87595)) (node (lf 7825252091006094) (lf 7471893155181622) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32005804240) (lf 8316449893414924) (lf 32005804240) (lf 32005804240)) (lf 14590446446616))) (node (node (node (lf 9808654857) (lf 14592999467062) (lf 9808654857) (lf 9808654857)) (node (lf 14970393) (lf 24444431388) (lf 14970393) (lf 14970393)) (node (lf 31765017) (lf 8950876160432200) (lf 31765017) (lf 31765017)) (node (lf 206083) (lf 25274906680) (lf 206083) (lf 206083))) (node (node (lf 11416121877) (lf 17488084270200) (lf 11416121877) (lf 11416121877)) (node (lf 66944699) (lf 8949358694788126) (lf 66944699) (lf 66944699)) (node (lf 118501) (lf 7327988395808776) (lf 118501) (lf 118501)) (node (lf 211273) (lf 8175716430542890) (lf 211273) (lf 211273))) (node (node (lf 10069198377858070) (lf 15418152481808) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 7614145052117128) (lf 17483234322472) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65919723) (lf 6273007517968396) (lf 65919723) (lf 65919723)) (lf 213375)) (node (node (lf 10559440846080012) (lf 7471614250740760) (lf 10559440846080012) (lf 10559440846080012)) (node (lf 28105874121) (lf 7262023871666230) (lf 28105874121) (lf 28105874121)) (node (lf 31780407) (lf 8314800894396430) (lf 31780407) (lf 31780407)) (lf 51150876)))) (node (node (node (node (lf 71303) (lf 21223997470) (lf 71303) (lf 71303)) (node (lf 32664022707) (lf 8739488605966360) (lf 32664022707) (lf 32664022707)) (node (lf 6128983214411523140) (lf 17479744651322) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 33484826840) (lf 6274108103346196) (lf 33484826840) (lf 33484826840))) (node (node (lf 10342373899) (lf 17479754382394) (lf 10342373899) (lf 10342373899)) (node (lf 16524801587) (lf 34124365852) (lf 16524801587) (lf 16524801587)) (node (lf 63003) (lf 8952251355283534) (lf 63003) (lf 63003)) (node (lf 211229) (lf 6626091413294116) (lf 211229) (lf 211229))) (node (node (lf 41759383) (lf 27669313552) (lf 41759383) (lf 41759383)) (node (lf 10353936901) (lf 8950870523287582) (lf 10353936901) (lf 10353936901)) (node (lf 28625477) (lf 14315161690120) (lf 28625477) (lf 28625477)) (node (lf 221525) (lf 16793084132408) (lf 221525) (lf 221525))) (node (node (lf 87715) (lf 17070110579728) (lf 87715) (lf 87715)) (node (lf 5984586550283113484) (lf 28476211244) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 122479) (lf 11288799365132) (lf 122479) (lf 122479)) (lf 51150864))) (node (node (node (lf 18098693) (lf 51140648) (lf 18098693) (lf 18098693)) (node (lf 16020005) (lf 21217950748) (lf 16020005) (lf 16020005)) (node (lf 42519) (lf 8951424037201978) (lf 42519) (lf 42519)) (node (lf 65923773) (lf 8601224480872468) (lf 65923773) (lf 65923773))) (node (node (lf 10611335695) (lf 14183106911304) (lf 10611335695) (lf 10611335695)) (node (lf 8809174868251802) (lf 15421642156060) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 24422989) (lf 13075512851468) (lf 24422989) (lf 24422989)) (node (lf 197931) (lf 16377276035108) (lf 197931) (lf 197931))) (node (node (lf 11015690987656) (lf 26862440464) (lf 11015690987656) (lf 11015690987656)) (node (lf 8036632797480068) (lf 28476201000) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 62771943) (lf 12937530994696) (lf 62771943) (lf 62771943)) (lf 221537)) (node (node (lf 31052353159) (lf 17062862796824) (lf 31052353159) (lf 31052353159)) (node (lf 106063) (lf 17070110579756) (lf 106063) (lf 106063)) (node (lf 66969319) (lf 12938067865612) (lf 66969319) (lf 66969319)) (lf 21917349912))) (node (node (node (lf 37556871) (lf 28505319468) (lf 37556871) (lf 37556871)) (node (lf 5588619561984091158) (lf 34124353564) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 126615) (lf 15420836846656) (lf 126615) (lf 126615)) (node (lf 17557083503806) (lf 16240118650918) (lf 17557083503806) (lf 17557083503806))) (node (node (lf 18693983049736) (lf 17070130262094) (lf 18693983049736) (lf 18693983049736)) (node (lf 17062723131) (lf 14177439078430) (lf 17062723131) (lf 17062723131)) (node (lf 114335) (lf 25254721592) (lf 114335) (lf 114335)) (node (lf 209815) (lf 16240104992806) (lf 209815) (lf 209815))) (node (node (lf 49100427) (lf 12806265531408) (lf 49100427) (lf 49100427)) (node (lf 10890807817) (lf 14045636759592) (lf 10890807817) (lf 10890807817)) (node (lf 12674634408300584) (lf 8388192490790920) (lf 12674634408300584) (lf 12674634408300584)) (lf 203659)) (node (node (lf 61699755) (lf 20417894424) (lf 61699755) (lf 61699755)) (node (lf 107089) (lf 13768341880886) (lf 107089) (lf 107089)) (node (lf 8813030826419378) (lf 8386956077071372) (lf 8813030826419378) (lf 8813030826419378)) (lf 17068642594840))) (node (node (node (lf 20437077124) (lf 17066900647990) (lf 20437077124) (lf 20437077124)) (node (lf 16257413687) (lf 14592978742300) (lf 16257413687) (lf 16257413687)) (node (lf 56994457) (lf 8951425916250184) (lf 56994457) (lf 56994457)) (node (lf 208137) (lf 31717382200) (lf 208137) (lf 208137))) (node (node (lf 28628560517) (lf 12802238984208) (lf 28628560517) (lf 28628560517)) (node (lf 34275683999) (lf 7894102402167838) (lf 34275683999) (lf 34275683999)) (node (lf 117411) (lf 6624438387743752) (lf 117411) (lf 117411)) (node (lf 221513) (lf 8317828309491754) (lf 221513) (lf 221513))) (node (node (lf 7824008820896918) (lf 27400372240) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8177645701662856) (lf 24444431404) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62772939) (lf 6906326220285964) (lf 62772939) (lf 62772939)) (lf 33337176099)) (node (node (lf 122539) (lf 12802240574488) (lf 122539) (lf 122539)) (node (lf 54894281) (lf 8950873744513078) (lf 54894281) (lf 54894281)) (node (lf 65400551) (lf 12938336301070) (lf 65400551) (lf 65400551)) (lf 27431573532)))) (node (node (node (node (lf 75403) (lf 14182426123294) (lf 75403) (lf 75403)) (node (lf 16655124874386) (lf 8739763483875352) (lf 16655124874386) (lf 16655124874386)) (node (lf 6128983214008076308) (lf 8739493169369146) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 128635) (lf 11702189970452) (lf 128635) (lf 128635))) (node (node (lf 10346570253) (lf 27423184960) (lf 10346570253) (lf 10346570253)) (node (lf 25685227179) (lf 15420031537180) (lf 25685227179) (lf 25685227179)) (node (lf 128733) (lf 8953901428043860) (lf 128733) (lf 128733)) (node (lf 218397) (lf 7330053738222628) (lf 218397) (lf 218397))) (node (node (lf 48049811) (lf 34124347408) (lf 48049811) (lf 48049811)) (node (lf 5840188786643076100) (lf 7895889108576286) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 61196997) (lf 11288262494216) (lf 61196997) (lf 61196997)) (node (lf 210267) (lf 16799258171448) (lf 210267) (lf 210267))) (node (node (lf 11815429) (lf 17483234322448) (lf 11815429) (lf 11815429)) (node (lf 31863445133) (lf 14045636759596) (lf 31863445133) (lf 31863445133)) (node (lf 25166254492750) (lf 8174063136557068) (lf 25166254492750) (lf 25166254492750)) (lf 28496930832))) (node (node (node (lf 51712645) (lf 30107549736) (lf 51712645) (lf 51712645)) (node (lf 30700069) (lf 14177439071260) (lf 30700069) (lf 30700069)) (node (lf 111315) (lf 14045636759616) (lf 111315) (lf 111315)) (node (lf 33618516156) (lf 22053679140) (lf 33618516156) (lf 33618516156))) (node (node (lf 9505142734590982) (lf 17481641819208) (lf 9505142734590982) (lf 9505142734590982)) (node (lf 8740173341) (lf 17484844941340) (lf 8740173341) (lf 8740173341)) (node (lf 59095757) (lf 29972569102) (lf 59095757) (lf 59095757)) (node (lf 212277) (lf 7331290688813092) (lf 212277) (lf 212277))) (node (node (lf 14864921996424) (lf 30089957392) (lf 14864921996424) (lf 14864921996424)) (node (lf 54366919) (lf 24444431400) (lf 54366919) (lf 54366919)) (node (lf 62770887) (lf 16236078460936) (lf 62770887) (lf 62770887)) (lf 199017)) (node (node (lf 14103629349) (lf 8736602387921944) (lf 14103629349) (lf 14103629349)) (node (lf 6020685853485732934) (lf 17483234322476) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 122605) (lf 15961736376332) (lf 122605) (lf 122605)) (lf 26212325400))) (node (node (node (lf 52252295) (lf 13425310200886) (lf 52252295) (lf 52252295)) (node (lf 13081309170838) (lf 26862442524) (lf 13081309170838) (lf 13081309170838)) (node (lf 23374409) (lf 17070915889216) (lf 23374409) (lf 23374409)) (node (lf 33354305) (lf 13491876431914) (lf 33354305) (lf 33354305))) (node (node (lf 18702439553032) (lf 17070927179860) (lf 18702439553032) (lf 18702439553032)) (node (lf 8471211551) (lf 17475986544670) (lf 8471211551) (lf 8471211551)) (node (lf 30257029793) (lf 5216926054750216) (lf 30257029793) (lf 30257029793)) (node (lf 217409) (lf 8386822127777830) (lf 217409) (lf 217409))) (node (node (lf 9996488740972556) (lf 14592978742288) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 5911824443228325896) (lf 17481623703592) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 61197001) (lf 5780013988191244) (lf 61197001) (lf 61197001)) (lf 215971)) (node (node (lf 14641550885) (lf 14588952205336) (lf 14641550885) (lf 14641550885)) (node (lf 13040393801) (lf 17066889347126) (lf 13040393801) (lf 13040393801)) (node (lf 64349909) (lf 8390117173024780) (lf 64349909) (lf 64349909)) (lf 26213891100))) (node (node (node (lf 26883461764) (lf 25007259706) (lf 26883461764) (lf 26883461764)) (node (lf 17068585) (lf 24981304348) (lf 17068585) (lf 17068585)) (node (lf 65385161) (lf 7473270497516620) (lf 65385161) (lf 65385161)) (node (lf 208143) (lf 15968193531964) (lf 208143) (lf 208143))) (node (node (lf 14588969297028) (lf 14176633761808) (lf 14588969297028) (lf 14588969297028)) (node (lf 17071673) (lf 14039999610910) (lf 17071673) (lf 17071673)) (node (lf 118435) (lf 6273006981097480) (lf 118435) (lf 118435)) (node (lf 218445) (lf 16791473516594) (lf 218445) (lf 218445))) (node (node (lf 30241275545) (lf 33317486608) (lf 30241275545) (lf 30241275545)) (node (lf 61709003) (lf 17066889341996) (lf 61709003) (lf 61709003)) (node (lf 121453) (lf 11428944694284) (lf 121453) (lf 121453)) (lf 51132432)) (node (node (lf 97935) (lf 7894101596861464) (lf 97935) (lf 97935)) (node (lf 59089613) (lf 7895892329801782) (lf 59089613) (lf 59089613)) (node (lf 66973415) (lf 8316450161850382) (lf 66973415) (lf 66973415)) (lf 30107549724)))) (node (node (node (node (lf 99987) (lf 15419376713758) (lf 99987) (lf 99987)) (node (lf 14968341) (lf 8951007156935704) (lf 14968341) (lf 14968341)) (node (lf 7755433910044820) (lf 7895343110854714) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 128755) (lf 8597238751192084) (lf 128755) (lf 128755))) (node (node (lf 37033092) (lf 28505319488) (lf 37033092) (lf 37033092)) (node (lf 33738290867) (lf 14595931543580) (lf 33738290867) (lf 33738290867)) (node (lf 128715) (lf 18278543368) (lf 128715) (lf 128715)) (node (lf 215327) (lf 6626916047021092) (lf 215327) (lf 215327))) (node (node (lf 7656974857) (lf 14039999593488) (lf 7656974857) (lf 7656974857)) (node (lf 30791799493) (lf 8952244912832542) (lf 30791799493) (lf 30791799493)) (node (lf 62245541) (lf 6626087655197704) (lf 62245541) (lf 62245541)) (node (lf 221531) (lf 8317006091683900) (lf 221531) (lf 221531))) (node (node (lf 59853474) (lf 20411594776) (lf 59853474) (lf 59853474)) (node (lf 31867640517) (lf 17481623703596) (lf 31867640517) (lf 31867640517)) (node (lf 122603) (lf 6626088192068620) (lf 122603) (lf 122603)) (lf 33317471760))) (node (node (node (lf 43330181) (lf 26220194860) (lf 43330181) (lf 43330181)) (node (lf 30702101) (lf 11554844) (lf 30702101) (lf 30702101)) (node (lf 111255) (lf 17069305270336) (lf 111255) (lf 111255)) (node (lf 130687) (lf 14315704852516) (lf 130687) (lf 130687))) (node (node (lf 41754247) (lf 15420594372684) (lf 41754247) (lf 41754247)) (node (lf 17070637) (lf 14589757509662) (lf 17070637) (lf 17070637)) (node (lf 113357) (lf 29975199786) (lf 113357) (lf 113357)) (node (lf 210231) (lf 8597928093448228) (lf 210231) (lf 210231))) (node (node (lf 7616019) (lf 16799760) (lf 7616019) (lf 7616019)) (node (lf 54365831) (lf 17479744648232) (lf 54365831) (lf 54365831)) (node (lf 119401) (lf 8175711867140104) (lf 119401) (lf 119401)) (lf 203117)) (node (node (lf 7661177353) (lf 20417892376) (lf 7661177353) (lf 7661177353)) (node (lf 6020685853350202382) (lf 12806267106358) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62247633) (lf 6697968765270028) (lf 62247633) (lf 62247633)) (lf 26212335640))) (node (node (node (lf 9804452357) (lf 13770115551286) (lf 9804452357) (lf 9804452357)) (node (lf 16930540702870) (lf 30089959452) (lf 16930540702870) (lf 16930540702870)) (node (lf 31769177) (lf 17488066179136) (lf 31769177) (lf 31769177)) (node (lf 197891) (lf 23932727346) (lf 197891) (lf 197891))) (node (node (lf 47001235) (lf 17072546181216) (lf 47001235) (lf 47001235)) (node (lf 50165431) (lf 7190140077239326) (lf 50165431) (lf 50165431)) (node (lf 15491736379552) (lf 9638995040264) (lf 15491736379552) (lf 15491736379552)) (node (lf 198981) (lf 16240641863722) (lf 198981) (lf 198981))) (node (node (lf 5119330265992800268) (lf 24981304336) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 28104297097) (lf 15420836846632) (lf 28104297097) (lf 28104297097)) (node (lf 28628523) (lf 8313288797461516) (lf 28628523) (lf 28628523)) (lf 201607)) (node (node (lf 8199096845) (lf 6556820569615384) (lf 8199096845) (lf 8199096845)) (node (lf 10891858449) (lf 7472855227863094) (lf 10891858449) (lf 10891858449)) (node (lf 64342741) (lf 11291506264078) (lf 64342741) (lf 64342741)) (lf 26220194844))) (node (node (node (lf 40704651) (lf 14044994508858) (lf 40704651) (lf 40704651)) (node (lf 31748649) (lf 17067426214940) (lf 31748649) (lf 31748649)) (node (lf 47699) (lf 8740320219015244) (lf 47699) (lf 47699)) (node (lf 216337) (lf 15969267273796) (lf 216337) (lf 216337))) (node (node (lf 6565395) (lf 21214279696) (lf 6565395) (lf 6565395)) (node (lf 35395) (lf 17475986554910) (lf 35395) (lf 35395)) (node (lf 124579) (lf 6906325683415048) (lf 124579) (lf 124579)) (node (lf 216399) (lf 13081949796408) (lf 216399) (lf 216399))) (node (node (lf 30107057304) (lf 15420031537168) (lf 30107057304) (lf 30107057304)) (node (lf 105037) (lf 14043757704236) (lf 105037) (lf 105037)) (node (lf 25028547102764) (lf 13078212148236) (lf 25028547102764) (lf 25028547102764)) (lf 51140624)) (node (node (lf 44912271) (lf 14039194304536) (lf 44912271) (lf 44912271)) (node (lf 58963) (lf 8952248134058038) (lf 58963) (lf 58963)) (node (lf 127609) (lf 11703824700436) (lf 127609) (lf 127609)) (lf 34134096924))))) (node (node (node (node (node (lf 75397) (lf 13425303909406) (lf 75397) (lf 75397)) (node (lf 91699) (lf 7261744967225368) (lf 91699) (lf 91699)) (node (lf 108179) (lf 14593515618362) (lf 108179) (lf 108179)) (node (lf 6777679273082794040) (lf 16239310198804) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 44906123) (lf 15419384053818) (lf 44906123) (lf 44906123)) (node (lf 16255308313) (lf 28476211228) (lf 16255308313) (lf 16255308313)) (node (lf 42523) (lf 8740320487450702) (lf 42523) (lf 42523)) (node (lf 217369) (lf 16386952846444) (lf 217369) (lf 217369))) (node (node (lf 8138247) (lf 16791568) (lf 8138247) (lf 8138247)) (node (lf 100933) (lf 7473126884546590) (lf 100933) (lf 100933)) (node (lf 30724709) (lf 11703821554696) (lf 30724709) (lf 30724709)) (node (lf 214357) (lf 16792815695928) (lf 214357) (lf 214357))) (node (node (lf 26147) (lf 17069842143248) (lf 26147) (lf 26147)) (node (lf 14649952781) (lf 26862452780) (lf 14649952781) (lf 14649952781)) (node (lf 62245581) (lf 16376747056140) (lf 62245581) (lf 62245581)) (lf 16795152))) (node (node (node (lf 5511685) (lf 17476666063902) (lf 5511685) (lf 5511685)) (node (lf 13388309) (lf 8952244107526168) (lf 13388309) (lf 13388309)) (node (lf 61017) (lf 8951011720338490) (lf 61017) (lf 61017)) (node (lf 66975419) (lf 16787446984724) (lf 66975419) (lf 66975419))) (node (node (lf 73231) (lf 34134096960) (lf 73231) (lf 73231)) (node (lf 8809175004832938) (lf 15420836846620) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 25475669) (lf 29972568076) (lf 25475669) (lf 25475669)) (node (lf 197927) (lf 13491047002148) (lf 197927) (lf 197927))) (node (node (lf 9857679021583368) (lf 11554832) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 7473132551373956) (lf 26862442536) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 27577895) (lf 7330049980126216) (lf 27577895) (lf 27577895)) (node (lf 217441) (lf 8389848737566780) (lf 217441) (lf 217441))) (node (node (lf 10351222038742022) (lf 14176633763864) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 8318658068976780) (lf 17482160576556) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 130799) (lf 8315212942824460) (lf 130799) (lf 130799)) (lf 34134096912))) (node (node (node (lf 10228231) (lf 27423184940) (lf 10228231) (lf 10228231)) (node (lf 93751) (lf 27669319708) (lf 93751) (lf 93751)) (node (lf 114327) (lf 17069842143296) (lf 114327) (lf 114327)) (node (lf 34290392767) (lf 12254388970534) (lf 34290392767) (lf 34290392767))) (node (node (lf 10876100109) (lf 17482178690124) (lf 10876100109) (lf 10876100109)) (node (lf 97855) (lf 21223200798) (lf 97855) (lf 97855)) (node (lf 115423) (lf 28362960932) (lf 115423) (lf 115423)) (node (lf 212283) (lf 11704605889574) (lf 212283) (lf 212283))) (node (node (lf 41760395) (lf 30089959440) (lf 41760395) (lf 41760395)) (node (lf 9816541705) (lf 30089969704) (lf 9816541705) (lf 9816541705)) (node (lf 12674634408839208) (lf 8176261622958088) (lf 12674634408839208) (lf 12674634408839208)) (lf 205711)) (node (node (lf 10492233063875594) (lf 17475181236248) (lf 10492233063875594) (lf 10492233063875594)) (node (lf 8389164252632206) (lf 7894105623393334) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 30729779) (lf 8386818638116876) (lf 30729779) (lf 30729779)) (lf 14594741413912))) (node (node (node (lf 4758336132710927364) (lf 14594749278262) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 31748663) (lf 13768341875740) (lf 31748663) (lf 31748663)) (node (lf 59093717) (lf 8739907365280840) (lf 59093717) (lf 59093717)) (node (lf 208131) (lf 25543343160) (lf 208131) (lf 208131))) (node (node (lf 22295061) (lf 20408446992) (lf 22295061) (lf 22295061)) (node (lf 34275686047) (lf 12803045880862) (lf 34275686047) (lf 34275686047)) (node (lf 120549) (lf 8172413332232200) (lf 120549) (lf 120549)) (node (lf 213321) (lf 8316453919946794) (lf 213321) (lf 213321))) (node (node (lf 10069198377858062) (lf 17067426214928) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 8177095005538440) (lf 17072526508072) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62248651) (lf 10189287729164) (lf 62248651) (lf 62248651)) (lf 199041)) (node (node (lf 87719) (lf 7893826718952472) (lf 87719) (lf 87719)) (node (lf 30253883085) (lf 7473130105772086) (lf 30253883085) (lf 30253883085)) (node (lf 33353271) (lf 6626088460504078) (lf 33353271) (lf 33353271)) (lf 26886311964)))) (node (node (node (node (lf 75399) (lf 26213908510) (lf 75399) (lf 75399)) (node (lf 12806297306258) (lf 8950594840072216) (lf 12806297306258) (lf 12806297306258)) (node (lf 6128138514200037396) (lf 7191380785926202) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17144231350488) (lf 11289873106964) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 3896777221) (lf 17480968371258) (lf 3896777221) (lf 3896777221)) (node (lf 5660817894048293914) (lf 14045636759580) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 6237280849675981850) (lf 8953900622737486) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 212253) (lf 11704337454116) (lf 212253) (lf 212253))) (node (node (lf 40185479) (lf 28476192784) (lf 40185479) (lf 40185479)) (node (lf 13578312261) (lf 7473264323501086) (lf 13578312261) (lf 13578312261)) (node (lf 30722629) (lf 15964429144072) (lf 30722629) (lf 30722629)) (node (lf 210263) (lf 16244131530808) (lf 210263) (lf 210263))) (node (node (lf 91811) (lf 17482429013008) (lf 91811) (lf 91811)) (node (lf 28105348805) (lf 30089969708) (lf 28105348805) (lf 28105348805)) (node (lf 17074804303) (lf 6625950753114124) (lf 17074804303) (lf 17074804303)) (lf 26894700560))) (node (node (node (lf 37032581) (lf 26220194856) (lf 37032581) (lf 37032581)) (node (lf 16019989) (lf 21223193628) (lf 16019989) (lf 16019989)) (node (lf 36375) (lf 8741142436823098) (lf 36375) (lf 36375)) (node (lf 64346813) (lf 11429486808100) (lf 64346813) (lf 64346813))) (node (node (lf 10611334667) (lf 14595423774792) (lf 10611334667) (lf 10611334667)) (node (lf 96829) (lf 17070915889180) (lf 96829) (lf 96829)) (node (lf 24422941) (lf 14525347691532) (lf 24422941) (lf 24422941)) (node (lf 207147) (lf 16789594468388) (lf 207147) (lf 207147))) (node (node (lf 7610840062175368) (lf 27400359952) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 101959) (lf 30089959464) (lf 101959) (lf 101959)) (node (lf 64869095) (lf 13074970472456) (lf 64869095) (lf 64869095)) (lf 197987)) (node (node (lf 15829951136902) (lf 17475181230104) (lf 15829951136902) (lf 15829951136902)) (node (lf 14919441995) (lf 17482429013036) (lf 14919441995) (lf 14919441995)) (node (lf 66969295) (lf 13075507343372) (lf 66969295) (lf 66969295)) (lf 26212317208))) (node (node (node (lf 43848327) (lf 30107549740) (lf 43848327) (lf 43848327)) (node (lf 5588619149531696150) (lf 24441804828) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 8670640303869078) (lf 17070110579776) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17556546632894) (lf 12254925841450) (lf 17556546632894) (lf 17556546632894))) (node (node (lf 9575649051678728) (lf 17482447125582) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 8740695583) (lf 14589757511710) (lf 8740695583) (lf 8740695583)) (node (lf 115297) (lf 28369779768) (lf 115297) (lf 115297)) (node (lf 211265) (lf 7331290957248550) (lf 211265) (lf 211265))) (node (node (lf 12803069781130) (lf 24444431376) (lf 12803069781130) (lf 12803069781130)) (node (lf 14112033289) (lf 14595394670632) (lf 14112033289) (lf 14112033289)) (node (lf 65393383) (lf 8599298724896776) (lf 65393383) (lf 65393383)) (lf 211321)) (node (node (lf 16105366963338) (lf 13764315338776) (lf 16105366963338) (lf 16105366963338)) (node (lf 10892384841) (lf 14043220836406) (lf 10892384841) (lf 10892384841)) (node (lf 125557) (lf 7331837223405580) (lf 125557) (lf 125557)) (lf 17476664491032))) (node (node (node (lf 13764332424324) (lf 17068650459190) (lf 13764332424324) (lf 13764332424324)) (node (lf 7664849433) (lf 15417615608860) (lf 7664849433) (lf 7664849433)) (node (lf 59093705) (lf 8741144315871304) (lf 59093705) (lf 59093705)) (node (lf 203021) (lf 32791128120) (lf 203021) (lf 203021))) (node (node (lf 20440228996) (lf 20417884176) (lf 20440228996) (lf 20440228996)) (node (lf 66944671) (lf 8738527338591262) (lf 66944671) (lf 66944671)) (node (lf 120551) (lf 7328125834763272) (lf 120551) (lf 120551)) (node (lf 211277) (lf 12943168139314) (lf 211277) (lf 211277))) (node (node (lf 7824008820896910) (lf 27669331984) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 104011) (lf 14043220831276) (lf 104011) (lf 104011)) (node (lf 65918635) (lf 8313701114325004) (lf 65918635) (lf 65918635)) (lf 26212315152)) (node (node (lf 97959) (lf 7049676660438040) (lf 97959) (lf 97959)) (node (lf 59089615) (lf 7473267544726582) (lf 59089615) (lf 59089615)) (node (lf 65400503) (lf 16236883767310) (lf 65400503) (lf 65400503)) (lf 27700010012)))) (node (node (node (node (lf 83595) (lf 14590448019486) (lf 83595) (lf 83595)) (node (lf 8527424342803602) (lf 8950869717981208) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 32941386389) (lf 8950599403475002) (lf 32941386389) (lf 32941386389)) (node (lf 33355323) (lf 12251945788436) (lf 33355323) (lf 33355323))) (node (node (lf 10342373893) (lf 27431573568) (lf 10342373893) (lf 10342373893)) (node (lf 25685227163) (lf 17069305270300) (lf 25685227163) (lf 25685227163)) (node (lf 113307) (lf 8953903038656608) (lf 113307) (lf 113307)) (node (lf 220445) (lf 8315216164049956) (lf 220445) (lf 220445))) (node (node (lf 48053911) (lf 21217950736) (lf 48053911) (lf 48053911)) (node (lf 5840189336398889988) (lf 8740314044999710) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196965) (lf 6625950216243208) (lf 61196965) (lf 61196965)) (node (lf 212315) (lf 7331431348993084) (lf 212315) (lf 212315))) (node (node (lf 26499621) (lf 17072526508048) (lf 26499621) (lf 26499621)) (node (lf 31864494789) (lf 14183076237356) (lf 31864494789) (lf 31864494789)) (node (lf 25168269071438) (lf 8314800625960972) (lf 25168269071438) (lf 25168269071438)) (lf 28505319440))) (node (node (node (lf 39131781) (lf 30115938344) (lf 39131781) (lf 39131781)) (node (lf 30700053) (lf 14589757504540) (lf 30700053) (lf 30700053)) (node (lf 114393) (lf 14183076237376) (lf 114393) (lf 114393)) (node (lf 33618507964) (lf 12941315307556) (lf 33618507964) (lf 33618507964))) (node (node (lf 41754251) (lf 14183643782220) (lf 41754251) (lf 41754251)) (node (lf 16021037) (lf 17488066179100) (lf 16021037) (lf 16021037)) (node (lf 115421) (lf 28363014180) (lf 115421) (lf 115421)) (node (lf 214325) (lf 8175715625236516) (lf 214325) (lf 214325))) (node (node (lf 14864921995400) (lf 34124353552) (lf 14864921995400) (lf 14864921995400)) (node (lf 60658375) (lf 15417615608872) (lf 60658375) (lf 60658375)) (node (lf 64868007) (lf 16373517938696) (lf 64868007) (lf 64868007)) (lf 202089)) (node (node (lf 7661178377) (lf 8947708622027800) (lf 7661178377) (lf 7661178377)) (node (lf 6020121941324106766) (lf 17072526508076) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62771921) (lf 16236615331852) (lf 62771921) (lf 62771921)) (lf 13424765463576))) (node (node (node (lf 70153) (lf 24470388790) (lf 70153) (lf 70153)) (node (lf 16930540709030) (lf 27400362012) (lf 16930540709030) (lf 16930540709030)) (node (lf 31765077) (lf 17483234322496) (lf 31765077) (lf 31765077)) (node (lf 33342017) (lf 15965777612842) (lf 33342017) (lf 33342017))) (node (node (lf 6040083) (lf 17070935568468) (lf 6040083) (lf 6040083)) (node (lf 17062196791) (lf 6556821374921758) (lf 17062196791) (lf 17062196791)) (node (lf 30255981217) (lf 11013942417416) (lf 30255981217) (lf 30255981217)) (node (lf 219457) (lf 12942094397482) (lf 219457) (lf 219457))) (node (node (lf 9998687764228108) (lf 15417615608848) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 5912387943877872648) (lf 14595931543592) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 65393353) (lf 5991120222297100) (lf 65393353) (lf 65393353)) (lf 219513)) (node (node (lf 8199099917) (lf 15413589071896) (lf 8199099917) (lf 8199099917)) (node (lf 10892382737) (lf 17479207780406) (lf 10892382737) (lf 10892382737)) (node (lf 65399525) (lf 5991532807596046) (lf 65399525) (lf 65399525)) (lf 42752028))) (node (node (node (lf 3938827) (lf 26221248570) (lf 3938827) (lf 3938827)) (node (lf 17068569) (lf 13768878748700) (lf 17068569) (lf 17068569)) (node (lf 56988313) (lf 8739907902151756) (lf 56988313) (lf 56988313)) (node (lf 211217) (lf 16243071440956) (lf 211217) (lf 211217))) (node (node (lf 28493292676) (lf 14588952195088) (lf 28493292676) (lf 28493292676)) (node (lf 17070649) (lf 14177439088670) (lf 17070649) (lf 17070649)) (node (lf 124651) (lf 10188750858248) (lf 124651) (lf 124651)) (node (lf 210255) (lf 6697973865543730) (lf 210255) (lf 210255))) (node (node (lf 42286232) (lf 34124365840) (lf 42286232) (lf 42286232)) (node (lf 53843595) (lf 17479207775276) (lf 53843595) (lf 53843595)) (node (lf 14657821229) (lf 11703822603276) (lf 14657821229) (lf 14657821229)) (lf 21918923792)) (node (node (lf 122559) (lf 8738526533284888) (lf 122559) (lf 122559)) (node (lf 59089609) (lf 8740317266225206) (lf 59089609) (lf 59089609)) (node (lf 66973367) (lf 8386818906552334) (lf 66973367) (lf 66973367)) (lf 30115938332)))) (node (node (node (node (lf 6836920372497540) (lf 17063668106782) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 30700083) (lf 7895888303269912) (lf 30700083) (lf 30700083)) (node (lf 8600134121530516) (lf 8739768047278138) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 128747) (lf 12939141607444) (lf 128747) (lf 128747))) (node (node (lf 27417449604) (lf 30107549760) (lf 27417449604) (lf 27417449604)) (node (lf 25416259227) (lf 15420568410140) (lf 25416259227) (lf 25416259227)) (node (lf 104091) (lf 14527762571272) (lf 104091) (lf 104091)) (node (lf 217375) (lf 8315765919867940) (lf 217375) (lf 217375))) (node (node (lf 9855475836790792) (lf 14589757504528) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 28641168005) (lf 8953894180286494) (lf 28641168005) (lf 28641168005)) (node (lf 64342725) (lf 7329775102217224) (lf 64342725) (lf 64342725)) (node (lf 207763) (lf 8177093236006972) (lf 207763) (lf 207763))) (node (node (lf 30644978820) (lf 20412643352) (lf 30644978820) (lf 30644978820)) (node (lf 29715958413) (lf 14183613110316) (lf 29715958413) (lf 29715958413)) (node (lf 66969319) (lf 11701116228620) (lf 66969319) (lf 66969319)) (lf 33328787472))) (node (node (node (lf 51718789) (lf 16799779) (lf 51718789) (lf 51718789)) (node (lf 30689813) (lf 24441802780) (lf 30689813) (lf 30689813)) (node (lf 108231) (lf 17481623703616) (lf 108231) (lf 108231)) (node (lf 33355375) (lf 15964972306468) (lf 33355375) (lf 33355375))) (node (node (lf 54337159) (lf 17069861826636) (lf 54337159) (lf 54337159)) (node (lf 17070621) (lf 15414394376222) (lf 17070621) (lf 17070621)) (node (lf 49759) (lf 25543353918) (lf 49759) (lf 49759)) (node (lf 213303) (lf 8316590553594916) (lf 213303) (lf 213303))) (node (node (lf 7616011) (lf 26862442512) (lf 7616011) (lf 7616011)) (node (lf 60657287) (lf 26862452776) (lf 60657287) (lf 60657287)) (node (lf 16267923017) (lf 8316449356544008) (lf 16267923017) (lf 16267923017)) (lf 204141)) (node (node (lf 14107824677) (lf 14039194292248) (lf 14107824677) (lf 14107824677)) (node (lf 32132931215) (lf 7049680686969910) (lf 32132931215) (lf 32132931215)) (node (lf 121577) (lf 6909074999375884) (lf 121577) (lf 121577)) (lf 13770107686936))) (node (node (node (lf 5509489161) (lf 14043243649078) (lf 5509489161) (lf 5509489161)) (node (lf 8668436843023510) (lf 33317476380) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 25473561) (lf 7473132521691208) (lf 25473561) (lf 25473561)) (node (lf 199555) (lf 12943194355762) (lf 199555) (lf 199555))) (node (node (lf 7400970914441363) (lf 17484854656096) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25684700831) (lf 7471615056047134) (lf 25684700831) (lf 25684700831)) (node (lf 52837) (lf 6624300948789256) (lf 52837) (lf 52837)) (node (lf 202053) (lf 6697972791801898) (lf 202053) (lf 202053))) (node (node (lf 9998691925764108) (lf 13768878748688) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 31325522569) (lf 17070110579752) (lf 31325522569) (lf 31325522569)) (node (lf 32300651) (lf 11015017211916) (lf 32300651) (lf 32300651)) (lf 213919)) (node (node (lf 14645746213) (lf 12527362665496) (lf 14645746213) (lf 14645746213)) (node (lf 13040392721) (lf 7895067696074806) (lf 13040392721) (lf 13040392721)) (node (lf 17075377129684) (lf 14315163262990) (lf 17075377129684) (lf 17075377129684)) (lf 25007256604))) (node (node (node (lf 44898955) (lf 14182433463354) (lf 44898955) (lf 44898955)) (node (lf 31748633) (lf 17479744648220) (lf 31748633) (lf 31748633)) (node (lf 47691) (lf 8951426453121100) (lf 47691) (lf 47691)) (node (lf 220433) (lf 16244145182788) (lf 220433) (lf 220433))) (node (node (lf 8139287) (lf 10500112) (lf 8139287) (lf 8139287)) (node (lf 36419) (lf 7472852006637598) (lf 36419) (lf 36419)) (node (lf 100003) (lf 7328538151626760) (lf 100003) (lf 100003)) (node (lf 221519) (lf 13494268229688) (lf 221519) (lf 221519))) (node (node (lf 58802840) (lf 17069305270288) (lf 58802840) (lf 58802840)) (node (lf 10354461197) (lf 14181197181996) (lf 10354461197) (lf 10354461197)) (node (lf 12814616116631596) (lf 13490529011724) (lf 12814616116631596) (lf 12814616116631596)) (lf 24470383632)) (node (node (lf 50157199) (lf 14588952215576) (lf 50157199) (lf 50157199)) (node (lf 42515) (lf 8953897401511990) (lf 42515) (lf 42515)) (node (lf 31779433) (lf 12253580518420) (lf 31779433) (lf 31779433)) (lf 34142485532))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5919666415905a32b965e25b898e2388aa62a789b23068b7a2f49e9a3195fcf34e849a7f2ceaa3605fc73929fc33aa8d097efcbda2f48a01595c9b21e687ea1f787ee4939652595964e1b8815a198876d7eec12623180c219899320939fb72198d023b18e1d591d6465925fb32d287857d6c9a6312df5a34c4c473128c462805faf2028c462e65fab200883d7e9c63620d5fa30849f2d7e7cdae69882cd7e6c80220d5f973958e51591c7e22f596463065f9306d841d7dac28215a82b1591cbd626587e222888f223588e223a9372596965e253897e7da8c3631b8c96157858e51e81ca650957217685ce590964613582060a09f8f0919f8b0ac9f876938d05650c27607f99420b25f8379f82457dfc1fe7cb5f6b597965a593937225f894e1fd897a51e965207287b6184881e2a68a7103ac9961779f69039c0e600180e97decc3625b8c6d795caa67955f672f589967d947e31f896662f58996415905a7d9cba62eb8c367d95f770729f031fd9f01350c412350826e3958d917dccbd67dbc9967dacc363255f673249f632cd8b3e2805f5f13284997d6cec63905a9f23c9a9d7c3c99a0ba9a3d1f8d47a59287e255c8bb2596857e7c35f1722c87f67c55f577c488217d4ce523958dad7d3c8ea2ab8c217d2cec63b047e31f896497d1cc427d0c97a2c48c711f8df422668bb25968b9e32b965e51e896e15f87e17d0c99a7c1965e32b96497cfc5be08b9e717cec5c21d05f372639f057ccca9a2085f2f26285960a182c97cace0a7c9cebe3735f2307488217c7c1d20ac5f1b3aa8e0d7c3c5a67c347e3074895e1fd8cae59788e226c82ea4dc924e13b88b22088e0a3838ebe3aa8d0634882520af80c2049964e1f896513b2cebe3b25f1720882467c4ce0a3af8d057c3c98625787f62e7827607482b23478d223af8eaa34d8e0e0b288522085f0b3828ebe34d5f072389a3d7c0c8223838eaa34882b17bfca5a3245e572f589962a78a023128b363245a9f08882616a6c99630d8bd63248b3e2cd8c1a6a5cba62eb8a01698ce563505a577a982b1693cebe3475a3f25b89b568cc27679d99430ac993f34c8ec63464e770869e71309c8d63064a7322f89a529bc97218d8839281ca7229b889d1d0cc4e1cacbee325414b0528e76695453b23a8c19129cad203f839d043c10e251414b7bf814a6988a0668c8526795414b7bf84a61d099ca2819a3264f99420529a7614c853a14d9a4e0ea9a961ca8145052c4a62819a320e89f026934147051800a05244a71299a620c78a063099a31129defe6a19a622819a32650845a69d853a17a964a0d89a3e1298c965c98c860f99a99309c46611a99fe3099a9d7c0defe6988a0668c85327955eff6988a0668c846611a99fe6a78e670c78e65795c45a69d438f2b0838d6a2c87221d89ad0e3c0f20e34e9b259883d1d0ca0668c83a60ee9a891cac72a1d0894539ecc862c9467319c803d18bc5fa205862d2becab62be4e772819a3210d9a61309cb920cc4c1730588763094e6f3a68e6d0a6c29a0a5803d32eccba0004cc33308001397ce9a39e473b0c49e551c9c73a1c98945335ccd63454c772ad8a4a2be89c639d8eb63974c6b31a892a31d40a7029889d196c60219640ab02a889d7bec31201c83357b9c3120ce4e6706d8afd353ceb63534d530c48a420ce4cc73318d51334c9c63348e656a2dee66934acb2b28ace251435b280803e0d68a0200f8bf208c84b9281c33e6a283120ce8a060cd43430c483417bdc6020208a461945ef30c48a2e0ce4d5b3ad8d597bbc87a12e475725e8755677c97620f4cdf3378cbf3a68dbd2bfcb9210a4a0701e99fe01c99ca010800e17e83122748a0628b8a3a2909a926a59a9e1c3881618c8dba36f8cbe3318d4e3978e7a6779a4e2ae83b62bf59df0f683d60f39a9a6779a3e2ad8a4a0248306271834e2e3848e1099a550cfc3120208a460cf5eeb2b881120e75ee714c9a757b8c30a02483457b7ccee7b6cec634c5ed728d8c657b4cb922ef5ecf0238a4e0d149af26389ae324893a1e15ecb3a58dd57b1c98e20088ce2275ec326387ce1b987897afc9927a44adb3158c5228046db2c582e60a3803d1b3c6da21c86cd2b5cada2b589457aec8ee0995eb723b82692a6ce462a5cebe38249bf2a689be2a55eb3257881e0ab9eaf3838eaa3485eab25582ae2699ea73478ebe3915ea315f84f217c5e9f1b887157a6cc3e2805e97264866a1b987ca1e25e9319a87917a3cc4e3265e8b26387e225a89b17a1c6e61d15e8326288ca07f850a0b4824e79fcd323b18d01153c8f209a426f0a08572147425b09b887a096454b15389421524b17089828a0b94b072c18b162805e7b79e94f615994b979ec56a160970179dc98a09d88f579cc2920b65e6f130859279ac4121265e67104856212048f71679e5d211c7f621188f62085e6379884ee13297a9798d40213093d1797c2120b25e5b25487be1c540fb03e81022515e5701e83410ccc1b610943030c08331) (ReplayFast.packedGroup 6 0x26c82e625182061e6877e05386de599971634589821dc8db637f4837667939a31081c614388ca25b88363ab947a395970e34480ca09448372f1908a25b947a5c38a8a3038b9e2e88c665c68b0a2c48802233883e20d807e1945f332f1896e31b8b9e51e8c0e2a2970d667c96e590c98e0ba9fdd0cccc420cc95a2590958e7cca04e6675f330cc95a256385ca6675e57677959d667ccae56a57572f59f663049fae7955643590958d0fec9967fa43330fea08a0cc87e213a9f325d593ae07185c68188c42171a04e5dc96e6168999e710a04a21e822607981de2ec897601f88355d5df320cc8292266855e310821a17197560b9491b24689020ac5f2307081d267797615d5c21a5d58bde816575781397721f8928e05384ea5b985a217c8da236a8ebe3a58d1e3828cfa0609756825974681c8b122e78bb25d887f625781d220a9f220af860e22a81165cca0a71f987557c8cb9e2ec97622579f217ccdf3216f8bde08ba036816c3e212e5f330cc87e27cc895625f84ea3108cae171a04e4ed96ee22f81c608182468168d0a3058eaa2ab8e4a5ce90564a560a37f08da5677c8026775f33086895625f82922668c4232b85c681382e60539296060975e1eca09e5d3897a2c48c662e78bb25da87f622981d27cc89a5827c7b2255897e1b8a09633b8cfa3b18e9637b8e4e1db884a269609b1fd88ae0748ba225788217e9c8027e9609704987a60684a6f2008a6d824ca8a23080c619887ae1ab608b0fe83322668c42822976e8248caa7fa9771824c5ce823ccaa5dc608b2668c428228cb232b9fea5dd608b173a08732ca07b32b97750ccc33231085ce2669fe90ccd71e5c9833216f822e81285be80d927a329972223c8bde06097161eca07e30643335c9971e255855e1f896da13185c60cc939a22f81c608196663418ca63af97223478e0a0ac890e812a05e81dc87a2268c1981cc97a2c48c650ccc99a49e829208682e606097161ec816e05e8ca65c8a07e23c90824228c4281da07a820a0721098332003880e04ea08a25e897682197125c68c8604981d26b8608b2518c664168b121bd608725e89765c4971a04981d26b560832f68a9e304607f255897e2ec971a1fd88a68178a9a269607b31083d6156607726682920fc82e581cc80a2f4a06f2278c122ab868181ac97a319605f2e78bb27c89719100cca65c943fb0fe8402568958e31085ca813964332c95a518ec63a20d440331085ce2658402590a049813c9962f58c95599c1c6091440317389963108292154821a0b984027a343fb59983fa5dd95aa813a05e819c5be818c22e812605f5c987e25dca04e4ed850225596ee081a05a171a04a21e889a31a8b7e304605b2e78bb25daa0570719f15813c21a0a4899a31085c60b983d615443fb0fea04e32b95a1677cbb2677605308b8bde12e604f31082921718552266a04e0bf83d60b7604f3108292154899a08683d60b9604b26682fe79c604722c9ffd7fcdda61c29b390fed6661f8958e5c89ff281283fa13d93990fecc420a48552266821a0b9a0462f783f9811e0461f8604b1f885be811c4c65b65ff30a48c4217185527fc8bde80d822e0fec3fa12e5ff30a487e25c7899a25589865b69ff24e6820622f82fe49e82de02f8182093971634287b23aa8e4a29c5ff33108292154899a08682e649e9f425c481460499b5e32184026dc5667599972632c9771599ccaa493564b1f69ebd493cca65c747e359287e2263924e7fc96662fb8c36810c5d6325603f07282b180edf860916037266822e0a482e580cc28215c81c60ac602f04982ad80acb9e31a60272ea8a01808c1d22578ba27c044af0f384ab12a889a12b601f07f9f15806cbee7db5f3f08888da09856632669f3d597c98e7f747e359287e25988cb259760172a58ea1803c286803601323b8261803c49a147a00b35fa0073af8d8d800c7f618488197f9c05e0505fe33b18d797f7c8e626d565b2d5964d595c662594cec63878865593cbe22fa8a01590c89a3255573236883d51ec98e1fb88de26c4db336d8db137ece9637e5373030824d493d47a590964a493965a55c88761f896625928caa03a9665493d6421f89662592947a493957279d8d3e3a58dfa32c965e263898a25b9655493d6421f8966259284da7f7899a7f8965e0ba924e4dc947a25b89b21fa87ee594814659380e604980c266e5fdf51e96427f995727f7964a596c8a208487e259884da79d8d323b18d0232c965e23988ce4dc965a7ffc1ca0915ffb2639a3d7f7dfde5925ff72d2866a1b9878579acbca1339e697f7c7e25989ff2599899632c9fdd7fcc7e232a96617f9d47a1f896625909fe67f8965e23988ce4dc965a08184e67fbc95e0728ba27c55feb2d38c997f9c99a7f79fe31f8966232c96497f7da3e597426f104826d7f6c99a1739e717f5cbde3065fd325a87ea26c5e9b2a9905a28056470308241416cb0230f8c65415c8b61f089a53a6c8023a64d4736d8d451f8d64a1f88c16)) (q (ReplayFast.packedGroup 6 0x5682ce7b7a0957c1c15a7e785f14e4c3ee26383320b08c421f8939234497220bb9f05344d39a07f827626282c22329aa23408d063448ec63af8e5634c8d1e3ab82ca163939a14388ca25b898e7e388762338c965c6972625781ca7cc9fa715782b17e3c98e0bb89b55d1c6621ab53930fb83321f8898e49e896e23989b2425c79a262947a1f787ea5c397165c480c605686621b88126067907b1db8b637d58ced252c96280b483f239896e26389b249e879a262947a1f787ea1df970e5c59712372815a19886e23b19fdd1dfd47a1f7970e8249715100c95e1df43ef0cc827631087e210083ee2528b624eb850207f909634c8ec63408d1a41e88a223188b25cc97622008bb225d9fa65d1896220f509709d898a79d82ca5b985a6818977141edffe0919762070907723599dd2d8c7e20cc84020fb894a32b907a22888a622f90764eda0622d8507b32b857e13a895609d907a81893b607f81c67e3507b32b857e2558c4241e88d642581c607493a9425c98a68c96ee4e49fb2650494b0cc83ee100909623c8276262857e7c8894a2eca0c25d8885225782b268c8d1e5b98ebe8188d365dc85a60b2494b23c9f2215f8c422529fd65b9494b68c894a2588c662c49745830cb9e2ec9762812c95e7c05097100a04a22983320fb88b642560bf23c8c19425c8f232b90762d88bde818973a5da8bb22ab8c1d2d8ccae4258b6141dccae15f895668c81c241d50972559095812c40223c83320fba04a2f7a062255827615f8cae82ecc1a82dcb9e2ec976a817c1d27c0604b23c9079426cbd6306507b255857e4268cae2d89a3207081d241dd9de82b97692d8cc4241d907a5bb89962f5a04e3248c125d58b621498c69426c95632b90972ec857e8129a32074976a42690967d9604b41d907a7d996ed73dc58e81349a32eca05e1fd97190fbc3321008c421f883ee81297250fbd71e25582762629cf60fb85b65b689a24e681fe22f81c65998d023418d0a3b18ebe3aa8d323478e4a0b182ae29c818e49e5cf713d84c64e689a25b643ef5c7827626283ee5b689a24e681fe22f82ca79f9665268cbde25588f23068c222e78bb281f8aae5c689a25c381d21ed9f025c4997f1579f410fbd71e09d898a0849e5e34c8ec634083ee4e688be59943ef09d971e255898a7978d323b18d1a2f3821234e8eaa360849a82e8e4238182c223ca0b60fb82f665fa05e73d60bb115844a0ac43ef262971e26983ee1e683ea49e90561ec970e7af971582dc95622989a25c6a07e200883d100c40282d976e32aa0ae5dc4ccb0008e3e33260b782da0ba5dda0af310a0ad82eccae10060b732c840182cc1fe0915573200897655c60af17283f982ad296049974d5b7d27204996dd20fc97631b883e15781c20ac608b26285b679760632659f397fdcb4e32444035c784025c85a675c4814604987be6c044030cc87e2699927a22e895609d8c42816970e100898a3109f3a5b69fea34c8ec639089a61e687b21ef97167fd97117fac98a7fa605b22e898a2a280c641587c23908e4a3b18eaa34c8dd21ab885e0b2858e0fe84017fade5e7ecc58e0fe5aa307f850e5995a6726584011dfc7f60749a650cec66a7ec43331f88332263896e0ce958e1df88e226c857e48b9aa27fa604b172a04d7fac79a51e87ea56495960319faf258812606a82be795da4e33c5aa307081d27955a6f7b28d0d1dfc3320ce95a625b898e1f88cfe0bb922e1df89b9385ce563855a672e8882133fd5a626387e223989b248b877f1e6947a1f787ea564959a56580c6824812637681aa1d0cdb633f433b1f8877e13a9a662639f060ba877e3109a6e16fa03608b87420ce5a370949fc233d433b1f8896e238898e2f79fae05389b21e6947a0398d160698cf633e8eaa3a58d0a36a8b762e18b820f88c1231c84be2eb855e0c7833a17c9a3632193b6690c1c60945a376a89a360da9a417ebc14e26389b21f891d24a589860719fad7f7cdee1db5faf1e6947a1f787ea49f92864a080ca19886e2094876e3409f573b18ded69bc96e699898e23889b27c182ea1df8c42171a04e7d587e251e87ea0398d160518b7669799ba69b8126321974d7d5c7e247492724a585a251e80e649f80ca6975a671df87e213a877e25b8c4266785c67eba03608b9f5626387e21d083e20fc947a12e80e634588766979a6e26c8c862e197765ce8a8a6995f5726392921d09f557ebdfae2639fea1f8896e51e80e63459a5e7f797764ed96ee5ce88ca2f282062a2824e6998d122df8e563198eae2e78c0d7f7c5a232a96e97ebd2922639fea7d5ccaa4a54d1702f80c64e7483701781391dfc98e1f8877e5c89f060ba939a13d898e1df97227c182ea4e687e249e80be25b88e2420908a0a48c4220d8d163194253094885208f4d173068c162208bda2f48a222518ace28048372e78bb25c681c61fd895e22c9f56094477f0a4896e2638c421f8999e4e688ca14385c620d97263258c9a1d0887622688822c696da) (ReplayFast.packedGroup 6 0x2fb8e5235e88f634c8ec6367a02e17c856a49d4d7b5b88d7a49c4e5330d9fb1387cc361bf4e0f3758c3626583320fb89ae5c08dee5688b4e3248bc22fb96e67e88e0b0848d3a360ceaa3609e6d37bcc362684dd70cc83ee26b8dd65cd8caa5ce4dd71f883320fb8b6e0a08a86263896e26c999e1e687de1fa8cfe26285967e78caa4a5975e35ec15a35e4b6f5c18caa5c24a87823976d29cd702667958926be086145cc361458cb25cd451732c85160a086fe2fb895625f96ea16489a25699e5e34c8ec639090564a449a32658b4e83146ff2659ff5187ccae5ce451732c9705137cd227f082510fbc516137971e238896e26389b21e683ee4e68bfa0cc96f20a0908242287e251e87de1fa970e49e80e65c5971205188c6032898225881261b8993232d8ed63a38e7e187891e30a8c2e5c98bd67d98c922db8c11187c6e2198898238b8e2a3af8ec63738df237786ae1da871a2a18af9137c7e20cc85160fb939a255897e5bc828213797262658c362f58c922c68b4a5c5861e23588ea5c6970e1ea866229c86fe39089123b18dee1da461f2f5908a42089ad137d39a22f828230b84de5b6861e23588ea5c6970e1fd81ca1bf879a1ea87b65c597121b9897a2c487461d3860e0459eb11bfc1ca1fd88be255897e29c9eaa3908e463b18ebe38a8d1e382891e0ac882220786fe1578b9e5c48b1231a461f2f788be255a03213d81c63478d223af8eaa3418e0e09489a20328c122ab970d137cc2e4e688be255899e25f85ae1378bce08196663408d0a3b18eaa3b08e4a3228a722c6879a0bf927a18790562c4970e2ab8b89350c95e22a9f01344ceca36343ef14588f2420908a1f88d120fb971e263896e26c999e563909649e4d1323c9a9926bdf6630643ef14583325c983ee49e465f16c8c2e0a08d4282243ef25588f25bc82820fb970e2ab857219782b23468ec6362874a5b6877f2f78c211d2cc2e16b826d197c1c207499de5c643ef255897e5bc828241587c23918ebe347858a15ca07e0ad8c6a04983ed187da6649e45171f883325c88516187971e25b898e4e6850e232947a5c380ca1d2972630d8d12563872a5b6927a0398bca081993a64d96666848d023438ec63a58e1e37588661dfa09219789b25c588762d289ad1d2c7e20cc9722145861e5c7896e5bc82822618c2e4e687e251e970e032850e232927a039874a1df87de1fa8dca5c597120518ec625886e20498e2a64c891d1d2c98e26c88ce5c687f625781ca0948d023418ec63af8e2a3478e0a24782ae20786de0458126183874a5c4461f4e6850e23296f20a08ca65c98e525639aa23408ec634c861d394cc36255872a5b682065998c77341883f3af8d1e80c4517145958e5c883321f88c7620f971d35ec0c68324c775bc8282255958e329972630d88ba262927a816970e31d97161ec9f5a1874c772658b4a1f68c9a0fa9e91187cc362659fea5b6851b2fba041145c516667971d145d72241e972630d872a5b68bca1f884e222e895625f899a0cc96f20a0927a145851a5c3861e5c587b22698e463af8d1e378a0da04986e20ad871a1578aea31c461f2d287da73d451b22e897e30d90824228a8a4158e523928e563aa8eae3748c0e8248b9e5c5905a3198b4a2c2964e324451749e8bca13888ba255897e0a0907e421897a25d9712051971a04987be1fd9eaa2698e423918e523928ec63af8e563aa8d7a37b8e2a3478de23ab8dd20ada0de5c39b661f697161b89e9e1c6891e187881630c85161468c0e1268c762178769837ca8a03186121ac472b26685da1ca60db5c4a0d71629f41831c5de3265fef7d58dc973dc99a0609e91493c7f6207507b5c8999e493440304982b50fbcb125c443330cc82c20fb896e41e84022389f8d4e4c5ca32544031f8939241e83320fb896e26382c27e3887622888ce831a0d23109fee73d82762629ea23678da23b18ebe34c8e0a0b2840207f93a97fbc58e32593b65dd976a07f9fed831c3ee0cc82c225b907a8319f8d73dc57e73d60d314185024ec60c70fb88ce41e83324e485a615f8caa73dc98a4ec9766071895e650507b4e483ee0cc87e241ea0c673d604f5cea0aa7ffc0c606a5cf726388e625b89b209d8c421f787ea73d84ea0518c427ff858e167a04e5bba0cf2f78b863085cf74a59cf67f760c71f893920fb907a0cc85a6239896e26389b209d87de1fa81467f784ea7ffc2762629ffe3b18d3279d82ce05696e25cf85ba0499b5d7ffcd9e15f85f17f7d28213a857e7ff89627f785f17ffc1c207499de4a25fdf0ac9f3b6938da141ec3ee239896e26389b27f7879a0cc83ee25b898a51e87de1fa9f3a4a497365d6974a05686621b8907a8255f3b0fb896e51e83324e4898e1f89ffe83180c680b8ec634c9e767ce815a832e0920698dd23aa8cf5831e0ae5ce5f3b5d79f3a5b8602f0318dca33ba09206a81265cf5fff82b92957f7c3324e483ee169896e26389b209d898a1f787ea32a9f9f4a4975a5d29f33))) (q (q (ReplayFast.packedGroup 6 0x23d463b25d863949ec99649e477f23c877d383c7da38343fb30d83f95bdc31e7e456f32659a3d0e3c30a0e356eb2909ed12bfc31e2bf56e32659e8d192c602192465718086552e6c80a2e641bf20381bd0cdc3120cd435f0c5835d26ec98e26e49b726389b526cc98e26c4843200884120ec80220e46f718286f5193c602193465318086511e2c9921e2468318186810e7c31a0e7478f264878d1e1c9921e1479326487911e5c9921e54ca32658ca1324c9963244c9b2658c9910ac31e10a442f0c7842d109c31e109441f0c7841d108c31e108454f088854d0b8c99a0b856db2669e710b6c99a0b642df26682dd325c9963254c9f2658c9d599c5be80d44a70c684a5563c31a7ba558b2379e892c5c99a2c5539b3068c168208bd27a6539708b85d20b9c99a0b9539319b889d4a3c2c6245876d4a0c6e61d3527f01780d918ec8022ee863949ecbea7bf52772ee8baa7d8527330d8729425cb02593508b30d9f41421c46e11f9d45420cbd603a4e5f16f822e12c4dbf3978dbd37ace5637a4ed72639fd13b2c6627a786aa7c98de13b0c2220994eaf2658c4e4e44e777ca86a5375e0163034dd322586d5363df8a0944d1f0ba966133fc98e0ba8e751bfc98a07f82c9146c95e0729f69145c1c2098433330f8c3a280423f0fb83321f8851608f886e21d88f223588e223a86fe33f8519342ceaa374481f1fd81ca7da9eae20746ff5cc97025d893ae187c0ca1408e7d146c51a1408cae4ed451b1468cae3b5423f145823e0a8cc362f586fd08fc5160fb83321f882a22ab8d7a18784ea34797724eb970279e828208f96e62f78c122ec9f225d888b2830423f1668d7a081928e02f85f239f8da65d88eaa6778d0a070823d34cca026a58bd23044d1f13a8aae255851a0a0856a32b93b622f8d325bb85923474d332f7a0b63044d1f081929602f8d1717ca0a20934a732c28ead187c2a235e85162ab83ee0cc877e345861e29c977279e96e6166874a3638ebe36885f1345c4ea1f8461f2ab851a15a89561df8cae5bb861e16489af2db9f69187c1c207499de5da42a314583ee0cc87e218784ea26b82a2345973a5dc93b6032898e25b89b21fa80e6051a0aa66e4d170fb85161f8859a34c907e25b83ee15a82821f8851613a833226689b21e687ea0398d1e1629fde34585d269c4d1f15a8d1e34585f23698daa3aa8e963428cfa06a81265b793a25ca8206231824d347d1d249f928249c88c603289620818e7e093928a34199de3af81c23479f6934cc59a15a84ea5cc93ae0328e7e5d899de0708d2f0948d0a3aa8da617c42a30fb851618787e20cc84ea26b970a4e596f65c08986032898e25b89b21e687de1fa80e649d96fe5be814625886e2049993206a8b7633b8cf633e99d63b18eaa3a58c8631f8e2a3428daa24782520a885f126bc51a2558cae5ce93b63b580ca67781c2375461f0fb87e213a87e20cc83ee145861e29c856a34b9772263896e26c999e1e687ea56a859626b4d2f1f883320fb85161878a7215a82822618c2e1668d2e3b0898e25b89b21f787ea83381461788eca17c8d9e3b18d326d781265b788f65654ecb4a1927248b928223d89621b88d3668c8ebe0708e2e677891e1fd92893b0c59a261856a0a097325688ec22f78c1a2ec9f225d888aa8304d2f0fb87e20cc85161878a72166856a66785f23678ec6362874a5b985d23b24a735c2970229c8986263896e26c827616987de1fa92765bf9f325be461f13a851a34b861d3b2c58a77e4d2f15a8282255859a164973a5bb88b62f7a0b9187c61e15a895632b929625f90567d485f1146ccae5c245170fb83321f8851621b88761468cff30d9ff52dbdf3a17c451b14688de33f4a8736d8d2d146c51a8218b6e2a188ce8348ed632a93b25cd8eca5d94ed74ed973a5da8ecb0328e7f25781ca375c2527e19f69146c8e633f45170fb83321f8851a834851635e8dd639f970279e828237b8ed539fcdd6834897e32c97060a0856a37b95a61658ec9145c7e20fb851a834833239f9082145907e5cc970256893ae23180ca07f824e79f9f2d420e0862a1907f25b9f8d39fcdee39f507b032927d39fc7e20fb851a821899a8348a8625b89b21fa80e60518e7e4a4974a4ec80be04999b939fc14632a93b65cea0aa0328a8a2e199cd26bd29617c8daa3a58cfa813451b0fb83321f889ae3758e7e1468d7a5c09e7a0a08ed6141976d3b5cd7a5c095a2165898a30d89962d38c922fb8ec33b096e5146cc36265897e32c9706569828215a85963b284d214696e93b2d5a630d83fa17596ea3b0c8f63a3cd323b18e8d3abcb022804e8f36785f139fc3ee26b8dee3754e0f2d49cf5375ccfe35ec96e51e4cff33fa07a5db4cff32ca08d26bc3ee0cc87e226b8dd62658cfe5cc97365bd896e26c999e141828215a87de564927e5cb898a1659f0533fcdd626583ee0cc87e2383896e26c999e1f787ea33f898a09d8d7a5c192925d6974a1659f3135ec276262879a1418e1e) (ReplayFast.packedGroup 6 0x72fc74624ea07135cdcbe35c844e1119c6d72fdbfe72f847271959430a299415ccc8a62558d367b69a4e2a58e420ab924e1c189a525fc8a625787be04989a625f8e462458de22a5871a5cc8821861c1c6255a03b80ea031361c1261849ad9211c846361a035860c20686160570308251807c1266af565726096557e0cd0a2ff86a579fc96a8604dd722b8dd62084eb325782068154ea323280c279f484708488453a7c6f62514d876988d8535cdc061109bf1211c5aa79a44832088d72120482701e869329083411a2c94e807424b1fd868a3818e1a2a596523358ea20928692303468f07f9f821bf468b1fd8846209868e0928d0233596523ac86891a3c68e1a796523a78c0d298c95a2084a5f2988a5e227619f2538821866c8a622c88aa505619710492ad864cbc62f292b5863c206091618b184924d861c1fe5714e171f789b935cce1635c61831fa89b985fc206802c41216b8bce1d2a00a126617b19a87da1b5615b071a1597c8cd7a25b87ea2c49f227d05e872c49e8585dda4e0ad61730ac8d2a3644c4b312a13507cc97a2c48745079c1f200381e541ec0be41e616f1ef812625f616b7b6a089859c8ea2ab86c57c2cd9a34657332e79731334c2ca7c2882102cccd202c8001858cb8226c615f24989b1851e14631a615b1328245855dfe234061532d4a14f1f4878d852c09e49f61472df8c15850c06a196613f18289451a2c68a303613b03181a584dc94e2694c472d28785296ca5a311613322682e584bc0720d04b5b0568b5a1dc612b056819d849c15a0b1612384893aa22f9761848c8b222993ad845c8aa845611f7ea9f9a31981da83a611b2f284ce303611718481d239c61132398ed583fcc923258b1a163a0fe1dd608b09da089843c2760b2610b1a0889d841c15a79c61032569e9e6a8881983fcdfe35182cd83ecd1a7b69f56810e0420b160f77b682cd83cca3e192527730d89762369faa49da0d232460ef2c4a0eb2c28651833c9762eca0cd03dc0f604e4ca33138ca1839c66a1e160e30cc8c65244c9121c660df09d82b1425cb0a42560db1b88d99834c89a09860cf23c9399832c15a0b360c719894a5830c2e605ec16e05e803d82ecc067365e871f49e8582dcc4a26960ab30da0a32f58c91823caea3194b9b1068b99821c1266e7607f291865981ec7be269605f2268269393cdfa393604f8138821816d24e813ca9639189a5810c85e1db603716a82865bf602f1839e592d6c9160b14b572d68b566a5601769382ad7bfc8d225d8b121f98a6e18d9efd7f1dfc64a35ff730d9feb2fb85d63255fdf08184e68115e9b7f09e991e2c7da1e25fd3198815a7f49e995c8d7222085fd334286ad26dc8de26d5fb318381c220e424f217824d7e8c93a1d45f9f1c69f933798d255c6d71a0945f771739f517d6c0de00781dd7d4cc4e3255f3337e8d3d7c5c1ce7c55f2b0cc89457c9c06a01787557c8c93a1d3874601d86557c1c74603d807604e5f0324587157bfc7461d586ee7bac06e04e5ed37c482510e5c3961545ecf0a482e57acc02a07746b31ac9eab7ca88197a6cd3a37d8e95352ccba35247832b587821bd478b19a87897a4c3327d05e8f820833231b5e8b08184ca0935e7f08184e60935e73198876d193c06a1935e6728c8c1d08cc6ea251422b08c8229797c8e226c5cf707f82760b15b673909eda0b15aa33798e1139dc95a1848e764935a9b2339ff969cc60e20e5a6729e8c1d68fca3e19459df1b98785673c9161db594308981bd64edf2a1aa57332ba8c693b1cc363264e8325881ca81186123b14afb3a08af9271ccca271572728a86515c8df12090571f25988ce26c571b30088215c5cb4a5c4cc36324570f49d8c91529c6e21da528f25596f9421c892308505701f86513b1df124934ebf1b488923074ebb2f78c1d3adc66a1b143ef0fb94a53aac06201a883908ac22a00f4ea72a79e993a5c9824a34e93257a05d3a1c98a6504e7b2579f751b6c99a1b64e731fd9eb125fc97e7aa4e632928e79395c4c27994e3f11e90850cec7da0ce4e3b25f90552beca0a2be4db70dd9ecd0e4c2ea51742cf26282cd0d1c3060d1434f0c1834d0c2c30a0e4462b17e8629189c5fa189463317e8631209c7f6209476f260876d208c7f6208481b1fd881920ac7f620a42d726282d50b1c98a0b142d326282d1322c986322477b26087791ddc9821dd476b26087691dcc9821dc4d9736d8d9535dcdb635d4e273958e2534ace5634a4cc33ae8cc1379ce963794cfb3a58cf9333ceaa3334e233aa8ea535bceaa35b4dc73af8dc5378cebe3784d6b3af8d69358cebe3584d9b3b18e21362cec63624667366866538dcd9a3a44e333668e71370cd9a3704ce738f8ce532eceb632e4e2f3ad8e85338ceb633849c739889c5247ce3a2474e2b38c891d389ce362474e2338a891d371ce2e24748673898865333ce2221946673718665000ccce000434b0c183495bfc2120b2c98a0b256fb22f89a725f89a523dc98a)) (q (ReplayFast.packedGroup 6 0x1708ca18e2c7de5c76363237a3618e1cb521e35f330b49f328de4ae32b886f58e0c7a67a7637f2b6894578dde361c39b818dec7a61db61071ee86e28414e9b2338e9919cc60619c63771f7975d8dcc7ba06a636f33b81a58dac1c28a26367233a1ae8d05edf7b781a16a2cb4a1f78e166a289b1215c98a215478b61f878a62863172fb8c91215c6e205687a68c582c62158dc634d63631f589b18d7c5a616797f98c8cc368c88e1d8d6cbba7ea635737e8e118d4c6e27d58d9a21594a562dd8b660485a661858b716585b262d634f7838472757622f88b9d46777844e70f634b281835d2fdc9e627d8bf68c3607f12e84aa2f984294e0d38203191ed38ac08281f4b672d98c91333ccce38a621701ea2158d1c1b610a63432338e9a68fa2898cfcad20e7572721197f91adc6b65c9633b29187398cdd446184941d8cce332736612f290a12d8ccdc0e08e9a2121bc86e251632f2e7a04d050c0fe050632b0c9848919ec67a1e5632730d8c717afc7da7af5eef21d9eed244cc722ba89118c8d09631c62fb1f6a2f98c7c35629d631b02780e1097ceaa097624b16785965e5615b892a15a57863171b8815a0b19f321db491324089118c4c39e27383418c3c606201889d87bc3d20f384b9298e1ee29841bf08581bd834c876834630b8739ee62908c658c1c31e0c584b5856c59685663031fd895a3714fe73f88fe600f62ff3ee8fb600f5eab7aa86a58becb52839421f08780d609742df17182dd5b6c5c65b65ebf2d49ebd596cc36325965a21d9ed58bdc59a16494e5862c95a862615b164859a57244032588401837c2068564e7722a8e75573c5a2573604f253a04d0c0c46e0c04667255a0dd17fc5fe19962e7265a2e5195ca3e195406701983358bcc8e2426433b2658339816c8a6253a0598a2c8ce8a262ef25b9e5d18ec8d218e476b1ea86621da4783251810a1e062eb0a4899a310897a25162e7201860623c8bd622762e323389667e662df04c8f218b6e1d671384367095b4f2508c716d2db4e6d262d7005803204e62d308490d58b3c3226d083be6cb62cb22a8e91334c95e3345adb0499ad98accbee8ac62c73108945832c5b283262c31e6a16607ca2c21e887b645662c345b87aa45541f3180860a07c62bf8af8cb232b91c98afd14a32991518aec602182897a2c48751311c60a1818c45859c602181a16587dc94e87da1358adc8f220186062f7a2b3088889d8abc5720a082b18aad28e7a9a0318a9c1ce0718fe5312cc4a0b24cd30748276334629b15fa2998a8c6022d0629f04c82a98a6c1d22579a318a5d12e18491398a4d18e45a861246c628f142a1b53adc7da3ad628b25988398a1c1220499595195c8321954e7b22c8e798a0c006006814189fc7ba61d627b2d18b3a280627762b98a632998a989cce4684d626f6069812329981536dc31e0c685550c1c30636d626b32b919d01cc07288562675148cae512626328ba12d897ccae5b362370198341223c88a265888e266a23539ace2e39a625b5449516895cca65466253056996988ee23a57e624716c9779660e246660624f22d9871892c5a6168859a56b6247263899a0bd62435248cae52655cf16d85ae573623f495926a32b926d88ec5aa606623717883de12d62330248a520d16137229a13555fccae55f4e330d18a932a48cdf38c8d55117c8f23084303117846675e4137015862a3378135014c0520c0622f88b9c2e11c9d3588bc4461109c1d85fc4ca85f622b19887aa1db622745d917200f62230609665887cb921095d3f887846610e9d3d887dd561139de52d0c8d625d8bb27e64b0f2d086761e1464325c86e61f48b0e19087457cac97a7ca612b1e9a129799ca22799410706c810600f621b01a8a2a1af865174bc01200b8139748ca3628f8c696d3db4e75a83a66e05b4f0eb83a26c95b4b7719b4a0ee9d296d0db4e7489b420ea9b1d748c3b67485b4f6e29d720e99dcd6cbdb2e0eb83ba74b5b2f6d383a26cb621728e8341813c8a681356df5b7949d884c7423964c4b2298c49883c5723a4620b04981a987ccba287c62076bb83a26b9620304c81224a95d230f09d2185de17634d61ff03e9ee97b5c9762ee9ed67e661fb69382a987ddea60ad61f382681d287bce1a35d848987ac3aa70361e7733843671c618708188be86161e300a81ed877c0fa86b8139876df9a07b61d7875a1da750846e70661db11a846670e61d777a9c2e11f9d35808c8ae80861d32e88dd5873ca3a7b961cb01b81ed0afc96204c82b90aac2aa24182bd871c9762c28bba31961c31dca1bf23f89a586ec69e7a7570f01e808220e449f31c970e31b430f0c1830e127490b34f8dfa34e898a0568662333890a1db601734d8126258a01586dc8ca09161b37e69faa01f81dd154c92a24b855124fc1261ee819d225c7921e3889624f82e529bc8d229b61af01b807620e61ab0cc8c715c3cc36425970d869d64e3275fc77f1a045596cc965968c99868c93a1d142df0a482dd) (ReplayFast.packedGroup 6 0x280409b0ba88e6026a485365d99e47b88e23b5930a77c9289357cc362f58b667d98c65026c09a0b6493308184e60914887221880e24c82e61d1874e01d8179262c7ea2c4896e31c8c6a7c8893a910491307184ee80e438f487896e0b0898a09d82ee2398ed626c930a1e687de4c586e215f81ae244928906bd2aa4a2404f16586e225882762628d9a2478dc63468d463658df20ad9f6a19e9f2e148a0c6013811a06b81620e38cca35752ab4c286e235e92f6487896209d898a04ca3d2051858a3468a867b69f5679da0c64aaa0624ca85ba169995a31f891d244c1322448146655599b35e92f647b88c607f898a25b8f2e3ca9f2e34f8d4637ea40e4c99e5e1fa87de4c2931613ba0c6198a3224ca8c826668865903cf2e3ca8caa8c89329244c132258a3ba3468d263668de630a891189fccaa37b932977cc236079921e07181321be81464b884ee6b35d7b32a9325750c1c60aa5a3f1308e8e5bf4eab3aa9a3d70ec9663aaa341288ca223055c3308b9c1b0bf82d94e0c56a9034c9f2f58c9d499d38249980ca02f92f54e0d3825045b431c0869a18a47c71d887c5626e27e4b9447b61d87ae6264473006800a038444711184726d084761109c39111dc1a1119d7a1159d39111c44611e9d41706dc1a708844a7095b4311c9c321149c5111cc47e11c844e77c5b2f006800a0365b176d09b2e0f183b26c54ce705a8ce6357618f1698e854dcc4d686346732319371035c8ee19c803e03586c97b4ded286264af7d59eda09da4158ebc9623a6a2e2070860e8eb82a9865e1964b262131bc8795087c00600781ee08741b306c829d041e212068409b09a8262026806204164ab203880207b425f23681da09764a77eaa4a32e48421927c28608485aa0b5602725da1c68098c6584ce09a0748e1a783ca860aa5deb1e0a1312b7cade0e7443310c9d4277c845a77a443310c9d7a10d9e0d10cc4321109d5d677cbda2f48a026a599dd920cb4a82a631314ca48210a802a8c45c1f7078456757610b7229bf22059c75281ca06842649b13c9e61128cbce12864970718e85810df567b6a041924cb6282563378cd942d923c1b2077648b1eca4521dd82d339082d1921c21a0ba82e1920c00e00285320e789ee10a647f1a7862991edc3e7138476707620f0a0a20d91dc1ca1a364730728e8519ec28616582cd05fc17e19e646f42ba46b0888bde8c1646713085f1918caae1df641b7d9a3d5613d84e16c8596628584f60285a6613624b1f98aae2c48b89870d8da32b98710b4c2d20b388529064b5b7d59eda2d6477734fa1c237e884a1dd615b892a159867c8a686741bf0a581bd862c8aa862421f23b821d81be08281b424b2318249877c802877611f25da11d242c7ae24246b322a86b13a0c8b23a0572322c97213b2c79e3b2645f2c68c89915c8b61f0815a915645b1ba8ae5421c87242163cb16785a65fc4773056a3ca1dc6457198a1bd307caa630764531ec99cd913c5ba12e8352038644b2ab8c153a5c7b205688b638e8662390a1be7d58e955a7c7b2647526749980c25a7644714984b95aac0c25aa467b1b9867990fc8a690f644328f8745677caa630559cf7d59eda05682d20b3885e673487f26486e61f4887e6774aa32aa8aa2280613f201a13d90fcb9e867476b2c6876990ed2d690dc7b261b47ab1f087aa4b760a72c4a0a590ccb121f9874506fc41606f642f1b9878d90ac6e621f8795853c6e61f4874d2c3c6e6853464320089921b987d22c38641191c64620e6387053a385909c6e68be6423053a1531b9a1512d6c15a2d6885e1dd641f030814986fcd3e7b68dfa390a1be1db637f1ec89522698e427b69f56905607b254a079190c6428df641b24189a5905c6e2810c15a81061c334f9eda37e8e42870468b0738689604c576604489f30da31519dc67622764137a986653a7c29e3a7605f21da05d0e5c29a0e5803d903c5760fb640b0728821901c1160aa640300480360775ef715da3b928ddfaa21088d27bd465b28d86598ffc4fe13e93798fed68e32996958fdc3aa729465701f86555c9d7266184d5738d8d5568fc83a68f9fa98fcc07a0cd608f2e7a08d8fbc21216782d118fc8ee076863d8fac31e0c584bd892c5a689263e75bc88767db63e309d81c61a34b9b2ea8b998f7c1ce55863db0c7831a15263d730da0718f4c5828ee63cf198879e1aa42bb04582b98f2cdfe35182c58f1df8682c461b18689c58f0df3a0ad63bf23f82b58eec96204c82b57b7dede0b360cb0a1a0c98edc1220ad6357184a35683163b386b813d18fc63e3aaa1ae5c38085324da8a2d287de249892a1e1889232460c71e7a0c58ebc6e27e487158eac1c27cf487f21f89458e9c50a1a363a31ba839a2b960f783d8d9d2b5c9462b586f58dac60e8da60fb05686e283e82b58e6c8ae2e8a3998e7c1267e784018e6c276074857e81263971989f31891c5b689163578d588ae25688198e4cbf24e45f3305686e27cc638f3aa8265328cbee)))) (q (q (q (ReplayFast.packedGroup 6 0x1bb9e5e11c426b0248cdd085c3aa0f09aee2ba832202b82167039c166fe806e09a814604e802a1bb846a07b874620b9cb509ac06e051813a1cd802a07b81de236826a7e682228878436727465736f8af5085c3aa0f09aee02b8aea7059bfa0858a4665d421701d883219581ee07982167ad5c170c88466703dc6a0ea9ca1034cdc233680d1702e4ea6bd9aee0ec9b09661dc6272083b271b597772d83aa74456eb65d83aa66152fb87a9bf9301cc060efa3f5301dcb20e89ced28bca4e33740830208a2e0e982a60f09cb23179cb6291c46a7284083020a1ce0199a220ed9a0d28bc2a671883b67208a2e2df9c7d28bca7a0ed8a46720408302082a628b83b60e98c067204e2b4be92d632b9301301cb7e71f8a473178a467224a2f0209c620f09cb20a98c5e28b4c031c181964bc4a472ff873928bdcb60209c620f09cb27288c022df873b3058a350a9c2a671883ba72942a70eb83a671b4083020a4ea88582a60eb808202b9c0693c825a82e40830a9808228ba3f21ce8c5e205def2305473b35483b67038e2a73fa4de74442a78fc9ca20a98a2e38a9caa02b9bfa096823a1ce8c5e5ba9cb51cece2a3548a450a9e4ea885a4f272980ae6fe825a0a9408328b80ae0209c0a1ce9ca62059cb62099bfa096a4f20a9c2a608ea4d9205dc0a72880827028b7e72b8c0628d473b38a9caa2df9cae28e80ae1ce8c5e6fe825a7289cb6205823a3019441702c0822df8a3a28b8e2a02b83ae7379c167409cfa1ce9c0a0969cd208e8c068cc5cdf2df8c5e28da33a73a5c170208a2e8859cde7059c023008a358ccd42a04a91f1737c0ae937825a737a0bb08e9cc7731812a04c91cd731d1e604893495bac8163cb812a5084a4702b825a72c9bfa72d9ca272a823a1c38816508408328b96ea7bc8082291a3f202b9cc5020def202b873a0d08082731dcc60ed9bfa72d846e7285cc7096a0ba744a33273f9c0e20594415bac8265baa4e20ed9cda703843a73164e36fe9ca210e9c9d28bca2e2ec8a369389ef293b83b672b8c0a72864ef7428c0a73664e33179ef293da33b302a4f128de4e2048812a5504a2f28ba33a28da4e1939dd0a1a79cfd28dc8d625d8a358cec12a9394a3728da33a7e664e725d8a361ce8a4618e9f9a2d098c623680c250a4a2f93ba4e628b64f772b83ae73a64f372883ae7324a2f1ce8a2e28ea0b9939c3b672d873a28ba4e593bc97628d60bb744a0ba74264eb93a9cb20eb9ced93ac3c60ed9ca5939dca23019cad938d30e04c9225937c8163cb812204a9539936d1ce04a93498efd5468d3961a936942e32c990625b88e626ca4e24c4879a1f798f25d3a043056827604881a233b8cf28109a4e8ef64db8d3961a08d8cb2641a39a63f88ce25b9f8e8d3e4da4c4974e937942e55181c6938850a04882aa3489fc28d364e3160974d8d3e34e09464df667a4db32c99051b6c17a1b6634f0308d7a632625f16582868d360e723787d6857a0e502de25e5b540b302d80b1935c2fe0bd821a7b34e8725781ca165856a3a164d303087ae06764cf16584da3a3a0350b5c2122f385b60b5575723c9755932c7420684cff1718cfd931c1ca493472725d880241d8bb22d08c6601f872683a64c32ec88d64265f532f59f5192fc95e90264bb07184de0aa612b049a4ae33ba12932eccba36e863192dc95e07282ad92cc8ea426649379582a925fc1260aa855e25f648725881268e0647f1719ecd7c2c98625787f60a0851a30b9f09838c976251472f239896e26c8bb22d09076076a0be3058bda1ad8a2a1cba0e191ededa84364171e9a41583ec27604987a683e644392b8d19903c8a63a4634f13b81ce1a362b328a8c111b5c8ea1b5409b086809989fc31e0c584a980eca1291f4cdf0d18cde2a35f231b8a4921db5f1f1739f71797c97218d874577cc7b684d5ddf8b9915175ec50207280ca7b4410f5638ad2043839d74ec18a0905d3716785965e45a670c7831a156480b20284290b5c90a0b5599b3708cda03357231a781355c5c9968ac532b25b89b14c9cb4a82853232319371243c66226088c61fd81ca25797220908b9e3408d0e5949eca2f09a665d148fb081a0de071857e3408d065949a4e24388fa0ac4d9783188b62548d954c5c8b207f8276074a4961a38462334437b0de836e746530b767836275a4e3f91e8e3e8d3444b112846211dc47674d52f711284314b8d2e210f846a74e52e3751845277746b31ee86121ac52c72579f1d4aac57e2559a31357c96e357523f161a3b9487da9e153806207b4f2f06b92e13cac8763874e4f12e84b22bf8e660d4800e03882650e3d0962da971106bc38e06b93223cb8f2a32b8cb24ca93262f597125c59f669068b1a4c5853a4c287a24bd88b68318d9739389a50e3c1ae4c8895648741af4aa932a4b1921e15a8d9648f896e0e39e7e6a2965e4c581ae66652c74b1a0ae4ca92ab4aa9f3675e52ab365838e48f4d5f357a2ed365cd9689f93254a2de6a855a0dd47bc232) (ReplayFast.packedGroup 6 0x6fec4ee6fe5b1313b81ce82c4faf1be82161b18fad5cbe44225246c7238947a1fb8aae7d3896630588921b14faf0859b1252a9e9a1e687de3eb972d7a6e2ee0855b136c4823e08594b27a0c7de8bb5b131eea10637f8742056a13a1f855a728182165dd95a66c49766259971e51e87de1fa97364a4975a5d2a1060568dfe35194be0fb827616982cd591c8c65915b13281977608592920fb85a625b8d7a5cd94be2579aa64ec88e63b589b25d2879a1f78126184975a8e099ce3775aa725781ca169a18e17b9b116a2cd2633ea209528ceca04994bd527c15a1eb866207f9e9a19c545b0499aa5281ca060fb4c275c38691281c21625b8c7a2818c2608f8d7a6a294aa52c92027a0999e239945a3b5815a52ba10637f8d468fb867a527a0625285e8325b9a8a52c8d7a52a92024cf80c237b933e48082ee516a3e6056858e7a04f2b25b8f2a7e35eab257a03d3ecc962049827685d88f5309c21625b94be6a2975a37b95a630989b23b5879a5d292923ebe4ae0568cee8254c27085887623388e67db97664ec858e28fdb1217b973d281c21608f8c268bc8fb23eb9f651b1c6c61b58a3e85040ab02a8a057a1c8aa184879e1989ea9744c4d63ac5d0309d8e7973ec012900a34173ac03a00581de8d046b75c78e9a8b8807e1fa86b5737c5720a0a1721d25cb708695a90b2c276199993e0b24d132f38c2e1d28d123225caf25e9e85725dc960df9c5d0b4c15a915a4520b454bb2f68a9e308421708594b972adfe279b42170fb821632b8c2708f94c10d3c9762008b422ec90763058c261808a2a01fa4022228bda2f4a48e28083320d35ca7132a185727c7c28cb5c632788bf210a84b1705c0627d65c0f25d88d62ec9399085c3ee2d382152cac8122ca42170858cb282a823e52f4a5b2898a59427c4d6427421737b82154ebdf8237d509f0818b571469f8681142172d5976e82b9ff60854b57428909e82a8b564eb55a3012a0394ebcbd682b8c2682fa1224eb95a20fb5c0b2f58ead5d8c1de20e4c970de9a390b1c2c639088522694a5b2f58c9e2968c955c0c6123b255a35c095a289797616fec1ce7b45b1309d88b291d54bb08f94b96c3c8ea2aba1796c1c8be837464325c86416bbcb422ec89767489e8d698da6280d429f00c803a0a7a13d6bac74a0a085723648d2a4b15a272e79f791acc0c61ac5a0f0749a0d1acc95a1ac5a1f8738d5231a5a1b02f8d8d683c95e87459e383d85f1666c956071828215c8d8d65bc7ea5c7573f257a47141fc96283e490f030890d38dcbce084859e1588c2e104a00d1a3c2761a34e330bb9a9936fc8c22424ceb2d8876d127c97630d849d339c7ee5c74cdf08188c62444b2b07381c652d4abb1e8928d293c95226948fb231882f19888f91cdc7de5cf4723238907d1b0c2127cc434f2b28c65085d6e656888465c0405b0858dbe0ed834e6b9805a71d8aea661997265b80d10dbc0f21d88ce60c2426b293837209a434f0168dbe0cf83b67be9afd0c1c73205142572928e3105aca521d8816a2ca8e3633a423b355834d034c076051858a04e873e31080f9016c2560168cde36f82160c19c0e71f86c26fc823a0349c5e0f89bba0db8b8671e436f022804a286869a6d0819266640d36fc823a0ed9ae60128a1a023836e1c89c7a1a680d26d047236fc997265b843a7198aba05187221cd8c5a20c894600385362bf46c3085830636f83b66b98cde01b86c265c860e20b81ee23689767e68c5a877482f01b81de1b0c02a04e43070168dbe0ed9ef27be9b05095c05a36f83b6095806666ba26268742570859a0a085805a71f8dbe0ed9ae629186c2017860e2ba814604e810220b405b337860e36f83b6085805a1a1869e1a58306678996e65c9ae66829c7a01b814604e8736006802a037825620ca1d9678c82601e806666b9a1a051813a1cd802a07b81de38bc8da7e64307016869e08583066fc806667843070858dbe0ed83066b9805a1a79a0a0179c0e65c996e33788322aec46e7224307016869e3548306019846e68443070199a25016c05a7be83052a4c09e852835e0388222804430736f805a28683b62ae8d520cd80666c4807a66b9abe18b8dba3538e2e0c19aea0f783e66be8e626c346270dd9c91016cdbe0ed82166b981460858dbe0ed9ae62a49c5e28686fa0f783e671c9c86683862a189804201688126fca1e204e5a0f2ae997736e8e2e3984a930858a9268292fb0dd92f92a4c21636f9c6a0ed9ae60178a4e0dc8a927b880f66ee4a932868a915bac05e03d52fb293869e2868e332a48305337caea0858cde6614dbf72882167188d5272d833601e846e6fe4cdf7be9c0918bc05a18b434b0238a4e0dd83492bdc36a293809238c44731af8471291c05e11c813920ccc5a31880fa04e42170c89c0e2ba821611992f920bc97a1d142170ea83c26bb8216683805e65e8aea5ba8c06051813a00a81ee077897223680fa20b87323169f9920bc3aa0f09aee0859a0e0178aea04e8146)) (q (ReplayFast.packedGroup 6 0x22c867203086123439eca8f351b31fba165467d1923c84abb46785122ae91b2263896e0a78c3645b8e863ff51b346c915a3a18fed46cdf7e7b68e4246c91328b0928d46cc28616581fe52d4a4f1e88a4d2aec4de46786024148c362d0899640c85123ea829e146896e25e9a4e40e90263918ab9467c23632b919a1c89039466c2361c88cae3fb9aa6456519726086024558b421b8a30245751932388ed545bc6022d091b1456c6022d091a544cc602005803a00c80262d08fe5176c01600e8032009a2fe1769f7143fc4d62d550c71048592778502b180801600e81de8a24fdf09d9f8a82c4f872f794bd3c9cc42566494b2358bde8c344df3f7913240a8f8618084de46588be32b8cb2255919e4668b428b091925be81ca3918e4a6939fc27da937243fa06243144df44c902a3e1860a201898e528896e35e915a567919a1428caa4678c36251827207c916e3c980c2137894907cc7ea07c559f35e915a40a8f86180801600c80262388b423b5919245b813e3c980de049861203099c540ad132180959e465898e597919e5b6902a3f78caa466a2b62d090c68a691915b6d65e467959e465898e239821a8c396da4318bde4668caa44c56db597959e46582ea239821a263848e7cd8bf5597d59e46588e659782ea5bc565f1818806567919623997164318fde44c902a56ac27616795a715f9a3d567d1321808fde567919a56990c632b919e8b98b4208691928a69029569d59e46688f244c8806181971689a559f32c9131566c99a0a4a13d565cc360a75593875a2da10e844e75754bf26388e28c354b78b08c49301cc0666154b309d973282254af2f794ab266822e8c354a318081c2072a28a46453b325d88394eac276805a10d4e9db1a6cf83aa6db53a304189a52ccc92e6d34b2f0169cd9270cb2e2708b314e7d63e642907e647533f255a2a94a4e3c60aa528725d905a7e686022804a0f04c81224c4416b2ad816918bca0e1a7862d48bc57209b81d2246520319886121b8a3ce7fb876d474cde61c54e730a088c618481260728e71424e2a22359aed423c4ca41ec1c6700500b74f9c493dacbb231b4f673468d227d59fc21db885e8a34ecb060a15139dc0c26fe4c0b22aa20d281c2061049f5d206cbe610684b11f8c14e59947371e9a129193e1e6730421708696d9040c10220682161938a0635e9739193c10228183ee32a94c2085896e0408a060fb87e232a975e1f789b221aa38a5da8736142864e4a581ca08d80c20bb9ed239f974e5c28b2b1b9a2e91cdc7e20408a06085896e2ca8102281821623989b20fb8caa8dd464f1f88216193896e085965e30289b9193c21625b82166a687e21a189ba79f8e16051873652c92865d4812618480c266b864e6bf4c0b08587de4e949b703088c207f9fd2302949d1f8c3ee48087ae1f8866204088c226d80c21aa8dda3358a0632a850a69094c126dd2023da87e204088c2281821639d81c23d988e626d94c225881269218eca37780ae7d582668419cb53d9c1022818b2939dc1022818f6639d8b2a0859a9a0408a060ba83ee32a95a939dc7ae3da87e219881022308a0626d94c239d9769401d24e6a8a48539dce760498bfe8404f6b0408a063da8b293d9c7ae28189b653093b609d972e3da47e3040881a3d9821618387e28a281c228194c20fb8a060859296049896204084f215fa0fa0aa95aa348999e7f0a0564ed4f6708587e22338f6526dc81a04047e30408a0626d87e220694c126dc1022818f6a18489b53dac2162398f670408a060fb8caa3b5a3bd1f8c10228187e22cac81a4ed47e30408a061f889b75da881b32a83ed1f8c60e184881a03287e1206c1022818216206879a0fb8caa8ef8b122628756157811684c481b04081ca25788c220697463028bfe0949f12902481b3738dda2a58cd65c64103085881a2ca89b60ba83ee4ec94be4a4896e51e973623180c23d9974a3b587ea2c4886a23397660728f6a5d687ae1988fae18387561d1810204e805e01b99fd3ebc95e231993a9314f6b2579cae1b9860e8ba881e5c14f672068b2a08589b60ba93b24a4896e51e973603088c652f86fa04989621ee81463d98eca5d687de8e299ca1939b9d3d9c21620689b61be81462ca929252f81260ba93b20fb896e51e9736030860e18497668a29c1613b99b926dc81a085999e2068b2a0859a9a5d993b222c896e38589b679f92925d697365d280c225686125284b2b085999e3d98b2a1adcbb21ad8c152cac3ee08588e23b586c61f8823e14094ae52a94b641e8b2a7b44f67085a2ee1f7879a25b88e23b586c64e891d24e78f6a3d993a64cf8126703939a4ea8b9e18488aa840481b5698fae08588e23b586c6564959640290068bb896e4e69c0e1e687de2e7959e48b959a256861222a86e2198881a8408e063849f567b2a37a062a3cd3ebc2162388fae3b594ba1b19092423972a25b939a7038bae6a583322e797422c088aa31c855e52b82763a44faf3eb920308f9201) (ReplayFast.packedGroup 6 0x2588126100a0fa30b8d1a41290727d58d9a8d482ea1db87fa1ff99666588b222c780de3e6815228680b264c4ab307c828215a8aea2ac879a418917e3d186e2258a39d418c1f23e18aea0a0856a3db81013e1ccaa4634ab32ba81f20a0856a25b932a04089ba23982ee3db8ab245f4f6f1b8879e258a3ba04c9f9d376ccaa3d54ab332aa34d242c2ba09081ea13791662428caa45a490b3f48f1e15a81f2455896283e90226678f7e3f4927273a94a10b4c80618188da5c542bb09081ea0ae824207a84de0b48f460908cb232a903a4709ff621190d50b4c2d232c8caa458903a4708c3623086621eb85960a1815a0b3a0fe2f08bee8b489090b4d1ba41291661ec85960b442bb0ae91ba1b2cdee8af42bb32c8caa37b91c1090c1ea137860200589e6275802645290623c682421b291260388ab21eb8a8a031a0926a49a8e3768d0a3358e4a3db91420ae8e393dbc6021faa2966a6a28a0ba81c23de850e09446cb0908dee3db40db03686c93dbc1ea8af8d7a450424340782863c681ea45285121378c4a45088ba8afa37e2658c36090912d312d0623c684de3f281f244b87360318d7a449494b25b959520fc99e0bc461b265896e30d999e0a746170548156185861910bcc3625b8dee0a742bb2558fc9090c97a0a741eb00e851227d842a0ae883e00589d60908f96456881222c81ce07a8fee0a085728128b9e0d08e25090c4de31287b220f86022d082423e3894e3d78282074857225242431378c4a1ec82ba090842e8aa8fc939cc41270b4e27564a1d610f84527074c4b0908f192aece42293494b695a135247cb4207b4857040a2ce6c5447710c885611d92e1215c43211892e120fc24213782ba20f8f1a215901e0869dde3f286022d09aea44e485745087b223c860218185aa0b491262aba1661f986d244b8fca02b873520fc8f20ae824213780320098f1a42ca2b652b901e06182f6894477382da10d119c46672e45b31808ab910bc42e3fb895e456442f255894e44c42bb09084de0ae8f1a10b8e72407442f263a2b642c851226086020b08286056a49e3518b4225b8fca0a7913a30a87f6257891e1b8842d0b5c15a51642bb09082ba40782d610bd19244b42d7144902a44e8f7a3f281ca23894ae42c803a27d842e00581e200c86fa3c6813e04984126b242bb09084de0aea2ee1e68f7a3c686022d0913a25681fe1b882860b5877230a8c2e2c6a0a245442d707f88550aec2c226385121808b4225b82ba3b78f2e0a78eea30d895e3d585b24c542bb1808b420a184de005803a00c802607c8f8288981fe8498fda34d895e20f424318082420ae8c4a0a1894a0b58e263db8b423e18f8e07d9f2e1588d3669392c63d74e270b5894a26382ba31284de180801600e8032009a2b62d0a2fe4338f0215a895e83e81f243042d713782ba312894a26382861448602005803a00c80263898b4225b829e30d919e056919246ca226463915622a82d5389c98e0a1851223d8e2630a896e0a74e2746c86e21be82862608d3634fa3024658dfa44ca10615a89623cb86028a281c268c8ee9252c2ba312894a3fb856a0908f960a18596137803200982f60618f3605682ce65a9eda8ad8d9e435906e13485f10aec94a09084de41985da39c91c230b899a8ad90d62608fee0a082ba45e86e2258874a1308d92802885a38942bb0ae8fed48be2d68ae42bb0a0856a1d28d9234a915a8ae895e07482b941cc9821be86e22588402049813e346994a36650673e5919246c902a3d78ede3e08f7e3e3856a0a084021848f633498de69214e730ba9f35312c94a137903a180919246c90264088ef23ea8962049856a0a082b63498de692186122aecb4240c494b2528aba32b82a24144abb2ae8512165828632ba2c231282a245b4c4b00589f600e89d6312a13607d8212391a2e64398a968ad8bde82f842a0d090722e784ea867999611399912aec2422528f620a18596180a2c22d08cae3e38fa23129f7208485d63db494b266824232b908245b8ffe3e8a2c28ada1364398e4239185923629a4e48b45db086a2e5090c4de2ae8e72266824207d88522188206176906643594ae25288ea4699162257881e184917a1468d2633e8d1a7d2856a0a08e7a2e7927281ca2ba4708c2a045859a7c28c8a3cd876693450672ae84de39c824208185da07d8cae419851a6938e468b0a135419c99a45b8bd68c388d649c90cd090c24244c82421378aba39c915a22f8956244505f693a3d1090c4de2ae8e7222c905e12394ae23a85da14681ca2578b563489a4e20785027f08e46090906e419869a84d45db3fb8cae1768ffd417c8b220484de2ae8e72005803a00c80264178fee8bf84d68b0a1363929fc28a98245417cb5613585024174e7308d902a23894ae46491b23f98e72528d15e42790b939cce7208184d65284e734338f0239c90c1528c28215a801600e80320098b563cba22610086737e186713f9c01600e8032009a2fe3f98eea3f68fd208184d6))) (q (q (ReplayFast.packedGroup 6 0x368bfa1b2419f02c900e40780da32aa0ae41440db06b81e2036819e3ea91b246490263bc8126005803204f8ef24088602005802640080e203199c618485b1078c1e217082ae0b591510abc19e25b81e206780da23889b21e686d244e85c226381ae137801600e803200981863c6815a0b487223f281ee09ca2b625781d242c85b66ed99ce151852e3469bae6ec82ae0eb81011b4e2a203645c307880b243b41e3036819e07881ae263a2b61c842d3263860a201896e8b141e3036819e02c84de07882d242a42d770280d90b4c2d282b90e50b4d19243091b242e8f02169815a8418dfe3518fba09d82cd078c19e03680b2137821216781e246491b243e90f28e58f09078c19e03684de0789e7634d9a4e09d82d2467a3d204042d38bb879a04082bb160a041078c59e067898e03684de182880625b8c422518eea09c96fe34f8dfa46491b23f6a1063f4419f06b819e03680b2443903a07891c245082ba17090d6456a29a3fb42bb06780b244380da0789f5247041e3067914206781ae40e80da3fb82ba07890d50aec19e06b903a03685a602c910e0ae919a3e542bb16ea2b666884ea41b41e38a6915906bc19e03680b2005860a2018032275899a0b481ae4438f360788f96176a2b647090d61688fee8ba917a04f812617190a241b83420c99b21078c19e06b80b244380da08d82fe3fb82363cd8016182880600e80324568812072a2ea078917a04fa01d06bc2d203680b2137801600e88e252b86d20ba902a07881ae0ae82d623894ae137801600c919246c813e3f99082180918e8a481c66b642d73e89f1e3dc42bb23894ae0ba81ae40a860200580320b58f723d78f8e46491b204f8f823df87a604986120ae9b9d0b5d02a23894ae1fc91920b547f323894ae06b801600e902a078860200c87f2433919246c81ca04f90c236190b91fcc8e252b81ae08184d62f3902a260801600c802646491b204f80de1fc91767ee915d1fcc2061358bce26087f622ca0463409652198873643c41af40a8f0206b8ede3ba919e135820646c8e823c7473725b8f251b4df3603642d746c8fe50b4c0da0b486020058032009919246c813e3c6912e4498fca04982d60ba8f7a40a80de030a29667142d73c6912e04986026a6a2966bf42d30679141090c8b68319f562ae419f48b80da0b4802600c8186090899e137860218182d61fc88ea2ab86d202b819e05685b240987b23eaa1363968742882419f1ec873640985b225488a63ea89a60498e5a1d0819d1cdc6022d087b220791321cd9175207e136396874206942d71eca1660b5815a6ef899e0bd42d7180801600c902616c9022184813e8218fa90b4c0da48b82d213782421ec899e18086060b5912e2548b4244e8fca22981262698e463968de21d0a4868a5912623a8aae1b480ae067814e1ddc5c60b7e4d60b742d7036922e1808b4209082d613787b21818cae45b918e3ffa1363918e5a3788742921a29223a8aae1b480ae88242d77c782d342080b24478cae43b42433c884de3c682423bc87a21808b423cba1363919a4e3ba82768f48ef9090c0b23c29f1e3d58cae3c641eb0729371036c0b244584de07a80da09042bb26a8f25036cf463e68ff6005803200981f2036917e04f916603781261e980c267299ae26a8f260bb424302c9116090904a0ae814e0b781ea0bf42bb090904a3d191ba13780b2445860a201a2ea3fda09e45f42433d181ea3e691ba13787b205681fe3fd82766d9928d07ac0b244584de00c802609081860ae904a0bd91ba3fd89563d187b20569bbe07a82d23a587e645942d33d187b20568ff60b18b1a09d8852217821286f90de0b38ca232191c90b1c95609d87b205687762d682c507acff63d1801600c81ea45f42bb3d1824241284de4528ff607c917e258a0fa16090a5090c0b2445824233f91b9090c0b2445824282b91c9090ccae45241eb04f82d502cc1ea02c824232c82d20ae856a0a0881e2578d7a43584da1648f3617c8da269382b604890a1207cd7a0a0856a180860a43591a613685923cd85f23689a4e100917a25ca4310aec2ba32c82d235e881e2fb89963e588de23491a63a1927240e48df232850a0a086028c394aa07d903a2d585968e991a607093b1036c602005860600988de1fb80d9207cd7a186ccaa47042d335e8fed0aec80618188ee5c58caa32c8d7a47041eb02c824207a84de0b491ba3fd828215a82ba46b8f461eca1f604890a50b4cd7a02c42bb0ae8d7a46e42bb23482ba1808ff6255897620e9f9a0708b9e7da8d2235b8e5643782d28af42bb2348602005803a25d976102cc24207a84de0ae890a02c8ff620781f2263851225b8c36186829e1ca8f5e73a8fe5207ccaa3ff442f184881d02cc0b2263851210b40b307c8ab202c8f8607c8dda258828215a8602100a0fa3498de632aa486414a2928a288ce0708eda7c38fa13b6c50a17dc0c236340b3005803204f828215a8662260860217d80263b6917e3d191ca1b8879e) (ReplayFast.packedGroup 4 0xd584b916cc5828ed453f08482c9137dd522ff9d5d119c32668a9d520dd9d150b4c97219142af7b98336273800a0e741af286865618c419f1138465036dc5e723843672440b343290ce32b8cb25fc97ee9069f6682a8bd65f38b1a2d2853a5f787a236597b900cc0b200c819e03684de3f2827648b914244b8f1a22ea37d02cc19e312803302c8c4206782c203684de005803206b896e0b481f235e82720ab813e151879a040858216c82ba3c88f1e3db8aea31c8c6614f869213c93a516cc1228b7454725b89ba4ca88e60bb42af32aa0ae3ff41af03681ae32c861906be0ae02cc19e0b080da02c90ee06b910e2638caa252911d06bc0b243b8cb2036419f02c854643b82ae02c854606b910e036819e16c8fc23dc90ee142899a182880625b902a30d872a441894642a895e07282727f78eb23418b9e6939fa67de45b332a911d151c1ae0ab854606780da450a0663fb8f9607891a6072860a201a2ea45e88ca43589323419a4e42885828a745471cd819d0b5c89a7dd42af067899a0368bfa08682ae0b585462398d1e2fd45470b581ae036861a45042d737b819d0abc19e06b80b244388e60ba96f202c911e0368caa43b41af06b819d078c9763c941af)) (q (ReplayFast.packedGroup 3 0xc0ce3e1168302708846a714443311892e210c447715182f5118d2f611d445b38f83021168462709416b02481691f1c9321a68cbe38087c505ac0ee05a4b4b192a0f28ac4aeb7a080312b8c95e4c5483f0b0883d2aec95a7a14ab316b8d1126ec4c238d49ab22ca4c5254c8ce70e494b48ba41924cca1a6d0490b056a48923bc8b292f48df25b8e151cdcc521cd41130448ae1234cc4600c485f00ca06d0d6e27e0d6481f260a351201c8da84747f3264a4291dcc8be82c47372f98b991b4c4f28ff46cb259a365195c5a6891464764f840118ccbda299845d186c9561dc45c3) (ReplayFast.packedGroup 1 0x92a486f21a886d1f1c1921f1416b06381691f1c7021f1445b11698910c0c3021498e252d5c8aa800493339d983d118c69a300445b8ef9909))))) (ReplayFast.packedGroup 0 0x6b01a8659248c92221aa1612e6c06e))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,7316170302288301060),(12,105667),(19,39643335204720440507555951598386717),(20,10280714513697293),(22,22859012653),(25,84617),(26,16315023723145),(28,62212749),(32,14041632233997),(38,7929840842391193),(41,4439367835568381575),(42,2272956331818542517910),(44,7471606868771382),(45,8953903037055528),(52,15283961297549),(53,984109663875323186975876),(54,12254390075430),(57,52506761),(58,66972831),(61,37558916),(62,8811378329066123),(64,44),(65,24268717169676),(67,4511953608862430379),(68,27702433451),(77,923708835992394799626),(80,27425315460),(81,104589),(82,27952979976),(90,3912966606691853),(94,6836922119429764),(95,31998188167),(103,23932717589),(107,3842392116464132),(108,12803069782666),(111,12875144177811),(120,28639590047),(121,55652501),(122,5047133657292880409),(124,59087555),(133,25140739737),(135,14595548852871),(138,6838365632402564),(140,4511883240118262426),(142,25233752346118),(143,22557),(144,7572182309449),(146,293118359199224309131521044),(147,9857681042977288),(148,19248976242696),(149,2003299475243683337),(150,21515020424),(151,7755220623109253),(154,4229353632452111),(155,11056284949048861),(166,6838640511356036),(167,8811378325157022),(168,130809),(169,6626366317419021),(170,19524392069132),(171,48846501),(174,1443935918967503377),(175,5118802502559740948),(177,3876957330356753),(178,1749582213826227220),(179,19662099985422),(180,14872049166469),(181,34274623127),(182,13078217176214),(183,15418713259662),(184,13078217174158),(185,13078081645710),(192,16793237014676),(193,54889101),(194,20492646372874),(195,10915271776421398),(204,17279518606498),(205,84612),(206,34279888073),(207,101029),(208,59853444),(209,20217226874374),(210,20217633197577),(211,65383064),(214,1144975072032787807147140),(215,30917873286),(219,1025706676258529615366),(222,3392558803611570697),(227,34287748258),(228,7927568107846684),(229,1182384384255812207971460),(231,31455794826),(251,32812),(254,130750),(256,9997661133616145),(263,25012299410),(264,32529542323),(265,32528492178),(266,32529540754),(267,435270907101345798175257),(268,32798500004),(273,16792832002196),(274,23933807165),(278,17488086629452),(279,33484820633),(280,7191366691199497),(281,4185192348229065257),(284,31324444297),(285,54608542),(286,4042487003575779345),(288,1071571583011993445396),(295,17552105896098),(296,5588936221332884502),(297,31858448013),(298,25549431974),(299,25549431979),(311,8600951751733284),(325,14864921996309),(326,9998211568384537),(334,33484826825),(335,1749582217047980564),(337,59089054),(338,13081982624938),(339,17135753573000),(340,15212555105962),(364,5119330611738457105),(368,16936045473430),(374,17556937981593),(381,435132105418929525237777),(383,14327059314675206),(389,72387552851818996855695739462159),(390,1750498386051349014),(391,1533796807164049945),(393,5851614990586377),(394,11406618723912196),(395,11407790846519817),(396,33480855193),(398,60140233),(399,15146926027397),(400,3844364161122124954),(401,10103214249882641),(402,15696548434117),(403,13080634409022),(404,15695473642116),(405,12806283623967),(407,8735306825245),(409,9999035523676692),(412,10032570089876497),(413,4439684908055109270),(414,19662509981198),(416,15833181032070),(418,4088064374750745),(419,1587452352362983956),(420,64309892),(428,2093335253306593809),(429,65389269),(432,1425851497599221265),(433,33479301321),(434,7931148401453197),(435,15970888681608),(436,39907897),(437,8776879538801800),(438,1792762621681474276484),(445,16108059989642),(447,19662099985433),(456,33479277720),(457,8813234024190106),(458,34291150495),(459,8776399171699865),(461,32670840503),(462,8600957120174605),(464,221969),(466,21594976841245),(469,16245767637132),(474,11768017272476745),(475,11757088458443790),(476,9858297498448404),(477,30113873550),(478,11759150042745870),(479,33481125529),(480,2310156276534588028047),(481,16383207118022),(482,4582774239667982400),(483,16383207117966),(484,16383207115918),(485,16383071587470),(490,14169252598336),(497,2003438906652758532),(504,25146768911),(508,4511988654049408142),(513,8812889216487577),(514,28368791186),(517,65398949),(518,16724383329942),(519,3811454284453059009050),(520,11970670340647444),(521,64309909),(522,11970670339852308),(523,558107830001741973961241),(524,8635455120939652),(525,37033097),(526,15147331848340),(527,21648949791),(528,16797136160916),(529,16255839775),(533,16243074091148),(535,1178142607094646497160326),(537,7786378383466204182),(539,17209454072986),(543,8812477839940250),(545,571653857370057112138890906),(547,29980718258),(549,8388202041261710),(551,66968759),(564,66953411),(567,59088544),(571,23380213643801),(573,19662508932634),(574,1090054038399410256409),(578,3876957338484241),(579,603065874758944771600034833),(580,1660425362308608534),(582,19532855917076),(583,17137495516292),(584,62243539),(588,600592287003283851292717585),(591,4902630611648519176),(594,34290899618),(596,7931148401453193),(607,5119507912283400209),(610,30254668476),(616,66974879),(617,24202299093072),(618,11969020128410137),(619,849723348855927355924),(620,30256771280),(621,2182562408059122193),(622,8736113192479),(623,24755145314344),(624,49156775502),(625,276136600307031751799606276),(641,10915272582786585),(643,8950866207062541),(648,33484298981),(651,4229353627995654),(653,17069842127373),(655,2995146723179033),(657,52501129),(659,24202298039885),(662,4602449396163509410),(663,8213862748890262),(664,1071499419315083429908),(667,28642218644),(668,16661983364258),(673,221981),(676,4149198462337225348),(677,213845),(678,181077),(680,8530729728574626),(684,8742152990237),(686,4088545417140809),(690,8354875116201114),(693,1182800013585709351908490),(694,8847113526539938),(695,33737496202),(696,5849485163033),(698,65389251),(701,3701240690919951),(702,27777595396652),(703,32932193938),(705,8530935485400226),(707,31998188174),(709,25543124622),(714,14458927019679),(715,16240655495213),(716,61962395),(720,65383108),(722,4494255456309579973),(725,11970670339856969),(726,14538715573272081),(728,171793),(729,17557085608657),(731,19593791305784),(742,55388813),(769,8316453934678061),(770,7982886975005),(773,65399016),(775,17144231348952),(777,16865856432805),(794,64084156),(797,19322536475161),(802,13449173917031486),(804,66962127),(805,1736990112672211292710),(806,34291178686),(807,34290916542),(814,242182544929079690695019524),(816,7081983121665035268),(817,203559),(818,7298155903778819076),(819,295536007888346133676176406),(820,2092772301328890390),(821,221977),(823,1659897596734093849),(824,199439),(825,59091657),(826,9610841761025038),(830,217873),(831,30248091289),(834,215881),(837,812829860708097469448),(842,219933),(843,1173121464877197320),(844,2300843185038520583330),(848,2092665923309941780),(850,5280543270716836868),(851,199463),(852,125605),(853,188199),(854,199467),(855,17556945863842),(856,213805),(858,213813),(859,215861),(860,12943195455636),(861,222005),(862,115401),(864,14820738287300118),(866,211771),(867,849633063622406318088),(870,7444245549811274778),(876,222017),(877,17205151221402),(879,2649291673991519153169),(880,208709),(881,7516303143849202714),(884,8177645701639816),(885,1118157804029904973844),(888,213837),(889,217933),(890,219981),(891,130719),(894,217935),(898,10106032427396639),(899,54366879),(903,130806),(904,215929),(906,17484864327696),(907,16797136160921),(908,30254906520),(910,24202299085329),(915,1163965779094996321645206),(916,130623),(917,10844766802308628),(919,16930138055839),(920,25166254494271),(921,32932193941),(922,188265),(923,203625),(924,6272996647923220),(925,2995972842205713),(926,4087236378506265),(927,1533514919464677896),(928,1533938094002418198),(929,2995146320525849),(931,19731230259256),(932,4087445900507674),(934,32808217236),(935,310051837503216046059252425866),(936,9859949053882897),(937,4494186877094560930),(938,3970782161138690185),(939,66972859),(940,4087235848452633),(941,15971963998916),(942,17143959761079),(943,4494186187613112456),(944,14868009003144),(945,66968766),(946,54368927),(949,59093197),(970,34284584088),(971,55617552),(984,10032985236584977),(985,1346991919570848439347214),(986,17213347179196),(987,997550031683802380826),(1003,785430348292074779144),(1004,1389399799974607377),(1015,850137609374258180628),(1025,435270907171989815044113),(1026,8315765930383416),(1034,30254925464),(1045,15695473642133),(1046,64083676),(1047,14677183296715290),(1053,65383060),(1054,11014995196441),(1055,2784864855931409),(1056,66974367),(1057,65392839),(1058,66951868),(1059,11014994934297),(1060,33476147362),(1061,17556680574114),(1062,34290919640),(1063,2995146326817305),(1073,6697271503384631),(1087,1533514919330460182),(1110,17141265645652),(1124,65389261),(1140,7659361836674353164),(1147,310071218169265385156247110810),(1152,813190783305485917192),(1159,8775501783052946),(1163,105155),(1167,19526677969434),(1171,11969020535539732),(1177,14595412502537),(1180,66940575),(1181,4601179244536607380),(1182,34291176167),(1183,20438127238),(1184,8318658069502604),(1185,4404043690497125026),(1186,1117615469021170512406),(1187,24202295917081),(1188,812739575612828821516),(1194,3417358248720916),(1201,19527755643418),(1214,7504533933577),(1218,1921853942472090087977),(1224,9856649445257748),(1225,34291184335),(1226,59093200),(1231,6676542143001),(1248,16021021),(1252,4439684908055106198),(1253,24603604110),(1254,8777705787065506),(1255,615307366947127986347850257),(1256,1750639675707759628),(1257,4257390680292219404),(1258,1389292250501490705),(1259,3092013497195602152516),(1310,59095241),(1319,2784589441151505),(1321,11759150178277958),(1324,1173118641306393655828),(1326,65392344),(1372,32805040788),(1375,7892174087933982),(1378,59087561),(1379,53310635),(1384,22279223282185),(1385,2291252183448090),(1386,8738586141),(1395,12803062398519),(1424,30256742041),(1425,9856644067895313),(1426,31998186126),(1427,8989020060222626),(1429,7444104398663094806),(1430,17552105897122),(1432,25146769567),(1433,25146769038),(1447,2347211324846900552209),(1450,4582702759855530505),(1463,14043215058957),(1464,34288008379),(1466,37558921),(1469,25012299413),(1470,24202299088921),(1471,19662106279450),(1472,850138490570293909512),(1475,15147331832453),(1476,66972910),(1477,8986886527348377),(1479,59091664),(1480,496772189428932916024329),(1481,2346778279444333510687),(1487,2994940296313369),(1493,8989152117343385),(1540,4041776165008202269),(1555,8951011707747871),(1574,7895056149420608),(1581,8952248663047711),(1615,147229),(1616,23932512403),(1627,59091661),(1629,22348755948095),(1631,65641021),(1632,58555454),(1638,3416946065551880),(1639,59063961),(1651,14536653850295825),(1655,17144362927266),(1656,1173121464878773262),(1667,4265431901958173),(1670,435012128997090793891857),(1671,96421),(1673,34284599413),(1676,1659615777616837140),(1677,18767939905544),(1679,2291252860829210),(1683,213789),(1688,57594899999),(1689,17205419656858),(1691,168729),(1692,15147331823685),(1698,10033053945831944),(1701,8777776389260450),(1702,59091616),(1703,17135753573012),(1704,174925),(1722,8738797547037),(1729,19254487038489),(1731,33474581128),(1732,9857682924387865),(1739,39917193),(1746,3753621256284446765),(1790,2995972842205704),(1794,66974395),(1795,33476150434),(1797,26883467913),(1798,7894377429545110),(1804,7894380652082328),(1816,8140671665646738),(1829,4185192351450550822),(1831,8626848378660881),(1833,6673722522137),(1834,14539263310589462),(1835,54368964),(1839,8601234168715972),(1841,14039186157581),(1847,4474745380420116),(1853,19657938711054),(1854,7931148401460888),(1856,4087236379032089),(1860,4087237056412185),(1864,60132028),(1867,83597),(1869,4474127646628019743),(1870,2584130318511991168525),(1872,19524392071692),(1886,1533938095213525529),(1914,605631542721451687497252506),(1916,24202297252425),(1923,29763594102796),(1933,1921998830070982023740),(1941,146193),(1942,5984198490590290444),(1943,8318177032639689),(1944,17066897764409),(1945,17144229513944),(1946,10915478741216790),(1947,10915272985439766),(1948,11757088458445326),(1949,19662508932637),(1950,15418152485437),(1951,59087520),(1952,65389263),(1954,19253279076872),(1955,2301023187597315897506),(1956,8108101186713762),(1957,27836912270),(1959,5984022775561750540),(1960,22006489971741),(1961,181021),(1962,9998210889430041),(1963,174877),(1964,20440225412),(1965,13834129845384),(1966,13833189533832),(1967,54366862),(1968,15489719176334),(1969,16935246204054),(1970,217929),(1971,13081841052814),(1972,1533938094001367048),(1973,33614573781),(1974,211743),(1975,1443335445625969676),(1977,116901),(1978,39131786),(1979,29175148198),(1980,119461),(1981,9997661003594266),(1982,84621),(1983,55941833),(1984,5984022775290934796),(1985,4259152931316113037),(1986,2290824376312674841),(1988,174873),(1989,4087720777363990),(1990,215893),(1991,34290890399),(1992,1443936746956136974),(1993,16245767606917),(1994,1088251226483723187340442),(1995,19662509981206),(1996,1425851497592925201),(1997,65389216),(1998,164637),(1999,14661852410516),(2000,65641148),(2001,53835963),(2002,211839),(2003,65400009),(2005,211791),(2008,8988677133927586),(2009,17556951106722),(2010,9998692604721684),(2012,66974398),(2013,34290103967),(2017,146201),(2019,15491466869912),(2020,170781),(2021,220001),(2022,16797136956100),(2024,8847524772546700),(2026,16797136956052),(2027,1443865204475568648),(2028,15147331783189),(2029,5066204208534424598),(2031,8777913827689634),(2032,215833),(2033,1750392832129249814),(2034,215863),(2035,5174288396266005526),(2037,33484288183),(2038,17548607307414),(2040,211767),(2041,27417449609),(2042,66974903),(2044,2180108357854895044646),(2045,130743),(2046,59093152),(2047,9575656574951948),(2049,213819),(2054,66944183),(2056,8326480935450),(2057,4511919250467030178),(2058,61962357),(2059,5987718302592934412),(2060,19528694905369),(2061,38401764895),(2064,1443935575370119697),(2065,9857472864203286),(2066,2092772301059929108),(2067,7984500744212),(2068,17136699133087),(2070,6677218756628),(2071,33193800328),(2072,66942647),(2073,15418309557912),(2074,33618516173),(2076,65661133),(2077,65398935),(2078,24202298038801),(2079,6697837124988050),(2080,33484295896),(2082,19670830431773),(2083,33612163693),(2084,11548799724179985),(2085,9575588389200398),(2086,45665790493),(2087,3418323273654798),(2088,34291184366),(2089,27567425676),(2090,66974446),(2091,130747),(2095,33484826777),(2096,1792762621682012202116),(2097,22967089928777),(2098,10071468409634321),(2099,17139789022361),(2100,33193800340),(2101,65641146),(2102,3811453721503374023194),(2103,19253279078937),(2104,8811377389573274),(2105,32002907849),(2106,16313948932740),(2107,31862131332),(2112,1071499419523797518348),(2113,11757019470249489),(2114,4402420664750877220),(2115,19662099986966),(2116,59087513),(2117,2995972832769036),(2118,13237654558650423),(2123,64309901),(2124,8326480935436),(2125,47270111824),(2126,9575656574951950),(2129,65398972),(2131,16247378778764),(2132,54368910),(2133,159513),(2134,8949636802314815),(2135,30255718603),(2138,28398203977245),(2139,1750498175462418449),(2143,8735306824217),(2144,8738252460667415),(2146,23376050819604),(2148,17479206497808),(2149,7894105623389712),(2150,15420046226005),(2151,23380216818196),(2152,8847524773337796),(2153,4602061611485199522),(2154,4259506151437727906),(2155,15147331820165),(2156,8600134121500818),(2157,9859946764315668),(2158,1568795786521443794425865),(2160,8951425908648008),(2161,65653461),(2162,28493292685),(2163,121509),(2167,8811378330675853),(2168,28493289092),(2171,33065621142),(2172,4263158246033437),(2173,1750392832666121228),(2174,28664082475020),(2175,8811378329070221),(2176,7190126110456333),(2177,3068228997557279244),(2178,9575657108677128),(2179,7983292773917),(2180,16386830994574),(2182,31326309001),(2183,32931145362),(2184,27832184479),(2186,11758256689549838),(2187,12943195449400),(2188,20218434833935),(2189,59853449),(2190,4582212389222514231),(2191,34150043664),(2192,17484828921884),(2194,33482709705),(2195,7472843820673088),(2197,17471012896796),(2198,17488091840540),(2200,61164173),(2201,4584398359281828376),(2203,8953903054356538),(2204,55860046416),(2205,8953903061182528),(2206,16662251275426),(2207,49901219),(2208,53549703),(2209,7188473617588749),(2210,30254925972),(2214,5849894108701),(2216,65383107),(2219,19528694905364),(2221,17140997254809),(2223,34156414561),(2226,4087238131464730),(2229,99981),(2232,32808217284),(2234,14458657797791),(2235,65389264),(2237,8949346196026908),(2238,54367433),(2241,33065617046),(2242,65648805),(2244,16655527532197),(2245,34291178679),(2246,26887393924),(2247,8671741968485559),(2248,17553045420194),(2249,34287499452),(2250,5552520258779370004),(2253,2346562741221358864920),(2255,31858448010),(2256,7931148401453188),(2257,32529540757),(2258,4006810749037784198),(2261,2183831177381321289),(2262,15766344805012),(2263,4583551040603061791),(2264,30256766665),(2266,30254860821),(2267,28323166297096),(2268,9575450410227720),(2272,5984022706571452940),(2273,27971654671),(2274,59091663),(2275,3970782154280478853),(2276,4169151857939541654),(2278,8326482247197),(2280,8812479994763963),(2282,14661852410389),(2283,1154336520415557232638476),(2284,7755433908443786),(2286,9997661137811994),(2287,8950866227009601),(2288,11300513693053964),(2290,4583128826527383071),(2291,5911824375046506504),(2292,9997661808900634),(2293,66971853),(2294,25550747299),(2295,8951415958417941),(2296,3100492875708953),(2298,16930540701334),(2299,19662508932622),(2300,84629),(2302,17484843614248),(2304,42807445),(2305,19535271836180),(2307,4088064375798298),(2308,12426757197806100),(2309,6026877271765955601),(2311,7327705999880721),(2312,54368783),(2313,54368969),(2315,16383207119502),(2317,3718009644050841617),(2318,7261737586036800),(2319,23397530905108),(2321,4438204754808360086),(2322,65398985),(2323,4438591782893720196),(2324,14537822081400337),(2326,8812479994763946),(2327,13456871170567230),(2328,33472999065),(2329,21998972991543),(2330,33468270233),(2331,17133067337782),(2334,28389473532438),(2335,25140472974),(2336,66974415),(2337,11686650724760081),(2340,18768477825036),(2341,3241230900935193),(2342,17066897736249),(2344,32932195507),(2345,3970782158718068372),(2348,34290919625),(2349,9998206727893516),(2350,2114914514901000),(2352,66974421),(2354,29766275308556),(2355,4261783857294879),(2356,4902700979855825932),(2357,15418713260686),(2361,4259574313082982921)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28021,get4 s28021 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28021 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5e84f231d29445041c10601589b75438cae5588fe232c894a557487f2e7a0bd041c1063c842174198c3e835410726d915e041a0ae45f9175041c056702899e3108b1248ba06a2eb8ba621f890a0a48216171a4d63cb9a66053818289ea24a32b810264498da04887b20418c49242ccae58c487f3108b1281a8ba62eb897a48b8956267913657c83ee89e829208585c6892887e9358f2e61c98960538c4a1f08e423919f566939e722458909466ccb258b515f26d919e45791b2466515f45791b326782c2469c22216e8bde12c84160bd921d467d19e469a0ae45f51a7702a3ca09d8cae56997f1467d7a2467917782b9175467dc0a0fb827625598ae8228d36693890a3cb519b818917d457d8aa329a06245747971e58031412c17600f49b726d904a53c950e32b91978189561412d04a3c8cf220154ea73a98c153c8d80e32b8f21412d04a26da062463d17645fccae457517762a8ca662b504b45d89b62678056819904945ec1c613b9c41412c99e0bca062079904a38d98ad412cc4248b9f4681c855e2eb8ba616ea27e89e895632b95f2071904a925517726d93e681891735118cae4ff49b726d80553c8d80e32c8f2261549b726782fe26d516f3929fc26c1516b7ef9f4d36fdf8619949b726d8dbd457d8ae32c992926dd15e26d516704882a9457ccae4ff950e5e89103079908d26dc9b63c8d102252985936fc1e636f8cb24ff950e42397a136fc1e65fb9442423955d26de0ae07994465fc908e558490b04885860ad4057621805636f98f50b5c2d67f6472b1eb89b5015c72a63f8f2263e988601597ce2f3890a508953a8bb898635e87de62f88fa63a4f231ca98fe32a9885357c1226af490b667960e24298851cac72a5838d5e621472b30d872a621953a5f3890a583999e508896e071915e60d8c423c898fe32a8f2e63ea2ee35e879a5d098be04891313c8c29226685ce7dd8f225b8515f242960e66794220718206164915e63f916663e9e6a8558ca1459c90a420960d457cdbe63d890a583a17e667942136fc99e36f915d458c22287b490b35798f6242915f32b98fd36fd8f632c82a263e4d5f36f98fa54e8f2e35798fe01597ce79d8d3e33ea2ee35e879a1f798be63a815a84e96ad357cdbe35798f936fccaa63f890b2429ff65f3490b3cb8dbe63d8cb263e859e82aa4822c6890a63a4dbf167821254ea10e35798fa2f28c9235e98ea36f98bd357d17645c8d5d015cf2e015915e5834057667942232a98fa2f788e28bb953a079879a0718d7a1f798be2d280e649998ea67e91322dd8b820159a066808b1e06b515f4578caa63e515f169a2ee1e68d7a1f798be5ab98ea031815a673a36d455d1564579d6e0f19b29457c3be0f09b85455dba676183ba792514b044894544cc0c213b9a3606a4d8713ba22d344cd863449341443c3b669a51076a5939943ec5c643e44cb13284ee1309375132d66a132937943ecb5222550df1b484ee13a938902dd0de02d50f332b8cb24714f273c99dba4e983a675550ef8fe9691437ccb232a96d1433c2421ed9432611933e55250cb2c28b122d09fbe01f853a83a4787181860a1e18031129c0fe12990c72b78c71430c9e22a78bbd42ecba642950ab2c695fe090961d2d5c95a2d54c6f25d8c3a2ea8c6d0dbcac20db50a72d4803289e50a31b8828230b8d99186c7b6186506f079a40241b507b200a0e141cc01200d81ed41bc332809506723c94ba6a599de82f506307481c64f9505781f84ba06da0d1306dfbe306504b3219c11409c05a72c4c2725d833e309484325d8841408c1d20719445309cc267e6500f1ef96b5400e3ba293dea62934fe72f79f4e0394fdb002a1e111fde1a710847e752441f18487b6816402b108841e27b802a0e74fd3048a1313f0c4fe07188ca4a44fbb3ee9c967244fbb3ee9cd60d89c7d3eec36a0dc9c693eac1fe22f86193e6c9ca277a1a5191c6468224b97108a4a22e5a0bd3e3c1227ff4deb7d9a4b125fc7be84d81d23919a4e25f4d2b0498d2a37a9f021004f878f085f12dbcb6e16c456315f856253e4f8374d95c616495dd3dfc4c24314f7309da0213d1dc5e71c84967194f373cd8f4674983b66c84f470f083aa6d14f376e59d7e0e99dd5141d47e14194e13c9d3a60ed83c27474f232209de93c7c9768d64f0b08b85d28304f038b890563a64efb15f8eeb0748edf4b18a1b7aba189093c8c63429fc209386a918aca1a01586293b6c3a60404e9761a98c232b98c9396c97a1d34e3f0169b0a72c83a67204e3713b9079389cc7225e813d385cd1a214a479380c1c613d9a19376c2828084d9791a90d1203c80e68e4d8707481c64ff4d470029eb128ac8d628a8bb63044d1f1eca04d344c1ce5434a2b28a8a267e64cbf070a4112ffc5aa2ff826d328c4fe86d4c5300380e1312c95638e4c4764882ea58b480f2039da10b6c21a0ba82d9300e0de2138a052ffda62364480f0e09d19202c80e2024bf723c9fd5026c5d2026465b171a0c1) (ReplayFast.packedGroup 6 0x80aa20d0c3e4061d440972d9938e0258cae0a491d24f385a24bd81d220481e61719c41025cb664e38cae0a491d22d9938e15f81ca4ed959a00084ee0258b9e23b8e1a2a182aa04c96e5025c8b2072895e5b981320aa8d227f09f1a094924e86280ae18397be2ab88ea3af400322c81ca261895e1fd9d1208181ea1358bce1688e824e98d023418cd621985fa28786227f89f4a693849a128830e0ac891a2e38096295827e09e8c8a00089c62c785fd566d7d207a9fc23698f294edcc4225795a54e3d59a513a06615f81d24f584c24e3942e25f91f54e3c8a6310895e81c8b9e4ed88223868d7612283264e3559b0a491d215f959a074959e583897e4ad560f08181ea13593a67f18d061c1a1f9567cc42257959e5f695a713ba0722e79f1607d8eb1567dd122e7a0763ac559b0a48c4247481d25fe9d1207a8b9e341a0722a59906862a44a638559715f94a269395933688f2b168a4651f5d7da18497c51f3c79a572827681097e61f387d605d4e7f39f80be5aa47f307281ea7e194a10a6c56a3ca41775f68efa5f1403f310897a05f829a00f81761fc4e873a1944d54ed42e3be941d53cd36e5868e8258254bf040905f4178d3552dc59638554af4ada29a49254ab58ea29a5fe471718487153a1d63a3a19861528d17e4598101527c18246c54174ad9e7649251d31749c3143fc27622c857e43f41eb22c81e93a0c2061358e813acc2921719c192d9c2a282b85623ac94162398c363248ed625b932a667879a47482768a692c6346949e2fba01a2d9858e3198b9e385549f74d92b267397e1474d1d2491541730d82a237b81d215fa0ae52788a652882768a68e922e7a3d67fa94164ac54a322981d257792460a0a20e85b8b9e8f59615527c2a237b8c3658da29a7fa97f5516d84a41f983d474c95e57796163248d7a0a0812610096225818d261b88612474544309d9e7664f85b150cc7be049a1f5509d90286298dd508d7f6164985d43fdb127e192c53acdff60a894265088dee82b82a28608f823ac973e43f4eb30a8855e15a97921359a263ac542330d9fea0a89422509d3d28a68dee4da54230a88812079a49a0729c0237b82f143fd5c643f95dd505e16e5f553b319898dd4e9c95e8119f1226a538b2498ae54ddc81207992914dcda4e8ab53634fa941650993170a08ef9359d2f60748d654bdc4c24f352e320481e60bc92924d881d21309c014a4c1ca13b9c01472c57e385c2764b18e163a45173799896e2eb8c652d7cb5e00c9f613cac2821648f29359c412395848235988522139ca9296c1c23b045d7265877e91aa2b61758a5a2fd4f2b4b19f3a9194ab38a693cd26dcefa4f048df25793ba5df861226a42db590892e0b641a703087ae06944e726d84e637b8f29139c4e626d8ab2237944258b992a169896e7e388a2457c4ee8f848df13991722ac82ee3cb84e626d850a35e88de32a9632636949e6444ab313989b62ac944264a8d7a6358f2e23180c245798565d985820488d165fba22264387ae471c1c644c4d1708184d61688d15457cf2e5108d7a63580c2231828215a859a45797ee1748f2e51098d603091c601587ba8829e5610051c73cb944263580c21fa8eca64387ae0399a85457c59a15a82061358d152acc4e645c84e626d8f2e35e8caa63680c22ac976a16081224578cf26939d41457c19a06a814e1e687ae43e99112acc9b61398caa6168f2e35e98da03081024578ab2015515f36487ba6a24ab335e98da3cb87ea3b28ea264444e762a93fe13995f20fb85863f081223cb44e726d8d7a61c93fe3cb84e62aca222599989605383ee0488d12161a4929344ab326d81026038d7a61c93fe3cb80c2048915e0158d921ee8ab1457cd7a61c93fe3cb80c21fa8eca6258ea31eb80e605244e726d98aa35e98724ff8f2e03097a23a88d0e33e83ee04884e68dc8055139cf2e35e98721fa8eca13987ae62549b726d915e89d89b737b89b689d915f4578caa4639925457d9223eaccae64a49b73cb91c682b9ff645791ca648962e3e089b61ef8fa9472c0b232c962a614856a933515f457943d471cf2e4ff98a657c89b61ef8e523ea51b3086a47d467c28215a82b5466df3a0aa517f160810145cccaa51144e762a93fe5e884e63f8c1e63449c4502cc0b25fa46f31bc8ae5382c7ba052481f1e9881d364c2827bd4b6f0aa8ab379581a926dc05626d81072ac8fe23828106015899a1449272463a46a8ad82152acc1060158e0a2ac810202c859215a82822558f2e1308b6d2acc0b22ac8dee4634ab344d894a62b8f2e2ac874a2c68d928929f96312a1c1382c0560418fe245f9ff645f82a23878bc202c919e32c919a3829171467d5f221198a945fc512467938214480b21788b1245f8512162841231aa4a277b519f463a46a48b821545fc5ae16498ad45dcd8a09b51735fba03658b4fe304180563f8851226781e615c81c60bf858a7014fe34ff917232c8fe2510515f5108cb24ff4fe33e2894902cc0b2)) (q (ReplayFast.packedGroup 6 0x1df8b9e29e847e0a094b65868efa582421705d8bde15f821609d9f4e2fd8b9e9038469085c1762f780aa15f95e258e828207488a621fa04905dc0aa08591921b18b9617fa29a09d8175085c0aa08594ad17fc5e25788f7e572447f59e982e61086b24b4430f5e598423ec92d102ac95e02a919235ea2ee040917e283830e09d82b63469eda79d847e17ecb861df452b14a853212c447f1f394ad0c3d60a30e961902ac30e2f78bf67d38b9e02a827611a88a615f8a562fd446b63881d215f8d4102ac0aa58e430f15f94aa02a82762298c4223ca29a3a490e64388b9e419939a2c0839a2ce938902acc42413905241981d215f8b020c3897a02aa0721ba879a2e7874e17ea19d0c3d61a25f92490c0c0022d983021c882f211a830e32b88124e181e607484ea700430f11a830e09d87223a193f2229856a2958c162878aae54e446b43f830f1c8830e1e087220bc93750c3c72217f936d0c0c0022d98812310830e1c882f207987522f79f4e20285a620b8b9e81c8c167bc8aa6192a10a11a830211f482f16991c9202c72220481e60bc92921e0ccae4d947534b885a628f8cae2ac430f310830e2f79f4e1d4827643f953a507857e81c88aa29547530c38bde7d388124db95861d481ca140919207982f2700430f1e0830e26792e11e0d0fe8a693d51d4d36e561961a75e96090c3d63a57291921b194f102ac8a625789a6813a05a3918b9e1839a4e0c340032d980aa000442f0498a1902ac08602a999e0a6821632b821623c895e15f842e18781d226b85f23689a4e2a582aa1d4812660e475344294ba25e922e4e691062e78b3a208a24a22a98250a6c21a23c8bde1748bf67d38e4d085c95e0a688a6074897e085a20e8ab8b9e3489a4e3059f1a3918aae49389a638e860e1ec98ca72b98d1085d11e4468216610429b5fe829a618461f13084ea59b442f168859a5e340ab021842e667821a23c899a1878bde1748bf67d384b212e8afe20280aa0608b15187ccae4ab9aea4b240870a48c42171949e699803241989ce2c08b3a0e6823e7b9a45a0218146146c5ea3cd44bf0f09af510bd99e4cc88a610b857e4b482823a48b9e2fd829a4ad442f66793322298c420a485c65279a664a58f564c78582074842e2c4a0722eb8ba641990a68e8442f2839312025ca4e0aa408731090662738b022ce839a7b9a45a0518f25000c99a2d9895e1fd8096238919235ea2ee25b87de000808610b8bde08b857e16f8b9e12f861e049851a26181d20aa8a1a34693de428940d187d1da4c591e112fd3e2302940910be2ee1f78d7a464842e12f812615f851a18781d26ba8a1a4f7461f4ee828226d44bf47d91d66ba91d910bd19250b93e26ba93c5021e2ee1f7879a35e919245f81027318086599814e10b84be0688cf269381d2528442f731940a479937e07480c62db40874648102731917e10b84be1468c3a02193c1146c95e204941e8cd943a07488aa40144bf25791e247a88aa18481d27a79aa2493442f50b93c647980870749595000c0968bb87de238896e35e91922668b6620481ca02180022f7822e07985be2e788ee3868a86146842e187812612f461f4af9d7a494442f072842d16fc0328208c122a98b7a31989360cc8022217442f59d857e1d440032d985be072a2ee1f78d7a187842e04980021e08e1a2a184bd1e0c1ca237a18a7c286e25ed400315f800110bc42e4278e824af442f22c895e4a8842e4a6461f072a2ee1f7879a2388d7a464895e18787825e097b20a0856a1fcc0c213b8d8d1e0c206427981e2439831187d2a642792c116fcd7a464861e2e384ee39d8e7e60b44bf15f82a9021c1ca8bb87de1e6896e35e91922668812310829245f814604081e602184be16f9666039a30a1fc81326519ad61e08c866b847f31fc81222db80c202f96991fcd2f2497832603299e512fc102051917e31081ca25b895e12f800224682aa6518d2234989467c68de61b7871b23ba08e1c644bf22c81ca12f87f20488b6e03097b112fc9864a992f24c181eb2f3882d021c8120798102464814645f829231081ca8bb87de00c896e35e88e226681ea2838bde08b85be6518b4a8fa80e68c280aa02184be1058f09359c7ba031a209187c61e6104c3b0748a1b28682a92e3d30275e926d246c1325b747d746486c507ac1ca257891a28382aa3489fc27c681ea1f589a9246d6ee5ce8e825d340972d980962e38cae17f891a30e8bde7d3936130ec5fe2e393ea6ba93cd246cb8e17f93ea166856a2468c3a2e781d230b82822578e928ab884e8668d1a8929f4a9174c3b81c894247449af15a89ad246c56a25793ce2468b9e359491b3e58f9225e89192e3c5fe4fc944e0a0856a2298a562e3828291295392e3c28215a944e2298a1e295cb9e3a44a1f25e8fa23e7891b81c8c3a3a9430f25e8b1281c8c6a24e855e0c34753162823e6878326708461f5ad861e63246232e79cbd17fc57e20481e616281ca0bf9c0517ece1a0459e0d128c58a) (ReplayFast.packedGroup 6 0x614874a80195911acc102048919a17c4087013800202186b11e8e0728928bae42e46b31c986b20bf966232b97e91acc6b21c9c1e21de90751acc2fe32b943e13585a21ac465b0a485c669986591acc5c6733404f00087260138bb22d08602930834e1e88bf61ac47a315f907607084a22d08602446a0cd128c4c2164a46626b8d9e2409175013cf2e420804e649985a25881261ef919e3469a4e1289fe2391944638e89a663688522138aae1df9e6e5fc47830a08e011c9c0020a4872631087821578db642447831e090762668802310829225d89461b78b4218381c21e887ce0499e5a7e482a91f3cbb20788c427c7a07246184691e8c1e27c78f4e11a47830789f1e46f84691dee40211a47672b691ed1d7cdaa919475307581da05e42332f69fbe2b682311c9cf2e7c7804e64987265fc96621d482fd1c9c7be7c78726511875352791b2644874f053a09d1c9c96245b96f91b1e21e15646b32ec897623590e24e644a313b933e66687b61e880ae6369b0e644446b41d8bb225d880226682923108c662b290c90b3c592300421f920a0aa2c690ce3e28dea504419b26682923108725013c1066494003000821e1ac8302066895e1fd82ce35e85461f7804e1b1856a30b846a1008d1a0988efa633446b0b386c615a804e06686b212885461f7879a000821e11a83022398ed658598ee6738d1a4b146c7013819a1ac84a215187de1e68d7a2398ed60878002577982a60f984a05686627c8404f06686b212885461f78d7a0b3800208783022398ed64bf8f3a3d092ce4c6930e4918c2e01342cf000821e1ac830206684a22398ed62d9986658f9336116856a165907e100991e34687de7b689b20b389268e146b3066999e128c4a2087819a00086b235e86c647c93ee506942a049828284546c7074821e000895e13b86c616689ad1b1d2ce24c98291acc812087819a1628989013c56a25787f6098804e3468d91087c19a00086b2074857e1b188e633f8ed625b8c4235e932a040821e1698e162e78b8231946c7074819a000881207981021b182ee79f814628d9abd1b1c10220481e6074800217186c60518a366b585ea6b346c717182920668d7a310896e15f81d21ac80022578eca3b5a07221e88a221b8b9e7b386de208814e3818e1a7d58db22a194a24bf91f24c684ee198877a32185f1087d60608796151acc19a0008b6612888e633f963e09d8ed61169336049857e845907e639991e2d4a0e5128c19a0008b6651481ca43f963e4cd86b2116812645f8a1a12846b34cd94521fa8eca562991e63980c23a845fb22a879e48044a335e98e5098c982836419b0988cae0988986000819a25787f661781d20a08c2e16684a258d9f6a3469eda7d28d9a0b3a10e1b7814e2188c8a1d99916854a2fa6408efa63744a3000819a098985e1fd89860a08c2e25781d27da8d1a36686de3489f1a6ba97f617484a26458eca8be9425128c0020668562098985e1fd89860a08c2e25781d27da8d1a3669f4a16686e264084a221388aa32298de1d787e61629e2d128c002066985e2c484a1098c00206685622d9895e64b986622981d20a09f6a3489a4e7c68e4649389a6183933650c87b20989909066c57e17e8cae17e8002066963609d85a64b19a4e192cda25b385ff13a85f1066c00207491b646e895e26682921718c425db85fe086949e46c932e645814e04882aa3488d267c68cfa82581a206699021e687ae02ba07225e8b126378b9e221882a183a0a687f9eb917fc002204944a47481e65fd85a245e45fb0008b6664b88a615f8c4217e963e09d8e922e7a072116897e4cd45fb2d9800264b857e07488a625782925dd85fa26985fe527969e4cd45ff2d98002204945247481e65ff82fe42345fb0008b663919a4e0aa81224cd447f16885a6571446b16685a6577430309d8282577426372b991d05dd4425dd40ab05391b1000c0020c088f202a81762639192098827616981d215fa29a38592c62e78d1a2fda0827b69f5684381f635ea2ee25b87de00c85be2f4846a11f8efa4a8a4165ed447f5e092a683297c911ac96e35e8c42319810229ca20242d8a1a42f42634648262101c5fa8bb426335e857e074810208f95968a195ba28695b508fd23a48d821f04c8a1905dc0aa000830232b8176169827615f8e164b18b9e6938bf6368861e17c417732b81760878bf62e98b9e1df8aa623c94ba2f79f4e55f822291a898625787f6576903a580823e074828230b906629c833222a840e20884b212d8e0610183f636686de2b9421f05d8cae5769aea570417755f81762f79f4e2fd8b9e087840e32b823f2579602074857e13a88aa120421f0888bde16e84b105dd57e32b88f2257881257081d215f81762e7846a117889a220888a08f88aa58082f6098821e209a34a3ee423f15f81d2257823d11ad5c22ab960222a823f2088e1a085cdb23ca41773108c1681c823e2ab961204c8a1a58040ab0c080022d980aa15f817608591921b18bf6))) (q (q (ReplayFast.packedGroup 6 0x9185621ac85164449116577979232b9a3261981c249d451709182f623685e2387889a14585e205d86b2387804e0bd82463e0899625d8c360a78be210886fe323a1c62fa830223689567da8d1a3489eda35b867a41095c6187928519ec89223d867a43692b2053815a593a2125f846ff59686fe73045e305d804e1ac8f82091856225d82f623689561788cae5ff963e1049a3273081c292946b301381761ac9ff601381761588cae01381760c082f6091963e4cda3aa16589560139f6a0b28d1a2149eda914a16e19e991e90899091bfc41243646b344491161ab863732b9865187cb9e39542b77b682622169f2d05dc246013861e236817618da06225d8c4204086b204882f60ad872216e86fd0adc6361ac82f6187804e05da062040812209188da309857e2558cae58f82760ad9a4e3918c4a6399efe5b581460c99ae51c8d636169992d1bfd9828779af91acc04e05da06219d8cae4cd4677013932d0a5c9922fc867500fcb52190829600f46370918176013863632b932e187897646d91ba599814e0a4949e1d486b264581be64087a63c29f2218f93b11acd49e00c96660a488da1d481be0b48f09146c51a3c9417701381761ac847e32b97f658d857e09d9a3d1acc176091861e236804e2668cae5fd932e130897631085a2040a1de04885c66d74177013863682b992e58f97fe4cd895605d4637091861e200804e26682921ac992e4cd897631089461b786fd035c6ee29b86361f981d603546ff255804e46c949e5dd814e64781221ec93a2068884a33a46b318785cf0a48c4e1739a66078965919cc6e219c461f000804e648a0ae3ea4247013861e89986b232b86b2091804e58d857e09d85a61bf46b3091861e013992e58f857e0718771091c61e013a266187804e15f872232b82466199ca65ff91d22509866040858a1ac9f426424247187804e00084e625d81021c88cae22f81c613b857e3ac887a07d8226091a1b23418b9e35a848a0c996d51c8c04e187992e13b857e1c8985e85f859a5fd85d20bf858a73847230a485c647497f616882fe73346b30a088be2558d924009a4e6478e4638396fa1ed98e5187dff618746af818849f162849d0e3c38e2e088d1187c61e37b8e52013a0ae158804e82b83021ab86b24f49a3e4da46b3013895622fa18224446af5e49a3e577461f7fd804e37b96365fd9e7634e9fca7f0859e512a0ae300985d177c60618287950fdcbc2360427b177965901fcbb241d89764168c424328c65013c002013807e1ad872210183f609e857e3cb82764648056191907e7a097dd09ec3f656f957a1688f2e464805625b947a57f827a35943f73cb9192015857e0fd82a258c43f73ec907e5fc8c925f7421f2ec8bf501fc04e08788d625d8bb241d8b42416a082180807e0fd8bde2fd86ae14ea0ee41b43f741d81c20fd861e9308cae4aa90e2114461f0fda4c21148cae41344532d0860270343f741d8b422eca4c2187833e0fda35e15f86b217896f67869d4a1149de11accbb22d0860241d81c225d905a3108c661ac8f3243245d71789ccd0fdcb421809036703421f01380020fd8cae15f87ce08785d62f79f4e20283f6041895663688b61ed89a632f884d087c80a0fd87ce0878cae15f9446408877336f8771087c106255a0627dca48215f858e00ca496087480b20283f71f38bde456962a4689ff664985a620a943e0888bf641996c630f8b02469985221381c2399882e12c84b625883f60158b3a916484f0bd9a9d20bc4ea16989ad20ac27615f86fd1f3c7ce32b87ce20282a215fa3ca09d9a3e5fc480b041890a40b903282aa48237a90a91f3d62a56a97e91e0c2761dec59e68f477313b87711bfc6fe13b8e8d1d7c7c290746af2358bb630746731e79e710a6c1da0b4404f000804e0a6999e0d345bf4b491f64ad93120819e6e258937235f44d741d999e40a87790a6cf2e8bb879a667896e42085be464947a0158962049829a174857e49980e61ab84d6166814667044d74f9982241891310a6cf2e464805604989628bb87de25b947a135857e0a6859a30b919e3468d8a19c8f224f246730a0826e5ee81c61fc429b26193e65e298220a69845135d7f2511985a63684d6081867246745bf4208f2e8bb879a667896e238899a0a48c421719a6604081221f38bde08ba22245c919251e85be051875e49980e62e987824298c8667547cf3cb810204885c63108292420a2ee1e6999e25b899a464947a1f781461d7878216893ca47197b91e0d95e2518b82044a30a3cd475f51198da40891311abd44661687825b246ab6e38c866de429b2f388f909eccfa15f875d047c2ea6a6408707180c27eb88c6030918a46098f213b86620948d8e3408d06343891609f827a7d59a4e7b29e720aa86aa1ab81560478a1232e404f000804e0218cae45687ce2028d967038299209c12613a8f850a6c80a1f3829a02c480b0bf834e50f81e638d47cf15f915a1f3880a41d81c2128480b4429c0d1f3c57e) (ReplayFast.packedGroup 6 0x38c8ed6200898e0a48c4225181460408c260448245147dea2000451b315a3a1145c9ca43044a32f79161060c18243e447f01287c50e5c70e18a430325789a90b3e39a000429b23682990adccb2000404f2fe804d0ace0aa2cd8b3e92080326a5427b0178a9109be3da0e542570dd825507aca162bd41b313c9cc905fc0fa8ec417b3398c922338ed6259898e200a0625c5a3162cf8682001801a8d081b22b5417756b978641f9781021ccaa000c002013817605e84e62399ffa45f817a000804e05d808605f80565fb84e62678c463ec8f2d05fe112139417b0ac81768e2803245f8d7a2338ed605f9a9a021804e0ad817a0ba9cfa09e81ea0a0804e09b84023468d227f88d8a7f0874a0b3945109bd90a85f942907ac04e4fb986660a984a231898607a417b01381760219a9a05f88ce3b58d7a8e2917e0ac82b60c0817a11f826e26e939d11fc1762338ed635e808605f8e1e2f0804e8e2971e45f817a3e09a9a0ac82b61e6896610484c20fd81aa58543f70849fce79d42b75e497d65f082b60a089620ba93d279885150acc1762338ed605f9a9a013930e4b3896205d8d7a01392fe02192b20ac82ea33791f10acc04e02192b2491821279d89ba34e93360fd8e1d05fc1765c7879a6a689662338086013a0ae05f82b20ba8ed68e2917e4e7810211f82b612884c206a44a301396160ae98ed0add7d6571907e5f842b331081766a6971e25988ce2008086263804e0bb9e620a489463b5a38a04481028778c26091cb823c941ab049896209185f105fc04e05d88ce021817e33f92b24918ed609d9e7652f930d05fc04e05da0ae3109a9a25988ce021898e79892b24cd82ee3b585a217181028778a366d7409b03087ae06a4087000804e02181767fd992a13988e602682c209d85a63b58f2e0158546049879a1f7990e0569edd026c002013808605d84e646a91ae026962d021c08665b8175021c1760ac85d225988ce200898e0ad80860a4966605ba3b23108102309894604486f62c08519021c176259947a01382b204785d27fd822e45f808650a983e642930e631859a03084ee0718d2d021c1760ad917e233896626c879a51e804e0008962147817e5148086639417f049896205d917e1e682b625988ce200898e013898605f93ee50d828230b859a46786e28eb8d1a366995a669a1ae20c417f04981760ad804e05f82720a082e6128984905fc126258917e05d8966233804e1008d26379817e7a7860e20e81c213b8e0236380c25a9417f013817e1fc98cd147c96201392ce4cd931a47c92fe0a08c2e80c88c634689122168261145c1c617d44a360a814e19c8b6293442b70608b521f788950acdff60ac85ba0ad84a245f8176233896626c87de1e6804e4e785a605181023098a368109b220c996bd128c27616e8176233896626c87de00c9ff6013930e3cf93364c68962169917e310873605181028718a368eea27a6568d1a6e68c7e09842b705d88ce013961649181260518102309958213a83266c642b305d88ce25989b21f7947a7fd9a9a0bb804e0c0917e05e826e0ac939e0ad98c663b84a218742b7013907e10098ce3498cfa35996bd0acc176233896626c87de51e9ff6013930e4cd931a2588c2e0ad8d1a0ac84a307082d33aa8ec109bd61640f9046491963e581962225884022618c2e1b88d1a349881e3669f563798b222c787fa1ff8672185a485091cda236b9a4e34a9fb20aa41bf07581bd05ec17a4b3417f071943505ed45a57741770138176128985e15a851664b859a30b817a5fd826e8018da2919417b05d804e128985e145992e30b859a000992209189760a0856a236817e3c79faa2ea85b20b4817a0bd9f3d05ed1ba46da27a088985e05ea006192417b1748522147838a103994205e86da0d4840905fc4a2013851664b8002648824605d985e46e91b619d81c207681d6158990203598de178963618799162d4a15205f9049187e0ca05687ae1988d3634f9a4e37e9f6a23f876d178c5d2178456305d804e128985e145992e166896215889ad16cc17601384a2617851664b859a0a0856a19d990204989623e1856313a96cd145c04e1288002648817646e91b6127426f05d804e128985e5fd942209b44a305d804e000895612898563cb810615a82821ef84024638d1a6939eda39189a62149f2e37b962d128c17601384a21458dee18d44a31458246236804e15a828225d8cae18784a220e860e19e85b1128ccae15a856201381c219e84a25ff467b37b8515187ccae145804e37b9335158c51605d804e49c8636013851649c8cae4cd90f28af828205d82461588976236861e16385e220e860e16cc5b26398a6e383845a6478f6210045e308681da07585e1187c282187804e145927232b933605d8562255867a6398a6e11688265b5467b0138cae4cd85b32558e3a3919a4e16c8101187c04e145927243c82468af821a05d81da07585d2178c6da0d4a07d035cb121f980d6797451701381760bd8956)) (q (ReplayFast.packedGroup 6 0x96425f2e78bf64a7424714c84a906dc1b6872423f000812204c92d9089dd766e383a677441f7115846e126417f200817d06ce2a21cb41ab14b853612c411f0a08edd02fc0be49580ca4b540bf03080be59f40877f0a0dd013cbe61068e5d00fc9da3c0400345f82b60479ff600f804e021800232a810208f8fc1047c08600f823601382c20bc8002047858a06c411f82b804e0b080868d7822502ccbf2170404f0ad803e08d80860008caa0138c36047858a26880b1047ceae2268eb20c3404f040800232a857e00f8236021804e58e91be47081f616298620a081aa80897fa13985d208b91d231b811e2cc9c6229c41f700f81c608d80860008eb207d8ca23419a4e0aa823f0489331089c00200f88ca0218caa457963906ac59200f820600088ca4a2411f089828a70640b3021803e08d82f208f800100fc2b60008caa00f9ff6047403f00f80b2047800202184f24ab8bca16783f682ba195047c08600f933102cc086091924200fc03e02c811e7fd808615f98b600084f209d808614799e2368814e0569a4e6468402854a3bd047c0b200f808615f8246576963a02182460a08002808962a40e90361ab40b300f8086000811e5c995aa43590d20b3849e02c411f000808609182f600f84f257695c258e84123878be21089cb900fc24602182f606a80020d18222310848282b803e46f91c28ef857e0b3907e649991a20088da1cd9ed62d482962808a720e686f100fc22202182ce649897609791c246f803e0359772646811e638448302182460c3434709180860c3a0ae15f80861e097f90c3e0ae58e42470008caa0ad81aa0408dee02193320218122091992600084f216088da5b4832625d8c267519b1a162a1ae03d91b10b4ca520d18d562c942bb0518972877429f8d593ae8314247000857e84c41ab0008caa00081aa091829e32c80860138f923e593ea0ae86ae0b384e50aec08600088464f3429f021800232c944d091c2b6021a0ae513423f15f81b106ac00232c80864d98dee513417b257896201541771f78545047c7ae0ae40bb2c18745021c086000804e15f80ba0b384e62398f2e25b8ed626c80561f78fb241f97de7fd8caa64440bb04788e602e857e021999e3cb932a07487ee1fa823e040411f000808601384e622b895e0748ba215f84f2120840e87c8322079a13270f9c4e31781020f0900902ec00232a811e15f800202e817605e88ae2e8a132883812666795d105ec8e6021800201589620498d7a667932a57f95d61f7919e5878d22342a09255e417702e857e000817684c81220404177021999e82b9631047e11202ec002021804e13981d28268e1a2a194a1021c00232a8d7a02180ba0b0811e05e817630d82460b08966263829e00081aa2118efe12741ab3c1849d05dc0860b0817a65b88ce25989b21e6800213c857e8e282d21638176211830e06a97c90c3c00205d884609182c2259898e30d829e15f907e42f849d05dc2460b089662638c360a7a38a15f81763ec90f612742d330d8b76326411f000808602e84f2091811e65ba3be258830e4b485960b481c226b42d323389660b4430f000996e8ef80ba15f907e00084f209188ce259a38a26c984e1e681a9047c00202e857e09188ce8e28ed60c3a3be21197e641f92b502ec11e09180ba4928ef23bb849d047cd7a8e2800215f8246021996e047852205e95e2589a3be58282821008d22342a092561417b30d8179148d96e021811e00c82462338966200898e26c879a1488c36127802e00d89f23a7452300084f215f8246233896685681aa8ef4247000996e32a88ce25989b21e68c4202180ba000947a8e28806040917e30981462e78246818a3be2838962148924a4c7827613ca3d23488d2635b8de67a7860e20e926e070a329148c79a14882760aea3d26348d2633e9ffe5b04523000960a2e195862a283266ca424704080ba091852209da0ae4c4905e505452302ea0ae492424745f81028e2824609d82ba1dea0ae5f942478e2a0ae00080ba13c81020488b9e45f8c422338966200898e8ef95ca582962606a858e09194a28f481c209ca342251800e04486c5091c8c22588d223498e2233e8de6846a1ba88240bb047808700084f238c824649c88ce25989b21e6a38a3b5947a000852215a85b2178857e25885f623286160a080863d28f524c0931e1b881c680c89123638d1a3488d263d9885a21881fa08080ba7d58d6e3888de6098a0c630a8c322afa1c63c08b9e1228c0e2858a7e1a789c603b9e9d185c00232a92d117dc08647d456b38c824649c88ce2598ed651e852216c856916fe36a093456b16f812615f856916fc002021a3bd16ce38a2338ed62598802263829231096662518102309810a04486f62b38f25091c00213c8e3237b82462338ed616c80028648caa47d81c616f45e3021931116cc24623389663b5947a000852232a857e8ef812615ac58a6d645637058951148c8ce259a1ae04f8d461b24247233896626ca38a) (ReplayFast.packedGroup 6 0xf9831602e85de027867602984e20f383de0b485c22e08b12040837a051812a6e0825608987a61ef87ba321818e59299190b4c0a602e806a0f985de17d8459063d8de6388caa61d40bb02e818e02940bb01a83e60f383de17d83160298b8202e810217086fe88fa1ce02e82d26d283a609582260e086a23219bc64c08762592931d170c5b22d385de0dc45230c19169116cb020c583061169fbe18543a70e999bd147d87e3299879113da2e67c844e694413704d9dfd116da9630543770dd8fe90ffda9630643a769283a668b406b01a8b6a0294377000913d01ac0a601a83760c683723b1860a0ff851d0dec72e1168caa32b99010ddc0a687380a62c480a62c285f601a8ad20c68b821e183761488c150ddc10202d837617885c20de45f72df80a5178c0fe7f940e32ab80e1170c57e2c4800204c872d01ac06a87380a516cc72215ac00215f437342597110c1ca3228842d375b9b860e99dc9095dd6276f83a66de41970a99af5063cb12051408f1ef968101ac1960fa80a62df8b82040818e2c483fa02d8bfa095830601a9e3e6d29d9e75a8a1628b96ea0239a7501acb120b4906a5ac90921ee87a65a896ba19a86d623a806a3ad42d332b900d095d68e49596825a587be78b8c8679141970298b7e2e082566f39bee6f19be26f98a52285836a06580020c1949232b8cb21ec89c239a8a8d065d68e0659255095c0a62e08b7e06382560c182d276a9e4e75d9e4607a87c21ee8b125ac42d30dc9d9e75a9dc678f80922b08a1628b8caa0b443731d883725aea15259296b21ee96a10dcc76232b8cb21f089c23a28e6e33189be88c9da10c1cef649a8cae0e3926d095d68e49581967679d6a7719e3e0248a1628b8ca67918ac20b441971ef87b25a08b0e5a1418f0298b7e0dc40a709583ce02940bb065818d029c70609583e602980ba095870279281461be81022e29e520c187e61819dce2b083de1bc86ae15a9a7d02ec14609583162998b8602e40a709583e60298b8a095810205183061be87e60f786f21c0862a17886061ab86da2ad856b65d95a1029c10289882560f980a615a86d9029c3e20f985de29983161bc81462aa80a515ae26209583e218d8b8617d819217887622e183e215a8002051a42e486456b0f881462c392dd0dfc8b618640bb8b580b9065c1966e0818a6f8419706581926ad437b1bd9b390d8c92a7e842576878c6a1c3831a09583624228c360ac8c7215a89760df43630958c6a2e780b62ec85b2000968e5a288a61929f468839671095c70e0d882560f48ec50d8cb720dc4257095837a17080021878b8a1d18aae0d886ca3a592da1f09889170c61e1d1836255185c2541437b095837a187cb860dc437b15f80022e287461cb861e886837a7fc874a0d99d721c29b1d1d2da7e1c299bd1d1df421cdc93a39642e708682e51cbd8926228ca662347234ba92ee32992e51c3c2561c1da1e215425709580fe0519f427d18add095c2561c0e12e31a42570958b762d18b520519d2e00c80bb7a49f4225e89d2748893a02e464b16c837f000968a5a3968225f9255095dd2e05181020958b860df87862a78aa67a442570518b8a1f987321818a46095437f051908a0df44730bd8c050dfc1022e186c6051857e02d9f4225e800224e874601d80f604ea15219284720df86da1d881924b746ff0f983de327461718c8c2223a80e50d8c3720d88b8688686161b246f3017a3191b2d30a780469776b9e0a0ea9d450dec69669d43630d88c9676543630d883660de9d450d8da2e0d89a590dfddaa75d83666a043730df8372781836275b469775a836676745e375d83aa774418f69d99be06399d9095c6f21788696095869e69f46974be86ca68b46071819e39185c61678e86161a546f76c7836a6e146f318a9e491b6da2e69f86cb0ea9a490dcc3720df46c717d9e411acc6d243784f650046af76f9d620ea9e310dcc3720da9d4502dc0b643b461f1859e421879b891a5c7066e243770dd880d1a0dbea6ad83c26f1467b0f09b7919dc89e0f78f9a0d745e31789da518add6e0ea9dc90ddc62a0da837668b42577949e4a75c9a7e7698a16095464b6fa86376f183aa6f5462b75b9a7a0d99da10dfdda2746837e765461f1c19e39185de361c287026df460775983aa77045f777183aa75a45e374683aa76445c332b953d12fc0ee06284bd16ce24252145933ff8cae3f245834d780c254c457f896857e32c8cae55b457f5598caa55a456b525948632c949114bd22a32a920d08ac22a12d41878af91c24508caa46e40a725ea1a9028c18602880a5148da967ef8c2221c8a75028c0a2061451f1818795138ca3a88d413703b818e1a58706284813512fca0a1c39721127c8b26c4449b126a2f653f85a2531449b53a951a16b94c9120c96e8c9442347793f6106c0c64de4413551861254c43f748a812a55143470169d0d0c3d57613895b10b3db5a75183a676b42b773b84be71b428b6d69d460f09e0901ec0660cd807a)))) (q (q (q (ReplayFast.packedGroup 6 0x8bb9f3603a950648595460bb8d7a1f7953616284ee03a951e03088c6157819a01581ce345825253481a634340530148152000809a4ba416309d8edd057c8120008d11014c152000809a03a855e4bb8f163c392da35e86260148f2e233a38a4b781fa667862a0fb827604ca3ba3db81463098d1a2bb9f56831867231f8b22058815e0ca41fb000971e1e680ea4b68bc615791de18681fa080c23e0fb41fb07188c225882aa92ea3ae3488d262e78e22379a1ba30340532f1898615780526678f7218a405303a80024b68d7a189881223089623c38f1615791de072861a1818dd60928a622a08a8a08081fa39e8a1a09f823e04b8d4a01442631e782623779e9d055c61207283027ab82bd054c09a489809a14b40af23281c613f868d026c0ea157809a05480ae623951666795f641f817662740af054809a000956e02b955e667947216988e64ca879a35ea38a54b955205699ce33ba13a52540af000999e51c85a6239932a1e680ea55094722398d7a05d952e554866205699ce7cc85fa381821202ba18a29694e1054c09a03a855e1068152624951a66795fa41f81766284153106809a239855e66784f20db850a35e815241f82761008d2633e83ee239932a1e6a38a61b8f8e5a14153157932a049879a25b80ea263a38a57ba3ae316817e162855e8e295ee05581264ca879a8eb8c5e35e95e625b8c2605441570498d1a37782aa8daa485054c3ee57b86621b89012406812620080ea263855e7d5876e52981560548c8631f8b222c7832a09c85423cd85ba0c38f250cac9620988f6e1fe87fe6548af20ca89c5142c09a10684f2239932a1e6999e03a95ea35ea38a61a988205c8dca82496810dbc8e64ca879a7fe83920dba38a5428172372a09252144f302688e64ca879a7fe999e10680ea15784f21428126143907e09d84023489f1a8268176625450f84c8649142c0563dc95e913cd50654383920db8ba22d581763818172542447709d8645106c09a1068caa000971e6a682ea51d87ee54c80ea8ef879a530812a8e29556841815a9328dfd106c00202680ea35e8caa8ef956254c841266787ba22b94c204a8ba28408176555436f35e95010b4c282098413b030a371026c09a16241178b88e9a18381c204ea3cd026c09a045940203a988e545855e25b82d251e98790b4c12607182aa3498cfa3489fc223180c2591893e837a4ba07f814e5ea9666185411702680ea263855e04593fa4d0812635e896e31093f60fb814684c836e20088ce7b58c268e28e321588f020a48c5e150841a0b44117026855e03a83ee045812a0518c4225b898e35e847684c836e20088ce7b58c268e28e321588f020a48c5e15080be0b4447735e950213f80c211d950a8e2836e3449ed111dd50203083ee04a80ea0518c4225b88ca263875a1ca845a517836e0a488022339ed630985621508f0231782d1045d506187823e92e80c235e9869026c09a00081164d695521f7971e11d80ea000954235e8e7654b4117026800203a8caa25ba3be4d795568d8a38a54c8e76558409b00080ea04587ae04084f24d6954228d80c213b8e76026913255785be33d44f31eb868600084f232aa3be4d78582142812a39d8cf644c85be558450b000a3be4d7812a02641a733e966605381a5045c00235e8115139dc0a48940eb84480e911dc4e655743c37ed9e8907ce15a17d41732d68c8667340eb46480e904eda6e0944117178952d03ac96a3b58b121fa9e7e21c847603a9cae8539ec201d817204e40eb79f87ea11d8ed6233887625a958a15780ea0db81f20f081165008dda4f641172c481ca1408e1a2a19eaa0aa82820459802602875618392ba19880c21eb8fad140cb120c088ee18386210f0c36e2c49f7631083ee079a06a2e783c24778fd250043c307288ee3868cd62a182aa04886264ba92ee1868bc6094a1f268386a20f09c5507cd5024d0920e545950a1eb8fe2143948503ad58a00080ea54b92264d695521eb81f2140949507cc0024d68ed6233955e1fa81e60739c4503ac00279f87ea11d8ed621d81f232a80ea4d741f307c800279f87ea11d8ed6233850a170920a1778f2e49ca3d6079a4a248181ce39c45c379f87ea11d8ed621d80ea142958a1708caa0008ed623387ea55587ae079a3de71145c300085e107cc00279f87ea11d8ed6233887a21d886a07c8b12562a2ea7dd86ee19d85c232a935d170c00217081e60008caa54ca3de55585821eb99fd19dc8361cd9f26037801e196466b04a8459195d12a0008fd5192d5f2000946d18dd2ba000920918ad23200091f9189d2d60009211187c4fe623461b18691dd020c0826c2461b13f92e9185c4fe57d45f717da23a5eb46074ba8ba23cb45f719595ce56c45431509149178ccaa54c45df00085c332a9229116c95a5c043830e099b90e9da121899cd50e0d10e691436f139950d0b4d9b267483aa66d418f542920e1e9950502ec05a68840a7022836d027d25a592926101ac06a0f8806a) (ReplayFast.packedGroup 6 0x2ea8c5e1839e5a62383021d9871e07e8a5e1da8b89041c1064ae8f12078411f06690ea0b4410726785b1025c10604780960b5832a000805246c8e0e053a09e625432b041897e02542d70418096068800225f980d041c11e0258ca631e81a200081060b598166238c422c4897a81c829e2e781fa0748d1d0b5c106229811e0258052255899e000832a05891b238383ee053840662041630d391b1054c1620db411f08c80020548096014895600083ee04891b2527814e04793a108cc99e0ca4097068863608c82d60008f2e22981d238383ee4b7813216180950b5cc7a26785b231080023c487a24b6423308c899e31e8e2a0b58f2d08cc99e31e85b204180024b680520688636310821a48b8232004803619642330688636310a0722eb8b9e7d1855e00083ee25e922e0548292266895608c81d249588220c98e1a35d848a12184c61038e5e4a7436f07483a90d3c3f289243032008b290b5c1d210742d325d8bb22d0905a18090650acc8f20ac9099068c99e144858a4e08069021c63a25d88022ab90762ec808600e905a34c411f1eaa43900ec03a180891d021cbda4e44053014899e0bf82d60ca40532678002014808622f81c610685b20c0a0de3419a4e0ea83ed021c05200082d1014c41a0db80860478726071899e0bf81e60148c4207180021bea07204183ee2e781a20ea411f26780020bf929e3c68f1201f9101021c8be25580861e6842e1ef845a386834e0e4811d116c0023358a86837a0325de442f0008636729929d0dbc41a00089563dd91de50193be0329cde4f681e24ff897e4fe836e0fb8e1a2a183a9106c99e0bf96620ca44071ec81224e8440307999ed0eac58645943931be897a1408105021c8be000928e4cf80850dbcb1231080023de8f7601f80ca81aa43e4ff408739280865de432b00083ee162830f16180690c0d7ae32997a90b4d40232994050afc57689b40eb1e780e904ec7a604e40d748b80d5029c192029429b00f898908cc88208c40d70a680d50aac57a17f41e30788469026c002026429f1b987ca7a59f064a0424353494ce09094d509fc05a73c424b088a305085cb1225e9cae853807603da151080c7b64b541fb6288ca662741f737ba26d06ccfee0009141069d7a600094dd05ed47600095f9058da4e89c4153229a24d047c17a00093fa5e7805660188b231da0dd00fc58a82b803d045e0ae16240eb18488aa198829d026c50613484da52540530518d5e040403f026800200f811e57e827645380ea62480527cd896e15792ee0bb812641f81b262898ae8d8a11661f403f35e811e0149f3603a82ee04581b22ec803d045c052026811e35e8162157811618a8f2e18982763ba4117014809a0478d7a05880ea15781a604581d204980020aa842e0548d1a85a95e5069df3610182ed058df360bb800203a855e19595ea61a81b209d80564b1a2ca3468b9e7b68bf6822979d057d93e822411f014809a6678d7a0d3999e069999e03a817a8bb879a25b855e1f7816205781fa07d8636047862507dc15e1fd8002049842e07d82aa61b980230a82d234641fb25b800203a855e310820207dc0020578a1a0aa93f661b8d2234986e27c68de61c641a707980ea00080ca00092da4fe986a03081460fb823e03999a9068cd227c688ed058c0024ff8f2e499968a04984f692e415300095b20589799045c0021928f2e01584765e840cb0709076344409b014a2ee02687de032922a55581164d7999e0549475045c0528bb87de032955635e9532546922a02680c223184ee39d95622ec8115032c0528bb87de35e809a157898603281a248391ce189921a66786b6198862a3cb87f622a81a64818bce084821621941a303280528bb87de35e9f3602681a24d08392540950a1ada1065438df237d81a62a59fca5328b568628bce16d821207d41a303280528bb87de1e6809a15781a207e999e1ad827e51a954a169810204a824a7ff948d092ccf233e8a9636a824909fc10204a827e51b85a604ec15a6738cee04e427f256861222a845a8e080c6377817251541fb7cd82ee07e8589092cb56862846e17c41fb068a2ee1f7934e03a84d6040935273188aa11680c64ce41a38bb87de35e879a4d195226679462169815a6738cee040813b04a81a1032c05235e9f3625b809a03a82360bb813a48386260328f2e2ec90761358f02070863628a859a2f08bde4818a068559321032dbfa03291fd04ec0527cd82360bba2ee1f78d7a026813a540950a23180c216284d6040866a543413b0149f3608d82ee026858a8bb87de03a855e1358292051810204a81fa23180c204e8d1633b9f560928e76552424b11686721f894d907ec2360798c421f78d7a25b80ea263855e54984ee22c81ce6518b821508c666b79ac62e783aa29841531e9815a1f58151069c77e2fd8a7a2e78ab9054d5328418dfe1d0a13a526409b01480ea026a2ee1e69216551934a667946635e87de5479536056817233ba13a522409b08d8052)) (q (ReplayFast.packedGroup 6 0x77d402f7169c3610f9c49008c05a741401300b80de42b80ae45180220c4831e3f180524058212004913622981d200d914e7dc858e0b2844a33440373f181d2014901608485b602182c9004c01200b8fc6008805240580de42b80ae45183120c78bb2930803a057914d004c02e3f18022014901603790ae02b9146267803600483160c781de03282f202a9bfe1259bf5037c02e02b9146008899e0c48036004831e91a8f7622f8fc607780ca014895640582f235c9bfe6fc855e10d8fdd02bc02e0088ca64539ff600880ae00b80de405883e3dd84fe0c483160c790ae0369cba12580a9037c02e037802102bc02e00880ae037c0523f140af00b90160088ca6453819a42b884682b90e900ed5720708666157843100bc02232c8cae0008ffa0a88ff1008c376004803600b81de00f83120c780220008d863d6402f008800200f802e30d803a0ba8fa6037819a02b8fb5037c31a0c782720a185563ef40af008877a15e8101008c02e44f803e3f180ae008901625b80de43a812606690ad049c57209d85aa5bf884634d914669381da4b19135037c03e172a3d902bc03e0c48036004831e0778d7200882ed02acf763f181fe02b914500bc1860dd80aa405802300d801200e82ea0778fc600f8312004831e00882ea3c48f76071802e562912203780c211399e611099e900bc312004802e0c7865604f81266b09aca1109ad102ac1863f180aa0dd803e27e831200489da0c7821a45180ae3dd896e239843206c89b22efa28a3b587ee19441b30dd81863f180aa086914602b8f76239803e0c68312004802e41c971e3b581b1086c37600f83120c7843206180aa07fa46e0848fc60dd8b9e2ec91360748cd23c488aa4ea9122562912907fcfc600d80120778f762b8907644d418706183760008caa3fc88e24ca803e0c68312004802e06881b32e0813e215403b6a6803e0c48036004831e07b803a11140ab02a818745380023fe40ab005831a0c7837600f858e15289fa27c8036004802e27680aa43a85ae0d690ad02ac31a0c7803e163854a000859a3ef403b27e89da7cd8bbd00cc92a86840270058c6a0c1896e2389e8d005c03218289f627f89d648b803a009833a2d78c363b1a31616381b2005800201490b244b912640782120df40170058ff632c8fc9009c02600ec0321f781fd009c186005c0162ba81b1005c01600ca48245480023ff401732b801640780523f2401700588be1808cae3c68b4248b913a44ba07a02a8fc9005c0163de80023d740170868016009803a834825a038845d086c21a17682ea06c8052164421b2ba82f507fcb521e141db30d8f6906fc2fe0b8419b2fb8249058d88a000953d042d81600094f9028c0a216e81fd028c0a220088da088a3922fc89e2042a34622384b1042c0a219b89e227989de27a8aa220088da088a392263899a272897620e816204286ba0bd8259058cbf22daa31d042d0a62e240a32368222278821a05889ea27889ca42983560288bf227981da25d8c4206f85ba09b867e29d8b7e31c40a3086897606688da20082220a589e6076823227a89e227290a60d5803e2fc858a0bd8c4216e853614c840a03d80a265e99723b6994d028c80241e810a028423307682221628c4206f8659058e3460589571086cbf2088835612d41ff08880b107ec58615b857a53a41db088897607640d7035857d07dc1f66aa83c66f241f70ef83ba6ae41e307883be0ee9b09078dae60f19c81076c8da07641970a9a20606541db076a38d072c22241584a9068d96e0a6419b236833e5c3869238b417f2748425058ce662bf8106099411f719843a71a41070078c51035c08601a40ab3929fc23919a4e3909eda09d81ca07f9cf674ea4b5025ddf22a68b55021c5860404053058811e173811e0a4810601481622368096021899a000915245398ba22e8976310907a1b783ee04880aa6288642624a07a3919a4e378817e0ea40ab0418002047816225d83ee0488c420a4899a41e86de021809662e88ba014914e23689561ec89a63908e467d59a4e37880aa0ea987e07080d620ea02e624417f0709a727964163047a0ae0418096021800262e98ae0748ba225fa04e62487c21ec8b1225e987e0a798a1047c1a2000809626781f5041c23282b800202192ed02ac0aa88a4097021805200081060259f1e454914e310807e62b81d225f9892058a072727987d041c08600080967c792ed025c05202181a200090ea0ac9819021c1a2014899a267800231e8ca6025897623681060478086605914631080d605f83ee309837a04887be06687da6c981d70c980b5066c99e31e809601480860008ca606898160479146035837a04181fa1d391b1021c0520258976047863e06888da086899a2d0907618081d60218c42196408700090ea021411f00080520688c7a329809604188da2008976086899a255899e0479816147a2be4518292310a1c638e89460fb8e4239186de04885867d59a4e378806a0ea81c27ea883a) (ReplayFast.packedGroup 6 0x2e19156098869e92e43133c580023b94287014857d095c2860eb8311089c2566d183a26c8403b089803a0eb83a26cc42870a19b590d5db320ef9b8d0d3dd7e6e583ba78c433b7329ca20eb9af10ccdcda0c7dcca0f19af10c6dc7a74183be739428b1b1828a0ec83be74a428b77683a2760407376d9e060eb83a26da8072754411f04782890c4dd1e6cf83ba76b430b6ea9e520ee9d890addaae6aa83a26ad429b25b886e4ca411f0479b6e0ee9d550a1db3e0e89b1907dc1f61a0417f0cd9ee6003817d069c1a672042537d08145093c9de27b8185081c5ee01a41c38a0927d04ec31e2e4815d030ce52126405735e8caa0ca8002068803e01589665c79a9a1f7813a0a18ff25548c6e0a5818608180a22fc935a0bb856243780c208b9ec629a833a0ca80c25c7879a0ad8252070a28a183824e0a642b77f0829b369831204042071988002550898653885a22f3820666786c251c420700082b6538935a15888c6030820664d83c10a1c1a20a1805504ec28654b405732a800200f805654b8fce2388319015ccaa0ca8002068803e04e9542015a2ee7cd87f622a87de54d86620c2934a0bb81e603081ce0a694d203999f217485e667d430b00f81a225b800232a954219580262eb8ba606189de078413b32a832a0008332557834e4d6830a667947205d955204e81010d3ce760ca433b1798c866a0433300488e200f83190cac00200f83162388ee20c6c96e0098ba62eb94ba061431732a8002489431315e85f1061c1da0618c710c2c002169859a51c8cfe042430761b800254840bf02f84210c0c6960c09d1e0ef9db90c0c3a20ec9d550bcd8921ee987d0bad20e541950252180c638242e31f78b520f582d10b5db5e6979e161189e110b4c7921e3887285742c3014948503ccac203c83090adc00213094e10acd51601498b10aac29216242a303e81450a7d7a601494c909cc2f672242434b9805248340af1ac80ad085db4a0f49b91080dce66c083ba71e41ff00f82f5077cf2e4b586124b64097515809652141ab62687be08041a77219c766ee9a0a11f9c79032defa032402b14c8029032c10201680ca066c532162416376d9e220ed9b69053e1ee38f4097025851216240970698242818816209081de06980962f7822206a826e14a88f22fd877e18c8a26000801200f810208c8c5e7bc949213a83263c9998e664819a051409707781a6088824205380020048cae32ca06209c8bde2fd877e09b81aa2e78a2629981020858ba6318a4627bc956254c949a02584ea0c9829e663999207f4273000956d09be44612d41b32df877d069c242077814e09b803e06980020048cae5399f7214981b109bc14e000803e0698cb2538424309b81de0b482420008cb253e426f090800232b94fd090c00200f94f5077c03e07782b6077800232b94fe30d8cb2077814e0a89fea5e441df05381de090821732c8002085a06293094e1085c01200f8215090c1de053801200f81a6818821701f8569077c1de0b0800200f82f24d5955a07984ee0739c01077c14e000801232b8cb20858c4253994e282a9326077894a2c68241085c0020538cae085894e229a0624d784ee1a2849e0738b9e3418a96493a062000803e310a07215a84122f78539085d196536414f0538101084c58a004807d058c03e15a414f157816232c84c2084859e09b82721de8d9e36b89067b69f968fb814e0aa82169148e3a0ac82a260a9ebe61242b30009c0a54b9ebe55442170aa8216058821215784c209b8cb200482d60ac92cd0b5c00213942ab0588cae000922a058859e09c8d9e7b6a3ee0538dae7e5855e1de890632ba45238e82aa00095550aac0027af9531085c16216782723679eda8fb814e36b9f963699fc2157877a2418cae0aa82169148e3a0b5943a7af941d0aac59e13082c20aa42d722f96fa0649e890aac03e0be9cce004838e0f48b2d085c00232b9229058c116058800200f9569058cc7a1678002004803e157858a15a807e55682aa7b688f68fb8906245814e3ca9222368815a378954e0859ebe058952a1ee812a1c542ab000803e36782aa52442d300482b10b2cd5220542b700094f50a9de7a6049511066c9de1ba81990a7c00232b9545086cafe086402700f80250a6c9862f382067ed96450a5c03e7488bba8b8428700f8bb22d09d223c040fb7ba8b9a3f6897203e427315ea46509bc5963a39f2d096e33e431413f0cfa1ce7be813d092c05a7204017005852108cc0160ff422b0058371086c01608a41ff005876501fc01601f41e30059065077c01637a41db0058a7106cc0165d5419f005a321066c0167ca41870058331057c016280413f0d8a309049c4c613e97a9047c3be0f19b19037c4ca13184ea13d93bd032c0ca067811d032dbfe70084366fc40af1b490de5a440ab02a948613194c902ac4ea130947d021cb7e0408b120519b1a0eb9d4631784de1ce403b74c83ba6d4403707882b500bc02e00d9de61159e2900dc02e11b843a))) (q (q (ReplayFast.packedGroup 6 0x12a8bde12e8eba14c81ba2bf402b01e809600a853207240230248116009803e040805a0fc8b760208021016c116024969600f968e010800604080860169d0a016803e02280b632983de0fa82ca7269bc2092832e09a408700f809202040430018092045803e0408b7e2dc8b867bc80425a580860f583ea020808b0d18c8609f4087009808602280220f4819a025c4aa036864e1249669022c03e020c0820bd40870f383e20214023008805a02e81926f0408700f858a02085120bd802201680ba40983460299bc1010c1027bc8b862dc8b7e00f832602183e20f7858a0b78041021c00613184fa04083267bc8b862dc8b7e024803e162802e010c2f603280f900bc2b20a785c68144007024803e040802e26682aa001858a31085c60b783d60f883f205b855a0208326756998e74780862b08f2675580f620d80d205180421199d4e1bea45a25e81ae3198812289851604e40830b0968d012c0e602f8149001c58a00b80927bc8d528739efa01280060f583ea020822e8fc833e0c8811600f855e3ac88421df81060ac40830aa817e1628c4215640077b989ca0cd80060aa803e4e5835e02083d20b782ad020c40a1718589012c1020f6800d00bc1020248116009802e2c68b5201283260f68b6a00f82f60208249012c03e5a395765a182c6521402f045803e0408096075809603b802e024811600f855e012808a041e27687c857d022c0ca00f809262c81160098102022988e2c482f603e408b04a87be6c9404b02580ee00b8092045802600f855e040879a2e080ca01298ba57d98b262aa1363908e46358808a04a988e1f48172627408b0f2838a022404b025802e00f81060bd81022e08b860248116009803e092804a71f83d656380b63298a8a6ee95fa0568789041c0ee024803e15798a687c9511025c102024811600b80ee04180960c980260468b9e07f858a0328c426b9a07204a8122541411b0408092045802e03b8106025832600f81020bd82720328c5e03e40975a28026046803e5a380262c4809625f9681046c03e5a3894e2e28aae59f8e3a3919a4e0db9485041c0ee00b8092045802600f81021e68b822e1858a0bd804a0c9968e5a28152025404b7219c7e720824a2928ab60f483d60f3853271c9bba7178f460128e6103bc21203b40f311e87c290d408f023968d03bc02e045810200f82f60759c6903ac05a38f998a0ae40cf0518e3d020defa87380ea0168081009c0264bb402f0409ee62749efa8738d528fc80660cf9ef200f800e0f3a31200b80ce0bd8079033c2fa7359cd272492fa6844093040809203380ee0c984ea03c40fb38f9ae67209c8671e83d60f39bba05a9c5d03cc03e0bd9c69032c03e16282f60518c4265c8b1203e80ca72040ef033809213a8102000803e37b858a17182de0fc80ee0518b121468326004803e71a82fe078857d03bc102162803e17182de0f580ce02484ea0c99d1e0218f2503ac97a04f40cf0409efa8739ef202484ea00f800e0f483d60f382ae0b7806600f82f60e94093000803e52480920fa83f20008cae3b19499028c0de81480ad024c00200f858a1dd8095022ce3e07f8855012c09208e400f3c9816200380660e0400f02880ea3c9804a1a780ee00383b60e59d8e3708cda8fc9c2a0f89bd2062808a12f81c6033400f6cd9b3e354a3f27b983366dd9ace274800e115862e0f89b5636e83e66ac842a3569b7214480f103bc0a24be80eb3c980ea0ed833e76c40eb3c9833e6d840a33c99dba01983820288d5278a40a30cf9e1e2e7a3f27b98336712802e274800e18b842a05f8dba144848e3538d5a0d29d9a0f883e66f780f2789407f03f83d232696e22b740470118c3600488e22f58c22799a0a249e8ac608c404700f8481009c026011800232b9221011c07e3cb804600992e631e85b209082f6483862a07480a24ae8c4203a929e52c85b64b6997e14f40eb918854e041921d028c026090862a48392e601f8f2e229804631e85b230b8bfe097a20d01fc0460098f1231e85b201f821e4ae929e090920e1978629011c0263c48c7a16c84524778c7a00985b23cb81ce0118c164958aae13d80e602f8401011c0262e782424778f2e011855e48c9d02483404700981020c3920d009c32a06892da3c38f120288bfa00f899e0c4a2ee35e80264248cb61e687de4b58b9e3cb81de3b38ed24b788aa2d5a1021fd8ce23818e127d59eca19ca0c68f3808a03b8c820118cc2059820a59540a300f896e0c581a235e81564778f124ba92da590920e18a854605d82761e692de03a829631b8186028929e8228d36693923e04040eb4b686e24b5866209d89622308bc63c389860c48f2e07787f603a8c7e3338dc63668262082820e3738dde04c811a04b8cca1a98afa1c441570158102483815616181a2483823e068814608d803e0719ad20798b825c74157068920e08f81464b6896235e862608d896e00f8c7230a8c4218d85760a099560558f2e5c7a38a2338c264b7861a) (ReplayFast.packedGroup 6 0x4800606c9ff6012400f00281020018012003800201782227fd804a1dfa46a2fd8bde0388aae913801a0078352086400f0018102000800a7fd804a004800a0888016040800600380021df88f22ab8b8609983020a2806e081814603d8472090a15203c4017002800204083da0048006128807e01240130038002001810200882fa0098c060f680fe00481c201780e61f98b8a1af80323894013000800e008810200182fa0098c060f383d60f6806a00480162e1831a00f81a60ef9d0e7269cfe00b9bc1005cb8a00a803600583be93940377209c7e71d92fa71740272c481460004023002800200180222508251008c00e47440170ef9bc272681ea74240136829a160ef9a21003c026000c00e00e83d200882da151800e00e83d200882da01180160b8801200080060408b8207d8056555922a0568179008c102001800e004803a0b8801600880420bb80362e08201010c00600e80460f4800a08b93967b3892e0a38259008c002068802100ec012000804600381a2001810221580422da8b826d282d2008c056555922a1e99545004c04600381a20018102013823e00488560ad8b6a2e0803a6d282d21d892de62087ba35e8305004c012005dff6002401300483d20f6810200381a2013823e00180221aa800e06883da00480220f48102013823e00180520058c860c283be6cc40530038012002879a0f48046248898e151896e08b93967b3894204340130f383d20f6810200381a2013823e00180121619b1e6de9b3a6e09b8e2e08b8632191560da9695013c04600381a20018102483950604a804e0f683d20b8818e014801254640530018102014801632183560c2405300181022e09ba23218215013c1a22158b6a2e09b4a0b4818d011c00e0688102013823e011920e04a9505011c10200381a2013823e0f5804201583f5010c0060409ff6011809a010404f0f5810200188562e09b4a0fc803a0fa800e0898c8601385ea010404f06883fa008d2ee62482f21e9a0e662840132278009003c00601a800e2e081020028022174822e89f8b022c280b2057804e07e400f0018102003885600483d20f58051008cb7e001810215182f601a819608083ce3ee857a00840532cc82e5012c146068806a15f856a7d182bd00fc07600180fe050873e7d1825900bc1921a687620d9809d00ac73201d8141009c1a205140235a392561ec87c20239686909967d005c34e00583c60ef9b21005c67a75840130bd8035003c2fe00d400b00480060408022687800e00b800a0018102008800e2e08b028bb81e2005806a039857a16182e9002c02200a803e0e3800a0518b82001810200983d60f48c4204080520a481820b781120a640278738041002c03e2c28b822df802a009800200880060408146030804a0cf84e20d086ce00282d68cf83ea01c805a1599b5a78081366f6405b04294822a294ed012c0420f49dfa6d783ba752404309582cd00fc00631a802200a8d52001810200bc146047402b00880060038101009c0220018102009800f0038b1225e9f460168c69003cb1225e800e01040270098022001810200a802e25b8d7a03980be05199ba003823e0ba402f37b8006040803e2df8b822c28b02051804a88d9b2e00b839e0f483d60b7404b01286ce0cf802e0f483d606f887a374404b01281aa0de403f001803e040405b84b84a60c0403f05182fe0cc402b0098022001810200a8b4e08a819e25b814600f402b001810200a8b82014c546016402b05182ee0cc4027001802200a9f46001908a040802601482f607c85d5014c102001908a00982b201a82a6014a255010c11e0cf875500fc2f60cc402b0408006008802600a804282b805a00f83d646c405b05182f66bc823e15f4043001802201a810205182a601082f60ce831e73683d20e381f2733404337b828500fc5c6154402f095806900ac0060408022009800606780d5009c8e6068896e4ca8146003cb822e1800e0478c7231a8a420d08c420028add008c0060408022026803d008c0de85181e22eb80aa093858625b8069001c102004809200180220198026162802a00b803e078839a2c08b3a14680cd00fc1265a484ce59a402f0018022040802a009858a3108066004822216e881a02c81da00b88da03a83ce091402f16e8222019802e222a0d201882a207b8e3e10584ad00bc5ba02c8066053826e12c81b609e402b02b8fe60374027024803e0208006131809200f802a00184c613e809200f82f600f82aa4e5858a0f8802d008c00600f8102010802200980de01e805a0be82aa4e585d20f880a1016c326016407b001802200982ca1ac405b682838671f4027001802213e81020c9809204580260168126088808601e9eb661e80c6682408700f82b20bd405b02480060108022131803e1df845e817802b0a782f5008c0420018092045802600f968e00a80222e0805a020a05e11780b5016c0ae4de90861d786d659f402b024804200183d20f3808600a80ae0379eee)) (ReplayFast.packedGroup 1 0x800668740030028002040800e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z900:=zu 17 0 [21,25,1] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1752:=zl 33 0 [32,35,37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2452:=zu 47 0 [43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2644:=zu 51 0 [49,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3528:=zb 21 1 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3595:=zb 28 4 (by decide)
  have Z3596:=zb 28 5 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3651:=zb 34 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3660:=zb 35 5 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3677:=zb 37 4 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3713:=zb 41 4 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3737:=zb 44 2 (by decide)
  have Z3739:=zb 44 4 (by decide)
  have Z3741:=zb 44 5 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3762:=zb 47 4 (by decide)
  intro h16 h26 h64 h78 h87 h88 h90 h92 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u86 := (R u120 (R u88 (R u87 (zu 23 1 [22,21,55] (by decide)) 87) 88) 120)
  have u84 := (R u120 (R u88 (R u87 (zu 23 1 [22,19,55] (by decide)) 87) 88) 120)
  have u96 := (R u120 (R u88 (R u87 (zu 23 1 [22,31,55] (by decide)) 87) 88) 120)
  have u72 := (R u120 (R u88 (R u87 (zu 23 1 [22,7,55] (by decide)) 87) 88) 120)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28021 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1190 87),(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 Z3065 64),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [28,41] [16] 1 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1430,(R (R (zp true [13,31,35] [] 0 0 (by decide)) u78 78) u96 96),Z1430,Z1430⟩,⟨bk45.2.1.1.1.1,(zp true [37,47,59] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3432,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z3432,Z3432⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u72 72) u78 78) u86 86),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [14,35,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u113 Z2521 113),(zp false [3,9,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3691,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z3691,Z3691⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,35,62] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1955,(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),Z1955,Z1955⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩,(R (zp true [7,26] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨Z35,(zp true [14,59] [16] 1 0 (by decide)),Z35,Z35⟩,⟨(R u26 Z1312 26),(zp true [11,41,59] [] 0 0 (by decide)),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2206,(zp true [28,37,62] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1501,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1501,Z1501⟩,⟨bk109.2.1.2.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3465,(zp false [17,24,57] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,14,47] [] 0 0 (by decide)) u72 72),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1774,(R (R (zp true [19,21,26] [] 0 0 (by decide)) u84 84) u86 86),Z1774,Z1774⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,18,54] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3758,(zp false [29,39,53] [] 0 0 (by decide)),Z3758,Z3758⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1989,(R (zp true [21,37,41] [] 0 0 (by decide)) u86 86),Z1989,Z1989⟩,⟨(R u120 Z2819 120),(zp false [5,20,29] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩,(R (zp true [7,59] [32] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [21,31] [16] 1 0 (by decide)) u86 86) u96 96),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u26 Z1330 26),(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R u64 Z3216 64),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u87 Z346 87),(zp true [37,62] [16] 0 0 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1533,(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),Z1533,Z1533⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3575,(zp false [17,39,53] [] 0 0 (by decide)),Z3575,Z3575⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [7,21,37] [] 0 0 (by decide)) u72 72) u86 86),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1833,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u84 84) u96 96),Z1833,Z1833⟩,⟨Z2642,(zp false [3,29,54] [] 0 0 (by decide)),Z2642,Z2642⟩,(zb 53 4 (by decide))⟩,⟨⟨Z1005,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z1005,Z1005⟩,⟨Z2038,(zp true [26,28,37] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u120 (R u88 Z2882 88) 120),(zp false [5,29,39] [] 0 0 (by decide)),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩,(zp true [11,37] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [26,37] [32] 0 1 (by decide)),Z159,Z159⟩,⟨(R u26 Z1414 26),(R (R (zp true [13,21,62] [] 0 0 (by decide)) u78 78) u86 86),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.2.1.1.2.2.2,(zp true [35,37,47] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3319,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z3319,Z3319⟩⟩,⟨⟨Z459,(zp true [47,62] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1611,(zp true [14,26,47] [] 0 0 (by decide)),Z1611,Z1611⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,5,30] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3641,(zp false [20,29,33] [] 0 0 (by decide)),Z3641,Z3641⟩⟩,⟨⟨Z724,(R (zp true [7,28,37] [] 0 0 (by decide)) u72 72),Z724,Z724⟩,⟨Z1882,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z1882,Z1882⟩,⟨bk49.2.2.1.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(zb 62 0 (by decide))⟩,⟨⟨Z1114,(zp true [11,26,35] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨Z2067,(zp true [26,35,59] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2999,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [14,31] [16] 0 0 (by decide)) u96 96),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u26 Z1255 26),(zp true [11,35,41] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2155,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),Z2155,Z2155⟩,⟨(R Z3099 u128 128),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [28,59] [16] 1 0 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1466,(R (R (zp true [13,31,47] [] 0 0 (by decide)) u78 78) u96 96),Z1466,Z1466⟩,⟨bk45.1.2.1.2.2.1,(zp true [38,41,62] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3437,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),Z3437,Z3437⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u72 72) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1742,(zp true [14,37,47] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3712,(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),Z3712,Z3712⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,37,62] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1964,(R (R (zp true [21,31,37] [] 0 0 (by decide)) u86 86) u96 96),Z1964,Z1964⟩,⟨(R u126 (R u120 Z2774 120) 126),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩,(R (R (zp true [7,31] [16] 1 0 (by decide)) u72 72) u96 96)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zp true [14,62] [32] 0 1 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u26 Z1316 26),(zp true [11,59,62] [] 0 0 (by decide)),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨bk43.1.2.2.2.1.1,(zp true [28,41,47] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z304,(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),Z304,Z304⟩,⟨Z1516,(R (zp true [13,38,59] [] 0 0 (by decide)) u78 78),Z1516,Z1516⟩,⟨bk45.2.2.1.1.1,(zp false [5,17] [40] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3501,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z3501,Z3501⟩⟩,⟨⟨(R Z591 u16 16),(R (R (zp true [7,19,28] [] 0 0 (by decide)) u72 72) u84 84),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1780,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u84 84) u86 86),Z1780,Z1780⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3762,(zp false [29,53,54] [] 0 0 (by decide)),Z3762,Z3762⟩⟩,⟨⟨(R u87 Z979 87),(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1994,(R (zp true [21,38,41] [] 0 0 (by decide)) u86 86),Z1994,Z1994⟩,⟨(R u120 (R u87 Z2823 87) 120),(zp false [5,20,54] [] 0 0 (by decide)),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩,(R (zp true [7,62] [32] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [21,37] [32] 0 1 (by decide)) u86 86),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1365,(R (R (zp true [13,19,47] [] 0 0 (by decide)) u78 78) u84 84),Z1365,Z1365⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3258 u128 128),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z360,(zp true [38,41] [32] 0 1 (by decide)),Z360,Z360⟩,⟨Z1573,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1573,Z1573⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3595,(zp false [18,20,29] [] 0 0 (by decide)),Z3595,Z3595⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u72 72) u86 86),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1847,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u96 96),Z1847,Z1847⟩,⟨(R Z2651 u56 56),(zp false [3,39,51] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 54 5 (by decide))⟩,⟨⟨(R Z1068 u23 23),(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2047,(zp true [26,28,59] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨bk113.2.2.2.1.2.1,(zp false [5,30,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(zp true [11,47] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z165,(zp true [26,47] [16] 1 0 (by decide)),Z165,Z165⟩,⟨Z1418,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1418,Z1418⟩,⟨bk107.2.1.2.1.2.1,(zp true [35,38,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3328,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u26 Z478 26),(R (R (zp true [7,11,21] [] 0 0 (by decide)) u72 72) u86 86),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u87 Z1615 87),(zp true [14,28,37] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,5,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3654,(zp false [20,29,54] [] 0 0 (by decide)),Z3654,Z3654⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,28,62] [] 0 0 (by decide)) u72 72),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1887,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),Z1887,Z1887⟩,⟨bk113.2.2.1.1.1,(zp false [5,9,29] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 63 1 (by decide))⟩,⟨⟨(R u88 (R u87 Z1176 87) 88),(zp true [11,26,59] [] 0 0 (by decide)),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u120 Z2078 120),(zp true [26,37,47] [] 0 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zp true [14,35] [32] 0 1 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z1302 u90 90),(zp true [11,37,41] [] 0 0 (by decide)),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2178,(zp true [28,35,41] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨(R (R Z3103 u92 92) u128 128),(zp false [9,17,29] [] 0 0 (by decide)),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z261,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),Z261,Z261⟩,⟨Z1490,(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),Z1490,Z1490⟩,⟨bk109.1.2.2.2.2.1,(zp true [41,47,59] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3454,(zp false [17,20,29] [] 0 0 (by decide)),Z3454,Z3454⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,13,47] [] 0 0 (by decide)) u72 72) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1749,(zp true [14,38,59] [] 0 0 (by decide)),Z1749,Z1749⟩,⟨bk113.1.2.2.1.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3719,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3719,Z3719⟩⟩,⟨⟨Z883,(R (zp true [7,41,47] [] 0 0 (by decide)) u72 72),Z883,Z883⟩,⟨Z1973,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u86 86) u96 96),Z1973,Z1973⟩,⟨Z2804,(zp false [5,17,30] [] 0 0 (by decide)),Z2804,Z2804⟩,(R (zp true [7,37] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R (zp true [19,31] [32] 0 1 (by decide)) u84 84) u96 96),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u26 Z1320 26),(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨bk43.2.1.1.2.1.2,(zp true [28,47,62] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u126 Z3203 126),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z318,(zp true [35,47] [32] 0 1 (by decide)),Z318,Z318⟩,⟨(R u26 Z1520 26),(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk45.2.1.2.1.1,(zp false [5,33] [40] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3528,(zp false [17,29,30] [] 0 0 (by decide)),Z3528,Z3528⟩⟩,⟨⟨(R Z614 u92 92),(R (R (zp true [7,19,38] [] 0 0 (by decide)) u72 72) u84 84),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [19,21,59] [] 0 0 (by decide)) u84 84) u86 86),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 48 4 (by decide))⟩,⟨⟨Z991,(zp true [11,14,26] [] 0 0 (by decide)),Z991,Z991⟩,⟨Z2006,(R (zp true [21,41,47] [] 0 0 (by decide)) u86 86),Z2006,Z2006⟩,⟨(R u120 Z2867 120),(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(zp true [11,14] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [21,47] [32] 0 1 (by decide)) u86 86),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1385,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u86 86),Z1385,Z1385⟩,⟨Z2242,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z2242,Z2242⟩,⟨Z3263,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),Z3263,Z3263⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(zp true [41,47] [16] 1 0 (by decide)),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1579,(R (zp true [14,21,47] [] 0 0 (by decide)) u86 86),Z1579,Z1579⟩,⟨(R u64 Z2452 64),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3615,(zp false [18,29,51] [] 0 0 (by decide)),Z3615,Z3615⟩⟩,⟨⟨Z677,(R (zp true [7,26,35] [] 0 0 (by decide)) u72 72),Z677,Z677⟩,⟨Z1856,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1856,Z1856⟩,⟨(R u120 Z2660 120),(zp false [3,51,54] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩,(zb 59 1 (by decide))⟩,⟨⟨Z1100,(R (zp true [11,21,37] [] 0 0 (by decide)) u86 86),Z1100,Z1100⟩,⟨Z2051,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z2051,Z2051⟩,⟨(R u26 Z2962 26),(zp false [5,39,54] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩,(zp true [11,62] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(zp true [26,62] [16] 1 0 (by decide)),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1422,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1422,Z1422⟩,⟨bk107.2.1.2.2.2.2,(zp true [35,47,62] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3382,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z3382,Z3382⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [7,11,35] [] 0 0 (by decide)) u72 72),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1621 u96 96),(zp true [14,28,62] [] 0 0 (by decide)),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3672,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z3672,Z3672⟩⟩,⟨⟨Z775,(R (R (zp true [7,31,41] [] 0 0 (by decide)) u72 72) u96 96),Z775,Z775⟩,⟨bk45.1.1.2.2.1,(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,9,54] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(R (R (zp true [7,13] [16] 1 0 (by decide)) u72 72) u78 78)⟩,⟨⟨(R u88 (R u87 Z1180 87) 88),(zp true [11,28,37] [] 0 0 (by decide)),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z2086,(zp true [26,38,59] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨bk107.2.2.2.1.1,(zp false [6,29,39] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [14,41] [32] 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u26 Z1308 26),(zp true [11,38,41] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2201,(zp true [28,37,38] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk45.2.2.1.2.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨Z267,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),Z267,Z267⟩,⟨Z1497,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1497,Z1497⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,5] [40] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3460,(zp false [17,20,54] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u72 72) u96 96),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1756,(zp true [14,41,62] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3737,(zp false [29,30,53] [] 0 0 (by decide)),Z3737,Z3737⟩⟩,⟨⟨Z906,(R (zp true [7,47,62] [] 0 0 (by decide)) u72 72),Z906,Z906⟩,⟨Z1982,(R (zp true [21,35,47] [] 0 0 (by decide)) u86 86),Z1982,Z1982⟩,⟨(R (R Z2812 u23 23) u56 56),(zp false [5,17,54] [] 0 0 (by decide)),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩,(R (zp true [7,47] [16] 1 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R (zp true [19,62] [32] 0 1 (by decide)) u84 84),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u26 Z1324 26),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R (R u126 Z3208 126) u128 128),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨Z341,(zp true [37,41] [16] 1 0 (by decide)),Z341,Z341⟩,⟨(R u26 Z1525 26),(R (R (zp true [14,19,21] [] 0 0 (by decide)) u84 84) u86 86),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨bk109.2.1.2.2.1,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3569,(zp false [17,29,53] [] 0 0 (by decide)),Z3569,Z3569⟩⟩,⟨⟨Z618,(R (R (zp true [7,21,26] [] 0 0 (by decide)) u72 72) u86 86),Z618,Z618⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u96 96),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 51 5 (by decide))⟩,⟨⟨Z998,(R (R (zp true [11,19,21] [] 0 0 (by decide)) u84 84) u86 86),Z998,Z998⟩,⟨Z2020,(R (zp true [21,47,62] [] 0 0 (by decide)) u86 86),Z2020,Z2020⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩,(zp true [11,28] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z146,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z146,Z146⟩,⟨(R Z1409 u92 92),(R (R (zp true [13,21,38] [] 0 0 (by decide)) u78 78) u86 86),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.2.1.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 Z3283 64),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [41,62] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1588,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1588,Z1588⟩,⟨(R Z2482 u128 128),(zp false [3,5,17] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3619,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z3619,Z3619⟩⟩,⟨⟨(R Z694 u16 16),(R (zp true [7,26,59] [] 0 0 (by decide)) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1863,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1863,Z1863⟩,⟨(R Z2678 u84 84),(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),(R Z2678 u84 84),(R Z2678 u84 84)⟩,(zb 59 5 (by decide))⟩,⟨⟨Z1104,(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),Z1104,Z1104⟩,⟨Z2058,(zp true [26,35,37] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨(R u126 Z2984 126),(zp false [6,9,29] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩,(R (R (zp true [13,21] [32] 0 1 (by decide)) u78 78) u86 86)⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(zp true [28,35] [32] 0 1 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u26 Z1426 26),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk107.2.2.1.1.1,(zp true [37,38,62] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3393,(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),Z3393,Z3393⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R (R Z1646 u16 16) u24 24),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3682,(zp false [24,29,57] [] 0 0 (by decide)),Z3682,Z3682⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [21,28,31] [] 0 0 (by decide)) u86 86) u96 96),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2753,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2753,Z2753⟩,(R (zp true [7,14] [32] 0 1 (by decide)) u72 72)⟩,⟨⟨(R u88 (R u87 Z1184 87) 88),(zp true [11,28,62] [] 0 0 (by decide)),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R Z2097 u72 72),(zp true [26,41,62] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩,(R (zp true [13,59] [16] 1 0 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zp true [14,21] [16] 1 0 (by decide)) u86 86),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u87 Z1192 87),(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3067,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z3067,Z3067⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zp true [28,41] [32] 0 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1431,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),Z1431,Z1431⟩,⟨bk45.1.2.2.1.2.2,(zp true [37,47,62] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3433,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z3433,Z3433⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u72 72) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [14,35,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2522,(zp false [3,9,54] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3707,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3707,Z3707⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,37,38] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1956,(R (zp true [21,28,59] [] 0 0 (by decide)) u86 86),Z1956,Z1956⟩,⟨(R u126 Z2768 126),(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩,(R (zp true [7,28] [16] 1 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [14,59] [32] 0 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u26 Z1313 26),(zp true [11,41,62] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨bk43.1.2.2.2.2.2,(zp true [28,38,41] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1506,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1506,Z1506⟩,⟨(R u109 Z2328 109),(zp false [5,9] [40] 1 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3467,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1775,(R (R (zp true [19,21,28] [] 0 0 (by decide)) u84 84) u86 86),Z1775,Z1775⟩,⟨bk113.1.2.1.2.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3759,(zp false [29,39,54] [] 0 0 (by decide)),Z3759,Z3759⟩⟩,⟨⟨(R Z959 u23 23),(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1990,(R (zp true [21,37,47] [] 0 0 (by decide)) u86 86),Z1990,Z1990⟩,⟨(R u120 (R u87 Z2820 87) 120),(zp false [5,20,30] [] 0 0 (by decide)),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩,(R (zp true [7,59] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨Z87,(R (R (zp true [21,31] [32] 0 0 (by decide)) u86 86) u96 96),Z87,Z87⟩,⟨(R u26 Z1332 26),(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84) u96 96),(R u26 Z1332 26),(R u26 Z1332 26)⟩,⟨bk107.1.2.2.1.1,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u64 Z3220 64),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z348 u72 72),(zp true [37,62] [16] 1 0 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u26 Z1536 26),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R u26 Z1536 26),(R u26 Z1536 26)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3578,(zp false [17,51,53] [] 0 0 (by decide)),Z3578,Z3578⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u72 72) u86 86),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1837,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u84 84) u96 96),Z1837,Z1837⟩,⟨Z2644,(zp false [3,30,39] [] 0 0 (by decide)),Z2644,Z2644⟩,(zb 54 0 (by decide))⟩,⟨⟨Z1009,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z1009,Z1009⟩,⟨Z2043,(zp true [26,28,38] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u120 (R u88 Z2885 88) 120),(zp false [5,29,51] [] 0 0 (by decide)),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩,(zp true [11,38] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z160,(zp true [26,38] [32] 0 1 (by decide)),Z160,Z160⟩,⟨(R u26 Z1415 26),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk43.2.1.1.2.2.1,(zp true [35,37,59] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3322,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩,⟨⟨(R u26 Z471 26),(zp true [59,62] [16] 1 0 (by decide)),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u87 Z1612 87),(zp true [14,26,59] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2505 49),(zp false [3,5,33] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3651,(zp false [20,29,39] [] 0 0 (by decide)),Z3651,Z3651⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,28,41] [] 0 0 (by decide)) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1884,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),Z1884,Z1884⟩,⟨bk113.2.2.1.2.1,(zp false [5,9,20] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(m.conC 6 (by decide))⟩,⟨⟨Z1115,(zp true [11,26,37] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨(R Z2072 u56 56),(zp true [26,35,62] [] 0 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨bk43.2.2.2.2.1.2,(zp false [6,17,29] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1292,(zp true [11,35,47] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2175,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z2175,Z2175⟩,⟨(R (R Z3100 u92 92) u128 128),(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z247,(zp true [28,59] [32] 0 1 (by decide)),Z247,Z247⟩,⟨Z1470,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1470,Z1470⟩,⟨bk45.1.2.1.2.1,(zp true [38,47,59] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3439,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z3439,Z3439⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u72 72) u78 78),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1743,(zp true [14,37,59] [] 0 0 (by decide)),Z1743,Z1743⟩,⟨bk49.1.2.1.2.1,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3713,(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),Z3713,Z3713⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [7,38,41] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1965,(R (R (zp true [21,31,38] [] 0 0 (by decide)) u86 86) u96 96),Z1965,Z1965⟩,⟨(R u126 Z2777 126),(zp false [5,17,20] [] 0 0 (by decide)),(R u126 Z2777 126),(R u126 Z2777 126)⟩,(R (R (zp true [7,31] [32] 0 0 (by decide)) u72 72) u96 96)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (zp true [19,21] [16] 1 0 (by decide)) u84 84) u86 86),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R u26 Z1317 26),(R (R (zp true [13,14,19] [] 0 0 (by decide)) u78 78) u84 84),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨bk43.1.2.2.1.2.1,(zp true [28,41,59] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [9,39,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z307,(zp true [35,37] [32] 0 1 (by decide)),Z307,Z307⟩,⟨Z1517,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1517,Z1517⟩,⟨bk45.2.1.2.2.2.2,(zp false [5,29] [40] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3506,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z3506,Z3506⟩⟩,⟨⟨Z606,(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u72 72) u84 84) u96 96),Z606,Z606⟩,⟨Z1781,(R (R (zp true [19,21,38] [] 0 0 (by decide)) u84 84) u86 86),Z1781,Z1781⟩,⟨bk49.2.1.1.1.1,(zp false [3,24,39] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(m.conC 10 (by decide))⟩,⟨⟨(R u87 Z980 87),(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1995,(R (zp true [21,38,47] [] 0 0 (by decide)) u86 86),Z1995,Z1995⟩,⟨(R u87 Z2828 87),(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R (zp true [7,62] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (zp true [21,41] [16] 1 0 (by decide)) u86 86),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1371,(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),Z1371,Z1371⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3260 u128 128),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z366,(zp true [38,47] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1575,(R (zp true [14,21,37] [] 0 0 (by decide)) u86 86),Z1575,Z1575⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3596,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z3596,Z3596⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,21,62] [] 0 0 (by decide)) u72 72) u86 86),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1849,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u84 84) u96 96),Z1849,Z1849⟩,⟨(R Z2653 u56 56),(zp false [3,39,53] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩,(m.conC 9 (by decide))⟩,⟨⟨(R u87 Z1082 87),(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2048,(zp true [26,28,62] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨bk113.2.2.2.2.1.2,(zp false [5,30,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,(zp true [11,47] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z176,(zp true [26,47] [32] 0 1 (by decide)),Z176,Z176⟩,⟨Z1419,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1419,Z1419⟩,⟨bk107.2.1.2.2.1.1,(zp true [35,41,59] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3339,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),Z3339,Z3339⟩⟩,⟨⟨Z489,(R (zp true [7,11,26] [] 0 0 (by decide)) u72 72),Z489,Z489⟩,⟨(R u87 Z1616 87),(zp true [14,28,41] [] 0 0 (by decide)),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,5,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3656,(zp false [20,30,53] [] 0 0 (by decide)),Z3656,Z3656⟩⟩,⟨⟨Z750,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u72 72) u96 96),Z750,Z750⟩,⟨Z1888,(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),Z1888,Z1888⟩,⟨bk113.2.2.2.1.1,(zp false [5,9,30] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 63 3 (by decide))⟩,⟨⟨(R u88 (R u87 Z1177 87) 88),(zp true [11,26,62] [] 0 0 (by decide)),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z2080,(zp true [26,37,59] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨bk107.2.2.2.2.1.2,(zp false [6,20,29] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zp true [14,37] [32] 0 1 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z1304 u90 90),(zp true [11,37,47] [] 0 0 (by decide)),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2179,(zp true [28,35,47] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [9,17,57] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z262,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z262,Z262⟩,⟨Z1493,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1493,Z1493⟩,⟨bk109.1.2.2.2.1,(zp true [41,47,62] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3455,(zp false [17,20,30] [] 0 0 (by decide)),Z3455,Z3455⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u72 72) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1752,(zp true [14,38,62] [] 0 0 (by decide)),Z1752,Z1752⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3724,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z3724,Z3724⟩⟩,⟨⟨(R u26 Z894 26),(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1975,(R (R (zp true [21,31,62] [] 0 0 (by decide)) u86 86) u96 96),Z1975,Z1975⟩,⟨(R (R Z2809 u23 23) u56 56),(zp false [5,17,39] [] 0 0 (by decide)),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩,(R (zp true [7,38] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u26 Z1321 26),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u43 Z2225 43),(zp true [28,59,62] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R u126 Z3205 126) u128 128),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R Z321 u23 23),(zp true [35,59] [32] 0 1 (by decide)),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1521,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1521,Z1521⟩,⟨bk109.2.2.1.1.1,(zp false [5,53] [40] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3563,(zp false [17,29,33] [] 0 0 (by decide)),Z3563,Z3563⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,19,41] [] 0 0 (by decide)) u72 72) u84 84),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1807,(R (R (zp true [19,21,62] [] 0 0 (by decide)) u84 84) u86 86),Z1807,Z1807⟩,⟨bk113.2.1.2.1.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 48 5 (by decide))⟩,⟨⟨Z992,(zp true [11,14,47] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z2012,(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),Z2012,Z2012⟩,⟨(R u120 Z2869 120),(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R (zp true [11,21] [16] 1 0 (by decide)) u86 86)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [21,59] [32] 0 1 (by decide)) u86 86),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1401,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u86 86) u96 96),Z1401,Z1401⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 Z3270 64),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(zp true [41,47] [32] 0 1 (by decide)),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1582,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1582,Z1582⟩,⟨(R Z2457 u16 16),(zp false [29,30] [40] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3616,(zp false [18,29,53] [] 0 0 (by decide)),Z3616,Z3616⟩⟩,⟨⟨Z688,(R (zp true [7,26,37] [] 0 0 (by decide)) u72 72),Z688,Z688⟩,⟨Z1858,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1858,Z1858⟩,⟨(R u120 Z2665 120),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u120 Z2665 120),(R u120 Z2665 120)⟩,(zb 59 2 (by decide))⟩,⟨⟨Z1101,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z1101,Z1101⟩,⟨Z2053,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z2053,Z2053⟩,⟨(R u126 Z2973 126),(zp false [5,51,53] [] 0 0 (by decide)),(R u126 Z2973 126),(R u126 Z2973 126)⟩,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(zp true [26,62] [32] 0 1 (by decide)),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1423,(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),Z1423,Z1423⟩,⟨bk107.2.1.2.2.1.2,(zp true [35,59,62] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3388,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z3388,Z3388⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (zp true [7,11,37] [] 0 0 (by decide)) u72 72),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u64 Z1629 64),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,9,17] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3675,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3675,Z3675⟩⟩,⟨⟨Z776,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u72 72) u96 96),Z776,Z776⟩,⟨bk109.1.1.2.1.1,(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2731,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2731,Z2731⟩,(R (R (zp true [7,13] [32] 0 0 (by decide)) u72 72) u78 78)⟩,⟨⟨(R u88 (R u87 Z1181 87) 88),(zp true [11,28,41] [] 0 0 (by decide)),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u120 Z2087 120),(zp true [26,38,62] [] 0 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨bk107.2.2.1.2.2.2,(zp false [6,29,51] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [14,47] [16] 1 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u26 Z1309 26),(zp true [11,38,59] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2202,(zp true [28,37,41] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R u126 bk109.2.2.2.1.2.2 126),(zp false [9,24,53] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.2 126),(R u126 bk109.2.2.2.1.2.2 126)⟩⟩,⟨⟨Z269,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),Z269,Z269⟩,⟨Z1498,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1498,Z1498⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,27] [40] 0 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3462,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z3462,Z3462⟩⟩,⟨⟨Z565,(R (zp true [7,14,35] [] 0 0 (by decide)) u72 72),Z565,Z565⟩,⟨Z1768,(zp true [14,47,59] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.2.2.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3739,(zp false [29,33,39] [] 0 0 (by decide)),Z3739,Z3739⟩⟩,⟨⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R (zp true [7,59,62] [] 0 0 (by decide)) u72 72),(R (R (R Z930 u84 84) u86 86) u90 90),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨Z1984,(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),Z1984,Z1984⟩,⟨(R u120 Z2815 120),(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R (zp true [7,47] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R (zp true [21,26] [16] 1 0 (by decide)) u86 86),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R u26 Z1325 26),(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk107.2.1.1.1.1,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R (R u126 Z3210 126) u128 128),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u87 Z342 87),(zp true [37,41] [32] 0 1 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1527,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z1527,Z1527⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3570,(zp false [17,29,54] [] 0 0 (by decide)),Z3570,Z3570⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [7,21,28] [] 0 0 (by decide)) u72 72) u86 86),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [19,28,37] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2626,(zp false [3,29,39] [] 0 0 (by decide)),Z2626,Z2626⟩,(zb 53 0 (by decide))⟩,⟨⟨Z999,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z999,Z999⟩,⟨Z2021,(R (zp true [21,59,62] [] 0 0 (by decide)) u86 86),Z2021,Z2021⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96)⟩⟩,⟨⟨⟨Z152,(zp true [26,35] [16] 1 0 (by decide)),Z152,Z152⟩,⟨(R Z1410 u92 92),(R (R (zp true [13,21,41] [] 0 0 (by decide)) u78 78) u86 86),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [31,47,62] [] 0 0 (by decide)) u96 96),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [47,59] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1591,(zp true [14,26,35] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R Z2484 u128 128),(zp false [3,5,20] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3620,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3620,Z3620⟩⟩,⟨⟨(R Z695 u16 16),(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1875,(R (zp true [19,37,62] [] 0 0 (by decide)) u84 84),Z1875,Z1875⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,6,29] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(m.conC 0 (by decide))⟩,⟨⟨Z1105,(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),Z1105,Z1105⟩,⟨Z2060,(zp true [26,35,38] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2986,(zp false [6,9,30] [] 0 0 (by decide)),Z2986,Z2986⟩,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.2.1.2.1.2,(zp true [28,37] [16] 1 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u26 Z1427 26),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk45.1.2.2.2.2.2,(zp true [37,41,47] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨Z3394,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z3394,Z3394⟩⟩,⟨⟨Z512,(R (zp true [7,11,62] [] 0 0 (by decide)) u72 72),Z512,Z512⟩,⟨Z1678,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1678,Z1678⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,9,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3683,(zp false [24,53,57] [] 0 0 (by decide)),Z3683,Z3683⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1939,(R (zp true [21,28,35] [] 0 0 (by decide)) u86 86),Z1939,Z1939⟩,⟨(R (R Z2755 u56 56) u62 62),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩,(R (R (zp true [7,19] [16] 1 0 (by decide)) u72 72) u84 84)⟩,⟨⟨(R u87 Z1185 87),(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [26,47,59] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3047,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z3047,Z3047⟩,(R (zp true [13,59] [32] 0 1 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u87 Z1200 87),(zp true [11,35,37] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 Z3070 64),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [28,47] [16] 1 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1432,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),Z1432,Z1432⟩,⟨bk45.1.2.2.1.1,(zp true [37,59,62] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3434,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z3434,Z3434⟩⟩,⟨⟨bk43.1.1.2.1.1,(R (R (zp true [7,13,28] [] 0 0 (by decide)) u72 72) u78 78),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [14,35,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3708,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3708,Z3708⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,37,41] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1959,(R (zp true [21,28,62] [] 0 0 (by decide)) u86 86),Z1959,Z1959⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩,(R (zp true [7,28] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zp true [14,59] [32] 0 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u26 Z1314 26),(zp true [11,47,59] [] 0 0 (by decide)),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨bk43.1.2.2.2.1.2,(zp true [28,38,59] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨Z1513,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1513,Z1513⟩,⟨Z2329,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),Z2329,Z2329⟩,⟨Z3488,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z3488,Z3488⟩⟩,⟨⟨Z589,(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72),Z589,Z589⟩,⟨Z1778,(R (R (R (zp true [19,21,31] [] 0 0 (by decide)) u84 84) u86 86) u96 96),Z1778,Z1778⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3760,(zp false [29,51,53] [] 0 0 (by decide)),Z3760,Z3760⟩⟩,⟨⟨Z960,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1991,(R (zp true [21,37,59] [] 0 0 (by decide)) u86 86),Z1991,Z1991⟩,⟨(R u120 Z2821 120),(zp false [5,20,39] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩,(R (zp true [7,62] [16] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [21,31] [32] 0 1 (by decide)) u86 86) u96 96),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u26 Z1333 26),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨bk107.2.1.1.2.1.1,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3237,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3237,Z3237⟩⟩,⟨⟨Z354,(zp true [37,62] [32] 0 0 (by decide)),Z354,Z354⟩,⟨(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96),(R (zp true [14,21,28] [] 0 0 (by decide)) u86 86),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3589,(zp false [17,53,54] [] 0 0 (by decide)),Z3589,Z3589⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,21,41] [] 0 0 (by decide)) u72 72) u86 86),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1840,(R (R (zp true [19,31,41] [] 0 0 (by decide)) u84 84) u96 96),Z1840,Z1840⟩,⟨Z2648,(zp false [3,33,39] [] 0 0 (by decide)),Z2648,Z2648⟩,(zb 54 2 (by decide))⟩,⟨⟨Z1042,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),Z1042,Z1042⟩,⟨Z2044,(zp true [26,28,41] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R (R u120 Z2887 120) u128 128),(zp false [5,29,53] [] 0 0 (by decide)),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩,(zp true [11,41] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [26,41] [16] 1 0 (by decide)),Z161,Z161⟩,⟨(R u26 Z1416 26),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk43.2.2.1.1.1,(zp true [35,37,62] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3325,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z472,(zp true [59,62] [32] 0 1 (by decide)),Z472,Z472⟩,⟨(R u87 Z1613 87),(zp true [14,26,62] [] 0 0 (by decide)),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨bk113.1.1.1.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3652,(zp false [20,29,51] [] 0 0 (by decide)),Z3652,Z3652⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [7,28,47] [] 0 0 (by decide)) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1885,(R (zp true [19,41,62] [] 0 0 (by decide)) u84 84),Z1885,Z1885⟩,⟨bk113.2.2.1.1.2.2,(zp false [5,9,24] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 62 1 (by decide))⟩,⟨⟨(R Z1116 u24 24),(zp true [11,26,41] [] 0 0 (by decide)),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z2076,(zp true [26,37,38] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨bk43.2.2.2.1.2.1,(zp false [6,17,53] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩,(R (R (zp true [13,31] [32] 0 1 (by decide)) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zp true [14,31] [32] 0 0 (by decide)) u96 96),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1293,(zp true [11,35,59] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2176,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),Z2176,Z2176⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [9,17,24] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z256,(zp true [28,62] [16] 1 0 (by decide)),Z256,Z256⟩,⟨Z1473,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1473,Z1473⟩,⟨bk45.2.1.1.2.2.2,(zp true [38,47,62] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3451,(zp false [17,18,29] [] 0 0 (by decide)),Z3451,Z3451⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u72 72) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1744,(zp true [14,37,62] [] 0 0 (by decide)),Z1744,Z1744⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3715,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z3715,Z3715⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1967,(R (R (zp true [21,31,41] [] 0 0 (by decide)) u86 86) u96 96),Z1967,Z1967⟩,⟨Z2787,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩,(R (R (zp true [7,31] [32] 0 1 (by decide)) u72 72) u96 96)⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (R (zp true [19,21] [32] 0 1 (by decide)) u84 84) u86 86),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u26 Z1318 26),(R (R (zp true [13,14,21] [] 0 0 (by decide)) u78 78) u86 86),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨bk43.1.2.2.1.1,(zp true [28,41,62] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨(R u126 Z3191 126),(zp false [9,53,57] [] 0 0 (by decide)),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z309,(zp true [35,38] [32] 0 1 (by decide)),Z309,Z309⟩,⟨Z1518,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1518,Z1518⟩,⟨bk45.2.1.2.2.1,(zp false [5,30] [40] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3517,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R Z612 u92 92),(R (R (zp true [7,19,35] [] 0 0 (by decide)) u72 72) u84 84),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1782,(R (R (zp true [19,21,41] [] 0 0 (by decide)) u84 84) u86 86),Z1782,Z1782⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 47 5 (by decide))⟩,⟨⟨Z982,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨Z1996,(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),Z1996,Z1996⟩,⟨(R u87 Z2831 87),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R u87 Z2831 87),(R u87 Z2831 87)⟩,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (zp true [21,41] [32] 0 1 (by decide)) u86 86),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1383,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z1383,Z1383⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3261 u128 128),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(zp true [38,59] [32] 0 1 (by decide)),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1576,(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),Z1576,Z1576⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [27,29] [40] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3613,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z3613,Z3613⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,26,28] [] 0 0 (by decide)) u72 72),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1850,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1850,Z1850⟩,⟨(R Z2654 u56 56),(zp false [3,39,54] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩,(m.conC 2 (by decide))⟩,⟨⟨(R u87 Z1083 87),(R (R (zp true [11,21,31] [] 0 0 (by decide)) u86 86) u96 96),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2049,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z2049,Z2049⟩,⟨Z2942,(zp false [5,30,54] [] 0 0 (by decide)),Z2942,Z2942⟩,(zp true [11,59] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(zp true [26,59] [16] 1 0 (by decide)),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨Z1420,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1420,Z1420⟩,⟨bk107.2.1.2.1.1,(zp true [35,41,62] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3359,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z3359,Z3359⟩⟩,⟨⟨Z500,(R (zp true [7,11,28] [] 0 0 (by decide)) u72 72),Z500,Z500⟩,⟨Z1617,(zp true [14,28,47] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3660,(zp false [20,39,53] [] 0 0 (by decide)),Z3660,Z3660⟩⟩,⟨⟨Z773,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u72 72) u96 96),Z773,Z773⟩,⟨Z1889,(R (R (zp true [21,26,31] [] 0 0 (by decide)) u86 86) u96 96),Z1889,Z1889⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,9,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zp true [59] [16,32] 0 1 (by decide))⟩,⟨⟨(R u88 (R u87 Z1178 87) 88),(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u120 Z2081 120),(zp true [26,37,62] [] 0 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [14,38] [32] 0 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z1305 u90 90),(zp true [11,37,59] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2180,(zp true [28,35,59] [] 0 0 (by decide)),Z2180,Z2180⟩,⟨Z3105,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z263,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),Z263,Z263⟩,⟨Z1494,(R (zp true [13,35,47] [] 0 0 (by decide)) u78 78),Z1494,Z1494⟩,⟨bk109.2.1.1.1.1,(zp true [41,59,62] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3456,(zp false [17,20,39] [] 0 0 (by decide)),Z3456,Z3456⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u72 72) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1754,(zp true [14,41,47] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3733,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3733,Z3733⟩⟩,⟨⟨(R u26 Z900 26),(R (zp true [7,41,62] [] 0 0 (by decide)) u72 72),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1979,(R (zp true [21,35,37] [] 0 0 (by decide)) u86 86),Z1979,Z1979⟩,⟨(R (R Z2810 u23 23) u56 56),(zp false [5,17,51] [] 0 0 (by decide)),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩,(R (zp true [7,41] [16] 1 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u26 Z1322 26),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R (R u126 Z3206 126) u128 128),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R Z323 u23 23),(zp true [35,62] [32] 0 1 (by decide)),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1522,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),Z1522,Z1522⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3564,(zp false [17,29,39] [] 0 0 (by decide)),Z3564,Z3564⟩⟩,⟨⟨(R Z616 u92 92),(R (R (zp true [7,19,47] [] 0 0 (by decide)) u72 72) u84 84),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [19,26,31] [] 0 0 (by decide)) u84 84) u96 96),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 51 0 (by decide))⟩,⟨⟨Z993,(zp true [11,14,59] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z2017,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),Z2017,Z2017⟩,⟨(R u120 (R u88 Z2870 88) 120),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩,(R (zp true [11,21] [32] 0 1 (by decide)) u86 86)⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [26,28] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R Z1407 u92 92),(R (R (zp true [13,21,35] [] 0 0 (by decide)) u78 78) u86 86),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 Z3271 64),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(zp true [41,59] [16] 1 0 (by decide)),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1584,(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),Z1584,Z1584⟩,⟨Z2476,(zp false [3,5,9] [] 0 0 (by decide)),Z2476,Z2476⟩,⟨Z3617,(zp false [18,29,54] [] 0 0 (by decide)),Z3617,Z3617⟩⟩,⟨⟨(R Z692 u16 16),(R (zp true [7,26,41] [] 0 0 (by decide)) u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1859,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z1859,Z1859⟩,⟨(R u120 Z2666 120),(zp false [5,6,17] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩,(m.conC 8 (by decide))⟩,⟨⟨Z1102,(R (zp true [11,21,41] [] 0 0 (by decide)) u86 86),Z1102,Z1102⟩,⟨Z2054,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z2054,Z2054⟩,⟨(R u126 Z2978 126),(zp false [5,53,54] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩,(R (zp true [13,14] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u84 84),(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u26 Z1424 26),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u96 96),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.2.1.1.2.2.2,(zp true [37,38,41] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3390,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z3390,Z3390⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [7,11,38] [] 0 0 (by decide)) u72 72),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u64 Z1632 64),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.1.2.1.1,(zp false [3,9,24] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3677,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3677,Z3677⟩⟩,⟨⟨Z810,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u72 72) u96 96),Z810,Z810⟩,⟨bk109.1.1.2.2.1,(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2734,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩,(R (R (zp true [7,13] [32] 0 1 (by decide)) u72 72) u78 78)⟩,⟨⟨(R u88 (R u87 Z1182 87) 88),(zp true [11,28,47] [] 0 0 (by decide)),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u120 Z2089 120),(zp true [26,41,47] [] 0 0 (by decide)),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨bk107.2.2.2.2.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zp true [14,47] [32] 0 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u26 Z1310 26),(zp true [11,38,62] [] 0 0 (by decide)),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2203,(zp true [28,37,47] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [9,24,57] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1499,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1499,Z1499⟩,⟨bk109.1.2.1.2.1,(R (zp false [3,27] [46] 0 0 (by decide)) u92 92),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3463,(zp false [17,24,29] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨Z579,(R (zp true [7,14,37] [] 0 0 (by decide)) u72 72),Z579,Z579⟩,⟨Z1771,(zp true [14,47,62] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3741,(zp false [29,33,53] [] 0 0 (by decide)),Z3741,Z3741⟩⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,⟨Z1986,(R (zp true [21,35,62] [] 0 0 (by decide)) u86 86),Z1986,Z1986⟩,⟨(R u120 (R u87 Z2817 87) 120),(zp false [5,18,29] [] 0 0 (by decide)),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩,(R (zp true [7,59] [16] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (zp true [21,26] [32] 0 1 (by decide)) u86 86),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u26 Z1326 26),(R (R (R (zp true [13,19,21] [] 0 0 (by decide)) u78 78) u84 84) u86 86),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨bk107.1.2.2.2.1.1,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3211,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u87 Z343 87),(zp true [37,47] [32] 0 1 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u26 Z1530 26),(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u126 bk109.2.1.2.1.2 126),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩,⟨Z3572,(zp false [17,29,57] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (R (R (zp true [7,21,31] [] 0 0 (by decide)) u72 72) u86 86) u96 96),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2628,(zp false [3,29,51] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 53 2 (by decide))⟩,⟨⟨Z1003,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z1003,Z1003⟩,⟨Z2022,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z2022,Z2022⟩,⟨(R u120 Z2878 120),(zp false [5,29,30] [] 0 0 (by decide)),(R u120 Z2878 120),(R u120 Z2878 120)⟩,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96)⟩⟩,⟨⟨⟨Z156,(zp true [26,35] [32] 0 1 (by decide)),Z156,Z156⟩,⟨(R Z1411 u92 92),(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u86 86),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3317,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),Z3317,Z3317⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [47,59] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u87 Z1609 87),(zp true [14,26,37] [] 0 0 (by decide)),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R Z2485 u128 128),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3632,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3632,Z3632⟩⟩,⟨⟨Z696,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u72 72) u96 96),Z696,Z696⟩,⟨Z1876,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1876,Z1876⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,6,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(m.conC 1 (by decide))⟩,⟨⟨Z1112,(zp true [11,26,28] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z2062,(zp true [26,35,41] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u126 Z2989 126),(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.2.1.1.2.1,(zp true [28,37] [32] 0 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u26 Z1428 26),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk45.1.2.2.2.2.1,(zp true [37,41,59] [] 0 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨Z3395,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),Z3395,Z3395⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u72 72) u78 78),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,9,33] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3684,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3684,Z3684⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R (zp true [7,35,47] [] 0 0 (by decide)) u72 72),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1943,(R (zp true [21,28,37] [] 0 0 (by decide)) u86 86),Z1943,Z1943⟩,⟨(R (R Z2756 u56 56) u62 62),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩,(R (R (zp true [7,21] [32] 0 1 (by decide)) u72 72) u86 86)⟩,⟨⟨(R u87 Z1186 87),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [26,47,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z3052,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1254,(zp true [11,35,38] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3076,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z3076,Z3076⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [28,47] [32] 0 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1433,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1433,Z1433⟩,⟨bk45.1.2.1.2.2.2,(zp true [38,41,59] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨Z3436,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z3436,Z3436⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (R (R (zp true [7,13,31] [] 0 0 (by decide)) u72 72) u78 78) u96 96),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1731,(zp true [14,37,41] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3710,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3710,Z3710⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,37,59] [] 0 0 (by decide)) u72 72),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1962,(R (R (zp true [21,31,35] [] 0 0 (by decide)) u86 86) u96 96),Z1962,Z1962⟩,⟨(R u120 Z2772 120),(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩,(R (R (zp true [7,31] [16] 0 0 (by decide)) u72 72) u96 96)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zp true [14,62] [16] 1 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u26 Z1315 26),(zp true [11,47,62] [] 0 0 (by decide)),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨bk43.2.1.1.1.1,(zp true [28,38,62] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk109.2.2.2.2.1,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z300,(R (zp true [31,62] [16] 1 0 (by decide)) u96 96),Z300,Z300⟩,⟨Z1514,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z1514,Z1514⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3498,(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R Z590 u16 16),(R (R (R (zp true [7,19,21] [] 0 0 (by decide)) u72 72) u84 84) u86 86),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1779,(R (R (zp true [19,21,35] [] 0 0 (by decide)) u84 84) u86 86),Z1779,Z1779⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3761,(zp false [29,51,54] [] 0 0 (by decide)),Z3761,Z3761⟩⟩,⟨⟨(R Z962 u23 23),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1993,(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),Z1993,Z1993⟩,⟨(R u120 (R u87 Z2822 87) 120),(zp false [5,20,53] [] 0 0 (by decide)),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩,(R (zp true [7,62] [16] 1 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [21,37] [16] 1 0 (by decide)) u86 86),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1360,(R (R (zp true [13,19,38] [] 0 0 (by decide)) u78 78) u84 84),Z1360,Z1360⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3255,(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z3255,Z3255⟩⟩,⟨⟨Z357,(zp true [37,62] [32] 0 1 (by decide)),Z357,Z357⟩,⟨Z1572,(R (R (zp true [14,21,31] [] 0 0 (by decide)) u86 86) u96 96),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3591,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z3591,Z3591⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u72 72) u86 86),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1841,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u96 96),Z1841,Z1841⟩,⟨(R Z2650 u56 56),(zp false [3,33,51] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(m.conC 3 (by decide))⟩,⟨⟨(R Z1065 u23 23),(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2046,(zp true [26,28,47] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨bk49.2.2.2.1.1,(zp false [5,29,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(zp true [11,41] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z163,(zp true [26,41] [32] 0 1 (by decide)),Z163,Z163⟩,⟨(R u26 Z1417 26),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk107.2.1.2.1.2.2,(zp true [35,38,59] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3327,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z3327,Z3327⟩⟩,⟨⟨(R u26 Z475 26),(R (R (zp true [7,11,13] [] 0 0 (by decide)) u72 72) u78 78),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1614,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1614,Z1614⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,5,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3653,(zp false [20,29,53] [] 0 0 (by decide)),Z3653,Z3653⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,28,59] [] 0 0 (by decide)) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1886,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1886,Z1886⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 63 0 (by decide))⟩,⟨⟨(R u88 (R u87 Z1175 87) 88),(zp true [11,26,47] [] 0 0 (by decide)),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z2077,(zp true [26,37,41] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨bk43.2.2.2.2.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩,(R (zp true [13,35] [16] 1 0 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z1301 u90 90),(zp true [11,35,62] [] 0 0 (by decide)),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2177,(zp true [28,35,37] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R Z3102 u92 92),(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z258,(zp true [28,62] [32] 0 1 (by decide)),Z258,Z258⟩,⟨Z1489,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1489,Z1489⟩,⟨(R u45 Z2312 45),(zp true [38,59,62] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3452,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z3452,Z3452⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u72 72) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1748,(zp true [14,38,41] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3716,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z3716,Z3716⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,38,62] [] 0 0 (by decide)) u72 72),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1970,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u86 86) u96 96),Z1970,Z1970⟩,⟨Z2801,(zp false [5,17,29] [] 0 0 (by decide)),Z2801,Z2801⟩,(R (zp true [7,35] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u26 Z1319 26),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨bk43.1.2.1.2.2.1,(zp true [28,47,59] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u126 Z3202 126),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z315,(zp true [35,41] [32] 0 1 (by decide)),Z315,Z315⟩,⟨Z1519,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1519,Z1519⟩,⟨bk45.2.1.2.1.2.2,(zp false [5,30] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3524,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3524,Z3524⟩⟩,⟨⟨Z613,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u84 84),Z613,Z613⟩,⟨Z1784,(R (R (zp true [19,21,47] [] 0 0 (by decide)) u84 84) u86 86),Z1784,Z1784⟩,⟨bk113.2.1.2.2.1,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 48 0 (by decide))⟩,⟨⟨(R Z986 u84 84),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1999,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),Z1999,Z1999⟩,⟨(R u87 Z2833 87),(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),(R u87 Z2833 87),(R u87 Z2833 87)⟩,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [21,47] [16] 1 0 (by decide)) u86 86),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1384,(R (R (zp true [13,21,26] [] 0 0 (by decide)) u78 78) u86 86),Z1384,Z1384⟩,⟨(R u107 Z2241 107),(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3262 u128 128),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z375 u16 16),(zp true [38,62] [32] 0 1 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1578,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z1578,Z1578⟩,⟨Z2435,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z2435,Z2435⟩,⟨Z3614,(zp false [18,29,39] [] 0 0 (by decide)),Z3614,Z3614⟩⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [7,26,31] [] 0 0 (by decide)) u72 72) u96 96),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1853,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1853,Z1853⟩,⟨(R u120 Z2659 120),(zp false [3,39,57] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩,(zb 59 0 (by decide))⟩,⟨⟨(R Z1093 u86 86),(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2050,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z2050,Z2050⟩,⟨Z2946,(zp false [5,33,39] [] 0 0 (by decide)),Z2946,Z2946⟩,(zp true [11,62] [16] 1 0 (by decide))⟩⟩,⟨⟨⟨(R Z189 u72 72),(zp true [26,59] [32] 0 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1421,(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),Z1421,Z1421⟩,⟨bk107.2.1.2.2.2.1,(zp true [35,47,59] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨Z3375,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),Z3375,Z3375⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u72 72) u96 96),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u87 Z1618 87),(zp true [14,28,59] [] 0 0 (by decide)),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,6,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3671,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z3671,Z3671⟩⟩,⟨⟨Z774,(R (R (zp true [7,31,38] [] 0 0 (by decide)) u72 72) u96 96),Z774,Z774⟩,⟨Z1890,(R (zp true [21,26,37] [] 0 0 (by decide)) u86 86),Z1890,Z1890⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,9,53] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(R (zp true [7,11] [32] 0 1 (by decide)) u72 72)⟩,⟨⟨(R u88 (R u87 Z1179 87) 88),(zp true [11,28,35] [] 0 0 (by decide)),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u120 Z2083 120),(zp true [26,38,41] [] 0 0 (by decide)),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [14,41] [16] 1 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1306,(zp true [11,37,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2200,(zp true [28,35,62] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z265,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z265,Z265⟩,⟨Z1495,(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),Z1495,Z1495⟩,⟨bk109.1.2.2.1.2,(zp true [47,59,62] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3458,(zp false [17,20,53] [] 0 0 (by decide)),Z3458,Z3458⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [7,14,21] [] 0 0 (by decide)) u72 72) u86 86),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1755,(zp true [14,41,59] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3735,(zp false [29,30,39] [] 0 0 (by decide)),Z3735,Z3735⟩⟩,⟨⟨(R u26 Z901 26),(R (zp true [7,47,59] [] 0 0 (by decide)) u72 72),(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1981,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),Z1981,Z1981⟩,⟨(R (R Z2811 u23 23) u56 56),(zp false [5,17,53] [] 0 0 (by decide)),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩,(R (zp true [7,41] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u26 Z1323 26),(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R (R u126 Z3207 126) u128 128),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨(R u87 Z340 87),(zp true [37,38] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u26 Z1524 26),(R (zp true [13,59,62] [] 0 0 (by decide)) u78 78),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,⟨Z3566,(zp false [17,29,51] [] 0 0 (by decide)),Z3566,Z3566⟩⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [7,19,62] [] 0 0 (by decide)) u72 72) u84 84),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 51 2 (by decide))⟩,⟨⟨Z997,(zp true [11,14,62] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z2018,(R (zp true [21,47,59] [] 0 0 (by decide)) u86 86),Z2018,Z2018⟩,⟨(R u120 Z2872 120),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(zp true [11,26] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),Z141,Z141⟩,⟨(R Z1408 u92 92),(R (R (zp true [13,21,37] [] 0 0 (by decide)) u78 78) u86 86),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 Z3274 64),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [41,59] [32] 0 1 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1585,(zp true [14,26,28] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨Z2479,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z2479,Z2479⟩,⟨Z3618,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3618,Z3618⟩⟩,⟨⟨(R Z693 u16 16),(R (zp true [7,26,47] [] 0 0 (by decide)) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1862,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1862,Z1862⟩,⟨(R u120 Z2671 120),(zp false [5,6,20] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩,(zb 59 4 (by decide))⟩,⟨⟨Z1103,(R (zp true [11,21,47] [] 0 0 (by decide)) u86 86),Z1103,Z1103⟩,⟨Z2056,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z2056,Z2056⟩,⟨(R u126 Z2983 126),(zp false [6,9,20] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩,(R (R (zp true [13,21] [16] 1 0 (by decide)) u78 78) u86 86)⟩⟩,⟨⟨⟨bk1.2.2.1.2.1.2,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u26 Z1425 26),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.2.1.1.2.2.1,(zp true [37,38,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3392,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z3392,Z3392⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u64 Z1638 64),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3680,(zp false [24,29,30] [] 0 0 (by decide)),Z3680,Z3680⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (zp true [7,31,62] [] 0 0 (by decide)) u72 72) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨bk109.1.1.2.1.2,(R (zp true [21,26,62] [] 0 0 (by decide)) u86 86),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2744,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z2744,Z2744⟩,(R (zp true [7,14] [16] 1 0 (by decide)) u72 72)⟩,⟨⟨(R u88 (R u87 Z1183 87) 88),(zp true [11,28,59] [] 0 0 (by decide)),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u120 Z2092 120),(zp true [26,41,59] [] 0 0 (by decide)),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨bk107.2.2.2.2.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(zp true [14,59] [16] 0 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1311 26),(zp true [11,41,47] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2204,(zp true [28,37,59] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1500,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z1500,Z1500⟩,⟨bk109.1.2.1.1.2,(zp false [3,39] [40] 1 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3464,(zp false [17,24,53] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨(R Z586 u16 16),(R (zp true [7,14,41] [] 0 0 (by decide)) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1772,(zp true [14,59,62] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.1.1.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3756,(zp false [29,39,51] [] 0 0 (by decide)),Z3756,Z3756⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u78 78) u86 86),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1987,(R (zp true [21,37,38] [] 0 0 (by decide)) u86 86),Z1987,Z1987⟩,⟨(R u120 Z2818 120),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R (zp true [7,59] [16] 1 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [21,31] [16] 0 0 (by decide)) u86 86) u96 96),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u26 Z1327 26),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R u64 Z3213 64),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R u87 Z345 87),(zp true [37,59] [32] 0 1 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u26 Z1531 26),(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3574,(zp false [17,30,53] [] 0 0 (by decide)),Z3574,Z3574⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u72 72) u86 86),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨bk107.1.2.1.1.1,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u84 84) u96 96),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2636,(zp false [3,29,53] [] 0 0 (by decide)),Z2636,Z2636⟩,(zb 53 3 (by decide))⟩,⟨⟨Z1004,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z1004,Z1004⟩,⟨Z2032,(zp true [26,28,35] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u120 (R u88 Z2879 88) 120),(zp false [5,29,33] [] 0 0 (by decide)),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩,(zp true [11,35] [32] 0 1 (by decide))⟩⟩,⟨⟨⟨Z158,(zp true [26,37] [16] 1 0 (by decide)),Z158,Z158⟩,⟨Z1412,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u86 86),Z1412,Z1412⟩,⟨bk43.2.1.2.2.1.2,(zp true [35,37,41] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3318,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩,⟨⟨Z455,(zp true [47,62] [16] 1 0 (by decide)),Z455,Z455⟩,⟨Z1610,(zp true [14,26,41] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,5,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3635,(zp false [20,29,30] [] 0 0 (by decide)),Z3635,Z3635⟩⟩,⟨⟨(R Z697 u16 16),(R (zp true [7,28,35] [] 0 0 (by decide)) u72 72),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1879,(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),Z1879,Z1879⟩,⟨bk49.2.2.1.2.2.2,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.2.2,bk49.2.2.1.2.2.2⟩,(m.conC 7 (by decide))⟩,⟨⟨Z1113,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1113,Z1113⟩,⟨Z2064,(zp true [26,35,47] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R Z2996 u90 90),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩,(R (zp true [13,28] [16] 1 0 (by decide)) u78 78)⟩⟩,⟨⟨⟨bk65.2.2.1.1.2.2,(zp true [28,38] [32] 0 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u26 Z1429 26),(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk45.1.2.2.2.1,(zp true [37,41,62] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3399,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z3399,Z3399⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u72 72) u78 78) u84 84),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [14,35,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.1.1.1,(zp false [3,9,39] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3688,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z3688,Z3688⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1950,(R (zp true [21,28,38] [] 0 0 (by decide)) u86 86),Z1950,Z1950⟩,⟨(R Z2759 u62 62),(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩,(R (zp true [7,26] [16] 1 0 (by decide)) u72 72)⟩,⟨⟨(R u87 Z1188 87),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp true [26,59,62] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u64 Z3063 64),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
