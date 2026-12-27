import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s26894 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6442827800) (lf 57349) (lf 57349)) (node (lf 958515) (lf 950352991003951142) (lf 958515) (lf 958515)) (node (lf 974919) (lf 8560136008302017871892) (lf 974919) (lf 974919)) (lf 8523833459)) (node (node (lf 2885804043) (lf 774711501327269928) (lf 2885804043) (lf 2885804043)) (node (lf 855787295844221098) (lf 8707502788712033533960) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8929278100447367282850) (lf 7674728331454972461094) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326221)) (node (node (lf 1564815) (lf 837769592691966006) (lf 1564815) (lf 1564815)) (node (lf 1646665) (lf 7010402336126691033100) (lf 1646665) (lf 1646665)) (node (lf 16846266603) (lf 1153024870645727282) (lf 16846266603) (lf 16846266603)) (lf 3285391)) (node (node (lf 129205167038635) (lf 8855355999663247949896) (lf 129205167038635) (lf 129205167038635)) (node (lf 100949364644900102929432590) (lf 9003074034455920082956) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507191877809) (lf 954870335869190202))) (node (node (node (lf 1597587) (lf 918836583665713176) (lf 1597587) (lf 1597587)) (node (lf 7852040213) (lf 17181597872) (lf 7852040213) (lf 7852040213)) (node (lf 5973385289) (lf 7674611236765148987428) (lf 5973385289) (lf 5973385289)) (lf 16846332093)) (node (node (lf 918828891447050372) (lf 8855355982071061905448) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 69823350956091) (lf 7674593206973476683784) (lf 69823350956091) (lf 69823350956091)) (node (lf 15906676933) (lf 7674692304856976687146) (lf 15906676933) (lf 15906676933)) (lf 3326247)) (node (node (lf 1026913085091496068) (lf 1144014369366736950) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128107668906181) (lf 6567779557548658819084) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175177963) (lf 8707800054874742849596) (lf 16175177963) (lf 16175177963)) (lf 3506559)) (node (node (lf 59926403915789) (lf 1117005965339394126) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750412365) (lf 7674611224670521081870) (lf 53331750412365) (lf 53331750412365)) (lf 9445818463007429755056) (lf 131952334995520))) (node (node (node (lf 10000375941) (lf 927851479636181016) (lf 10000375941) (lf 10000375941)) (node (lf 1107986125593821334) (lf 950373883738456132) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1007691) (lf 1153019372147982372) (lf 1007691) (lf 1007691)) (lf 141304358985975)) (node (node (lf 149538950201352) (lf 7527172396562072010796) (lf 149538950201352) (lf 149538950201352)) (node (lf 1614019) (lf 7674647250169005228040) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1153051258388316202) (lf 16040911015) (lf 16040911015)) (lf 3227973)) (node (node (lf 22542605918217) (lf 927843784262795322) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893197963) (lf 8560054939110678544396) (lf 13893197963) (lf 13893197963)) (node (lf 62129856700463) (lf 8781587032269226901566) (lf 62129856700463) (lf 62129856700463)) (lf 131954482479128)) (node (node (lf 6936768500368374268044) (lf 1062965519663857672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223433) (lf 7674701296663068655630) (lf 6510223433) (lf 6510223433)) (lf 1117027414004498644) (lf 1144026468625399884))) (node (node (node (lf 13356032135) (lf 116554675683352) (lf 13356032135) (lf 13356032135)) (node (lf 991273) (lf 6272523563778688778248) (lf 991273) (lf 991273)) (node (lf 876645) (lf 1153049058962374692) (lf 876645) (lf 876645)) (lf 141304291852528)) (node (node (lf 3691192343) (lf 6442975278) (lf 3691192343) (lf 3691192343)) (node (lf 125908377182341) (lf 8707745983091911983112) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108608430249) (lf 1062957276011003972) (lf 128108608430249) (lf 128108608430249)) (lf 3539297)) (node (node (lf 128104447385737) (lf 113256140750912) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 7674692288364302270476) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 9003074071839315427408) (lf 1974385) (lf 1974385)) (lf 112163272884270)) (node (node (lf 11879678120) (lf 950352989795991572) (lf 11879678120) (lf 11879678120)) (node (lf 1728659) (lf 9002749779680795328532) (lf 1728659) (lf 1728659)) (lf 2039929) (lf 94561087356952)))) (node (node (node (node (lf 1138821) (lf 837769590141796376) (lf 1138821) (lf 1138821)) (node (lf 3422855189) (lf 950362886877184042) (lf 3422855189) (lf 3422855189)) (node (lf 1777863) (lf 1153029266679037972) (lf 1777863) (lf 1777863)) (lf 2056435)) (node (node (lf 11476787339) (lf 92363272077352) (lf 11476787339) (lf 11476787339)) (node (lf 1548349) (lf 8707529810309797806088) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 1153055656166457382) (lf 7047258181) (lf 7047258181)) (lf 3408153)) (node (node (lf 352291) (lf 927841584031465526) (lf 352291) (lf 352291)) (node (lf 57729796874249) (lf 1152999579327774732) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 1153035865762168882) (lf 16040943819) (lf 16040943819)) (lf 3482023)) (node (node (lf 1053936882281627786) (lf 1080973869248675912) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 114912858267791) (lf 1153055654421626892) (lf 114912858267791) (lf 114912858267791)) (lf 141303419347153) (lf 1144021520219095098))) (node (node (node (lf 1409359877) (lf 1080966172666970136) (lf 1409359877) (lf 1409359877)) (node (lf 4228309031) (lf 1062965522482430002) (lf 4228309031) (lf 4228309031)) (node (lf 8120967257) (lf 9002776810074652622884) (lf 8120967257) (lf 8120967257)) (lf 16443613373)) (node (node (lf 3154239495) (lf 918828887084220460) (lf 3154239495) (lf 3154239495)) (node (lf 34638576148527) (lf 7231889363602151653384) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369543845) (lf 1153024870108856362) (lf 15369543845) (lf 15369543845)) (lf 3326251)) (node (node (lf 88859811120685952419553314) (lf 954865381221597242) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8560262142083443769540) (lf 8781388846397831544844) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175177957) (lf 8781695117560772362300) (lf 16175177957) (lf 16175177957)) (lf 100066497314840)) (node (node (lf 130304007577771) (lf 1117024657037197408) (lf 130304007577771) (lf 130304007577771)) (node (lf 62127843434569) (lf 846773496498847758) (lf 62127843434569) (lf 62127843434569)) (lf 16846315699) (lf 136347495456832))) (node (node (node (lf 13221666949) (lf 1117002666804314136) (lf 13221666949) (lf 13221666949)) (node (lf 450601) (lf 1062965524495695952) (lf 450601) (lf 450601)) (node (lf 16778936522) (lf 8560136017098110894116) (lf 16778936522) (lf 16778936522)) (lf 141304358887615)) (node (node (lf 12013707411) (lf 100059853537326) (lf 12013707411) (lf 12013707411)) (node (lf 46734412161093) (lf 7231970428395444469768) (lf 46734412161093) (lf 46734412161093)) (node (lf 1908841) (lf 855787295105073212) (lf 1908841) (lf 1908841)) (lf 3391821)) (node (node (lf 57727112241161) (lf 918844280247222336) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162629) (lf 846773496364630028) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192090831) (lf 1153055657777070142) (lf 132507192090831) (lf 132507192090831)) (lf 107213658374184)) (node (node (lf 8707709974640019669132) (lf 116010289037324) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132505178595533) (lf 1153035863346249742) (lf 132505178595533) (lf 132505178595533)) (lf 8523800679) (lf 1144030866671910996))) (node (node (node (lf 4899151881) (lf 136347495694360) (lf 4899151881) (lf 4899151881)) (node (lf 1531963) (lf 7674476113383164837896) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 1153055656032239652) (lf 1925349) (lf 1925349)) (lf 3227907)) (node (node (lf 1499287) (lf 918844280247222318) (lf 1499287) (lf 1499287)) (node (lf 8412670170696942895236) (lf 8781587002582412951560) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474212521) (lf 1071971072335528016) (lf 128108474212521) (lf 128108474212521)) (lf 3178857)) (node (node (lf 8560081976655523119240) (lf 116554675683392) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306155323533) (lf 1153024868095590412) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129722695761) (lf 1153051262549065832) (lf 62129722695761) (lf 62129722695761)) (lf 136352529055790)) (node (node (lf 131953275011240) (lf 950367283447365652) (lf 131953275011240) (lf 131953275011240)) (node (lf 102762089264516544363790356) (lf 7231889370199221420052) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 141303956300009) (lf 954857684640038936)))) (node (node (node (node (lf 1138823) (lf 927841584031383576) (lf 1138823) (lf 1138823)) (node (lf 499733) (lf 1062965521945559082) (lf 499733) (lf 499733)) (node (lf 2023635) (lf 1153049057888632852) (lf 2023635) (lf 2023635)) (lf 17114816747)) (node (node (lf 1155085) (lf 900812289283194920) (lf 1155085) (lf 1155085)) (node (lf 1423172670715281452) (lf 6567779555349635563528) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 7852564549) (lf 936845490925469738) (lf 7852564549) (lf 7852564549)) (lf 3227941)) (node (node (lf 1466531) (lf 1116992771199598646) (lf 1466531) (lf 1466531)) (node (lf 114912455614661) (lf 7231790286609372577804) (lf 114912455614661) (lf 114912455614661)) (node (lf 9224444023324234301610) (lf 8707718990081450033212) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3449251)) (node (node (lf 33538124898341) (lf 9372062992111659581512) (lf 33538124898341) (lf 33538124898341)) (node (lf 131405532684431) (lf 8560027918612425900046) (lf 131405532684431) (lf 131405532684431)) (lf 141303419314353) (lf 112163272884288))) (node (node (node (lf 2483134469) (lf 112155286831128) (lf 2483134469) (lf 2483134469)) (node (lf 135802505322675) (lf 950373883201585212) (lf 135802505322675) (lf 135802505322675)) (node (lf 8120901657) (lf 936845490522816548) (lf 8120901657) (lf 8120901657)) (lf 137455329968316)) (node (node (lf 13892706439) (lf 900814488306450476) (lf 13892706439) (lf 13892706439)) (node (lf 12819325111) (lf 9002776794681489833992) (lf 12819325111) (lf 12819325111)) (node (lf 7047274535) (lf 8560226092389193351210) (lf 7047274535) (lf 7047274535)) (lf 3277117)) (node (node (lf 127005875314855) (lf 1144016568389730362) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262142083443769480) (lf 6936723446222775697420) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132507057627309) (lf 1153051259596275772) (lf 132507057627309) (lf 132507057627309)) (lf 10939269144)) (node (node (lf 130303739125901) (lf 950349690455752712) (lf 130303739125901) (lf 130303739125901)) (node (lf 7583965263) (lf 1062946278613024782) (lf 7583965263) (lf 7583965263)) (lf 66528306045013) (lf 918844288233209928))) (node (node (node (lf 2617319431) (lf 112156629106712) (lf 2617319431) (lf 2617319431)) (node (lf 4362526745) (lf 140753059340392) (lf 4362526745) (lf 4362526745)) (node (lf 794719) (lf 1153024869706203172) (lf 794719) (lf 794719)) (lf 1153061709118619838)) (node (node (lf 46730922074131) (lf 102258876825646) (lf 46730922074131) (lf 46730922074131)) (node (lf 97926681115943859833552900) (lf 8781496930589865377800) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807751488355205487820840) (lf 1062952877964492860) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3391829)) (node (node (lf 7046766601) (lf 1080973869248479296) (lf 7046766601) (lf 7046766601)) (node (lf 100344237589254090412032012) (lf 1062946278478807052) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773485263) (lf 1153035866970128452) (lf 140203773485263) (lf 140203773485263)) (lf 92369916264488)) (node (node (lf 61026049810471) (lf 1062965519932293132) (lf 61026049810471) (lf 61026049810471)) (node (lf 1080978823360118984) (lf 8781713106670514438158) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16712130791) (lf 774711497837576216))) (node (node (node (lf 92368171745412) (lf 1144050653250650136) (lf 92368171745412) (lf 92368171745412)) (node (lf 34638576115755) (lf 6051171642093026263048) (lf 34638576115755) (lf 34638576115755)) (node (lf 1925351) (lf 140749300875302) (lf 1925351) (lf 1925351)) (lf 3514795)) (node (node (lf 10330573011789929414664) (lf 112156629106734) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 6912860231) (lf 1153049057083326472) (lf 6912860231) (lf 6912860231)) (node (lf 136904835670185) (lf 140753059053672) (lf 136904835670185) (lf 136904835670185)) (lf 3342697)) (node (node (lf 1400875) (lf 131948912312384) (lf 1400875) (lf 1400875)) (node (lf 1062963875027697804) (lf 1153029266142167052) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 132507192107241) (lf 107214598045750)) (node (node (lf 837769598262853778) (lf 950352990869733412) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134704738771093) (lf 846773496901500948) (lf 134704738771093) (lf 134704738771093)) (lf 141303956185305) (lf 1144008871808172056)))) (node (node (node (node (lf 1204363) (lf 1116992771199516696) (lf 1204363) (lf 1204363)) (node (lf 958485) (lf 116011631509572) (lf 958485) (lf 958485)) (node (lf 2023575) (lf 1153012775078117412) (lf 2023575) (lf 2023575)) (lf 17249034485)) (node (node (lf 13758472331) (lf 1144006672785080360) (lf 13758472331) (lf 13758472331)) (node (lf 1548461) (lf 9002749773083725561864) (lf 1548461) (lf 1548461)) (node (lf 16443580645) (lf 140749300908074) (lf 16443580645) (lf 16443580645)) (lf 3162407)) (node (node (lf 125905692598437) (lf 9150485880549023481910) (lf 125905692598437) (lf 125905692598437)) (node (lf 114912455614601) (lf 8781316788803793485836) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429734148749317144620) (lf 8707746011679214305340) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359103)) (node (node (lf 59927477723179) (lf 1117004865827766348) (lf 59927477723179) (lf 59927477723179)) (node (lf 1071971074416623758) (lf 792724803412082702) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 9445818464107210014896) (lf 6442975267))) (node (node (node (lf 9463472261) (lf 131948912050200) (lf 9463472261) (lf 9463472261)) (node (lf 135802505322663) (lf 140751649865788) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354006204616) (lf 140749300858916) (lf 136354006204616) (lf 136354006204616)) (lf 14093884496544902398014)) (node (node (lf 5435940873) (lf 94564442964012) (lf 5435940873) (lf 5435940873)) (node (lf 139650796044470) (lf 1044931879700856840) (lf 139650796044470) (lf 139650796044470)) (node (lf 15638257863) (lf 1153035865225297962) (lf 15638257863) (lf 15638257863)) (lf 3522881)) (node (node (lf 1035920284480454790) (lf 9371846811632964010042) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893214411) (lf 792727002301153292) (lf 13893214411) (lf 13893214411)) (node (lf 8855504637150434525356) (lf 8560172060188781084734) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 113262784528408)) (node (node (lf 130304007577741) (lf 950362884595482632) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192781) (lf 1153019370671587342) (lf 62128917192781) (lf 62128917192781)) (lf 16712114405) (lf 1144024269602144328))) (node (node (node (lf 10134610055) (lf 113256140750872) (lf 10134610055) (lf 10134610055)) (node (lf 532521) (lf 140753864646772) (lf 532521) (lf 532521)) (node (lf 12986944728738600517712) (lf 8707800041680603316260) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17249067257)) (node (node (lf 5704425477) (lf 109955995140142) (lf 5704425477) (lf 5704425477)) (node (lf 125908377215173) (lf 7674701293364533772296) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789404873) (lf 936853187909517374) (lf 132506789404873) (lf 132506789404873)) (lf 3440993)) (node (node (lf 97318121824393) (lf 954875276826345536) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082885) (lf 7674647252368028483596) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080995317913796814) (lf 1153055658179723332) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 107214866432046)) (node (node (lf 34637770711055) (lf 116010289053710) (lf 34637770711055) (lf 34637770711055)) (node (lf 696403) (lf 6567779561946705330196) (lf 696403) (lf 696403)) (lf 17114783975) (lf 900812289282998296))) (node (node (node (lf 109962438189188) (lf 774711499179786280) (lf 109962438189188) (lf 109962438189188)) (node (lf 138001394393267) (lf 6936615357632695353352) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990891) (lf 8560136018197622521894) (lf 1990891) (lf 1990891)) (lf 3326217)) (node (node (lf 12684796045) (lf 136347495694382) (lf 12684796045) (lf 12684796045)) (node (lf 15503843527) (lf 6051171644292049518604) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 140753461706862) (lf 7449976939) (lf 7449976939)) (lf 3309933)) (node (node (lf 90068884478223274941366282) (lf 1144046255204073536) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806735) (lf 1153035863212032012) (lf 61028331806735) (lf 61028331806735)) (lf 132507192074449) (lf 107214866481210)) (node (node (lf 8929061901273685835922) (lf 950373881590972452) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1098997070630109332) (lf 6936777493816350752788) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1121531563521933528) (lf 109955994992664))))) (node (node (node (node (node (lf 90119) (lf 131948911902744) (lf 90119) (lf 90119)) (node (lf 4094058533) (lf 140751649685542) (lf 4094058533) (lf 4094058533)) (node (lf 581655) (lf 8707709960891962720276) (lf 581655) (lf 581655)) (lf 8523833451)) (node (node (lf 9597722763) (lf 8855211866882985787432) (lf 9597722763) (lf 9597722763)) (node (lf 1126004373065261234) (lf 8781289765007005958152) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1876069) (lf 8781587019075087368230) (lf 1876069) (lf 1876069)) (lf 3375377)) (node (node (lf 12751913102) (lf 9371783759039157452854) (lf 12751913102) (lf 12751913102)) (node (lf 57729796874309) (lf 8559928838321111941132) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 1153025970157371442) (lf 15906726091) (lf 15906726091)) (lf 3342703)) (node (node (lf 129204227498123) (lf 9371864833728054919240) (lf 129204227498123) (lf 129204227498123)) (node (lf 114912858300615) (lf 1153051256375050252) (lf 114912858300615) (lf 114912858300615)) (lf 141303419347177) (lf 107214866743354))) (node (node (node (lf 7158066364012550996100) (lf 927843783054671896) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1499191) (lf 950362887414054962) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 8560054952304818077732) (lf 8120901717) (lf 8120901717)) (lf 17248985325)) (node (node (lf 1171471) (lf 9371864816135868874792) (lf 1171471) (lf 1171471)) (node (lf 35738356211759) (lf 1153012773199069192) (lf 35738356211759) (lf 35738356211759)) (node (lf 15906676901) (lf 8560136020396645777450) (lf 15906676901) (lf 15906676901)) (lf 3162411)) (node (node (lf 1026915284114751620) (lf 900822184887844922) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595131529) (lf 6936714439023520940044) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 8781587031169715273788) (lf 132507057873069) (lf 132507057873069)) (lf 94568939094040)) (node (node (lf 59927477723149) (lf 1144027563506270286) (lf 59927477723149) (lf 59927477723149)) (node (lf 62127843434573) (lf 8560054940210190172174) (lf 62127843434573) (lf 62127843434573)) (lf 16577896691) (lf 131954482479168))) (node (node (node (lf 11074117765) (lf 954873077803057176) (lf 11074117765) (lf 11074117765)) (node (lf 1107989974220062870) (lf 1062965523690389572) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1728715) (lf 7010609514903689986084) (lf 1728715) (lf 1728715)) (lf 141304358985967)) (node (node (lf 149538950184968) (lf 8855355984270085161004) (lf 149538950184968) (lf 149538950184968)) (node (lf 1630403) (lf 9002812823478508863496) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 846774598292176946) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 57727112241189) (lf 1080966172667281466) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772246155) (lf 8707628891700623392780) (lf 15772246155) (lf 15772246155)) (node (lf 69826438094895) (lf 1153035866567475262) (lf 69826438094895) (lf 69826438094895)) (lf 136350381572120)) (node (node (lf 8707709976289488486564) (lf 140751649439752) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7583965257) (lf 1153025967741452302) (lf 7583965257) (lf 7583965257)) (lf 2023543) (lf 116561319559252))) (node (node (node (lf 7305658333200028598407) (lf 1080980466318344216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 991257) (lf 792710509358055432) (lf 991257) (lf 991257)) (node (lf 876647) (lf 8781713118765142343716) (lf 876647) (lf 876647)) (lf 3162371)) (node (node (lf 1237139) (lf 131948912050222) (lf 1237139) (lf 1237139)) (node (lf 8412670172896167502018) (lf 1153029265873731592) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 132506789388489) (lf 140750643134532) (lf 132506789388489) (lf 132506789388489)) (lf 3195235)) (node (node (lf 128104984289417) (lf 1080977167783411776) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886871693) (lf 8560136003903971360780) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946281) (lf 1153051260938453072) (lf 62129856946281) (lf 62129856946281)) (lf 116561319460910)) (node (node (lf 131953275011240) (lf 116010289102868) (lf 131953275011240) (lf 131953275011240)) (node (lf 1744981) (lf 1153011674492731412) (lf 1744981) (lf 1744981)) (lf 8121131113) (lf 819749693805658136)))) (node (node (node (node (lf 1204357) (lf 100059853537304) (lf 1204357) (lf 1204357)) (node (lf 7852154917) (lf 950367284923760682) (lf 7852154917) (lf 7852154917)) (node (lf 2023641) (lf 8707800032884510294036) (lf 2023641) (lf 2023641)) (lf 2056427)) (node (node (lf 13624270987) (lf 918826688060964904) (lf 13624270987) (lf 13624270987)) (node (lf 4362575931) (lf 1153002877594271752) (lf 4362575931) (lf 4362575931)) (node (lf 7047258149) (lf 846773498377895978) (lf 7047258149) (lf 7047258149)) (lf 3424537)) (node (node (lf 1351843) (lf 954863182198341686) (lf 1351843) (lf 1351843)) (node (lf 99135164195684672269221896) (lf 6051198665889813790732) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040943787) (lf 1153051258925187122) (lf 16040943787) (lf 16040943787)) (lf 3506545)) (node (node (lf 8633913990596238000266) (lf 1144024264971386952) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 131405666967695) (lf 6272631653468280750094) (lf 131405666967695) (lf 131405666967695)) (lf 141303419347121) (lf 109962102112320))) (node (node (node (lf 2483101701) (lf 1116994970222805016) (lf 2483101701) (lf 2483101701)) (node (lf 34638307680295) (lf 1098994319501459506) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288921) (lf 1153014974101405732) (lf 6510288921) (lf 6510288921)) (lf 140754267570412)) (node (node (lf 5301723143) (lf 819749694476828716) (lf 5301723143) (lf 5301723143)) (node (lf 69823216705591) (lf 7674611221371986198536) (lf 69823216705591) (lf 69823216705591)) (node (lf 9003074085041038983332) (lf 1153025969620500522) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359035)) (node (node (lf 88859811084653856798556166) (lf 102261024358458) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7969930299079227113608) (lf 9002749775282748817420) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132507057823917) (lf 1153049060572987452) (lf 132507057823917) (lf 132507057823917)) (lf 102265520603160)) (node (node (lf 95119232770189) (lf 1144050653250650208) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465225) (lf 882802293517877262) (lf 5436465225) (lf 5436465225)) (lf 9224480056519836713138) (lf 136352529055808))) (node (node (node (lf 13221798021) (lf 1144024264971190296) (lf 13221798021) (lf 13221798021)) (node (lf 450585) (lf 1071972723750453328) (lf 450585) (lf 450585)) (node (lf 6510321749) (lf 8707709969688055742500) (lf 6510321749) (lf 6510321749)) (lf 140204578824383)) (node (node (lf 12013723795) (lf 900819985864507438) (lf 12013723795) (lf 12013723795)) (node (lf 55531042086981) (lf 7674692286165279014920) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642313) (lf 882808892869345340) (lf 66528037642313) (lf 66528037642313)) (lf 3359055)) (node (node (lf 2751766537) (lf 927851479636181056) (lf 2751766537) (lf 2751766537)) (node (lf 44535388872717) (lf 882802293383659532) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735783) (lf 8560226106682844512324) (lf 140203907735783) (lf 140203907735783)) (lf 92369916002344)) (node (node (lf 8707709976289488437388) (lf 950357387305697292) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178595529) (lf 8707908115977032499214) (lf 132505178595529) (lf 132505178595529)) (lf 8523800631) (lf 131954482479200))) (node (node (node (lf 79791760605869319544422404) (lf 139646433230872) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 34638710399027) (lf 8707493781512778776584) (lf 34638710399027) (lf 34638710399027)) (node (lf 1990885) (lf 6936741474914936373286) (lf 1990885) (lf 1990885)) (lf 3252619)) (node (node (lf 12282159239) (lf 109957605818414) (lf 12282159239) (lf 12282159239)) (node (lf 8412670172895966150788) (lf 9002947931467330224136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136905372803273) (lf 140751448440912) (lf 136905372803273) (lf 136905372803273)) (lf 3211625)) (node (node (lf 1044928033423917192) (lf 1080980466318344256) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 7674701295563557027852) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662171728) (lf 1153052362060709992) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 139651063988270)) (node (node (lf 102816619585683) (lf 1044951121959649300) (lf 102816619585683) (lf 102816619585683)) (node (lf 102762974726248130400632852) (lf 7674611227969055965204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141303956283625) (lf 94564442800152)))) (node (node (node (node (lf 1204359) (lf 954863182198259736) (lf 1204359) (lf 1204359)) (node (lf 958525) (lf 1098994318964588586) (lf 958525) (lf 958525)) (node (lf 1728663) (lf 1153051256911921172) (lf 1728663) (lf 1728663)) (lf 17114816699)) (node (node (lf 5167751181) (lf 92365419708456) (lf 5167751181) (lf 5167751181)) (node (lf 12685107373) (lf 6936714436824497684488) (lf 12685107373) (lf 12685107373)) (node (lf 7852564517) (lf 1044931881982558250) (lf 7852564517) (lf 7852564517)) (lf 3260709)) (node (node (lf 1351717) (lf 1144014369366474806) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 7674512144379207122956) (lf 128106595147973) (lf 128106595147973)) (node (lf 1941613) (lf 1153025970828460092) (lf 1941613) (lf 1941613)) (lf 3187075)) (node (node (lf 24741897609229) (lf 927853679867445324) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071971074416656582) (lf 8707601871202370748430) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 132506789224625) (lf 113260637044800))) (node (node (node (lf 4630618117) (lf 113254932676632) (lf 4630618117) (lf 4630618117)) (node (lf 100617327796375) (lf 1044951124644003900) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368585) (lf 1044931881579905060) (lf 14564368585) (lf 14564368585)) (lf 140753864851644)) (node (node (lf 113259295359110) (lf 918828887084367916) (lf 113259295359110) (lf 113259295359110)) (node (lf 140200551866551) (lf 846773496096194568) (lf 140200551866551) (lf 140200551866551)) (node (lf 7449927719) (lf 8707800044979138199594) (lf 7449927719) (lf 7449927719)) (lf 3350935)) (node (node (lf 127005875298439) (lf 7527172404258653405242) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262142083443753096) (lf 8560036924712169029644) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676909) (lf 1153052359107919932) (lf 15906676909) (lf 15906676909)) (lf 4496818200)) (node (node (lf 103915728511141) (lf 950352988990685192) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750395977) (lf 1071953477867782158) (lf 53331750395977) (lf 53331750395977)) (lf 8121131093) (lf 927851487487967304))) (node (node (node (lf 2617368583) (lf 1080976068271767576) (lf 2617368583) (lf 2617368583)) (node (lf 8120705079) (lf 1099008065611399276) (lf 8120705079) (lf 8120705079)) (node (lf 778319) (lf 1153025969217847332) (lf 778319) (lf 778319)) (lf 1153061709118554302)) (node (node (lf 5704425491) (lf 900822184887795758) (lf 5704425491) (lf 5704425491)) (node (lf 117111747322053) (lf 9002857859474782650376) (lf 117111747322053) (lf 117111747322053)) (node (lf 108807456308923179341512744) (lf 1071960077219250236) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3318163)) (node (node (lf 97318121824421) (lf 1117002666804314176) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827885064449117683724) (lf 1071953477733564428) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 140203773452495) (lf 8707908145663846449220) (lf 140203773452495) (lf 140203773452495)) (lf 94568939257900)) (node (node (lf 34637770743823) (lf 1098994316951322636) (lf 34637770743823) (lf 34637770743823)) (node (lf 131955422773452) (lf 1153051256509267982) (lf 131955422773452) (lf 131955422773452)) (lf 16712130743) (lf 92362064068632))) (node (node (node (lf 109960357789828) (lf 774711497971826728) (lf 109960357789828) (lf 109960357789828)) (node (lf 94905178124558541550600218) (lf 6124958618387998687240) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990887) (lf 6936777503711955402790) (lf 1990887) (lf 1990887)) (lf 3178761)) (node (node (lf 1220749) (lf 113256140750894) (lf 1220749) (lf 1220749)) (node (lf 13893181639) (lf 9003074032256896827400) (lf 13893181639) (lf 13893181639)) (node (lf 9150666052579048063144) (lf 1071986465498316908) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3178861)) (node (node (lf 32438747504683) (lf 136347495694400) (lf 32438747504683) (lf 32438747504683)) (node (lf 1062962225558880396) (lf 8707800028486463782924) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 141303419363565) (lf 954870335600754742)) (node (node (lf 1089973376620322978) (lf 116010289233956) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470204565) (lf 1062946279015677972) (lf 134704470204565) (lf 134704470204565)) (lf 9445854497302812360920) (lf 100059182383128)))) (node (node (node (node (lf 1335435) (lf 1144014369366392856) (lf 1335435) (lf 1335435)) (node (lf 4093943829) (lf 116012436815952) (lf 4093943829) (lf 4093943829)) (node (lf 1108004269683425430) (lf 792727003911766052) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 17249034477)) (node (node (lf 11610988677) (lf 7527172394363048755240) (lf 11610988677) (lf 11610988677)) (node (lf 1564735) (lf 1153011673687425032) (lf 1564735) (lf 1564735)) (node (lf 15638241477) (lf 8560090984400371990570) (lf 15638241477) (lf 15638241477)) (lf 3211559)) (node (node (lf 774711505958748292) (lf 9371846809433940754486) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 119311039013061) (lf 1153002877862707212) (lf 119311039013061) (lf 119311039013061)) (node (lf 110016382146554406048989228) (lf 8781532987974186729532) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3383707)) (node (node (lf 59926403964941) (lf 1144026463994642508) (lf 59926403964941) (lf 59926403964941)) (node (lf 1071970524325265550) (lf 8560036925811680657422) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 8892402629997261095088) (lf 10939531328))) (node (node (node (lf 10000343173) (lf 136347495432216) (lf 10000343173) (lf 10000343173)) (node (lf 855784546461073558) (lf 950373883335802942) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761931) (lf 6936777502612443775012) (lf 761931) (lf 761931)) (lf 14093884496544365527102)) (node (node (lf 5435924489) (lf 1080958476085624876) (lf 5435924489) (lf 5435924489)) (node (lf 4362592317) (lf 1062946278210371592) (lf 4362592317) (lf 4362592317)) (node (lf 15638257831) (lf 8707908131370195288106) (lf 15638257831) (lf 15638257831)) (lf 3547567)) (node (node (lf 1035927981061849222) (lf 7600977394952135344186) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772262603) (lf 6567806579146423091212) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 1153029269497610302) (lf 1957999) (lf 1957999)) (lf 116561319460888)) (node (node (lf 103915460010125) (lf 950363984107126792) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223437) (lf 7674692289463813898254) (lf 6510223437) (lf 6510223437)) (lf 16712114389) (lf 927853686511222860))) (node (node (node (lf 11208351879) (lf 1080977167783411736) (lf 11208351879) (lf 11208351879)) (node (lf 532505) (lf 5239505895649074839560) (lf 532505) (lf 532505)) (node (lf 1585320401457348696) (lf 8781587017975575740452) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 17249067249)) (node (node (lf 14295408787) (lf 112155286831150) (lf 14295408787) (lf 14295408787)) (node (lf 117111478853765) (lf 8560145008904202862600) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789404841) (lf 140750240481342) (lf 132506789404841) (lf 132506789404841)) (lf 3473761)) (node (node (lf 128104984289447) (lf 112156629106752) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306155323595) (lf 8707664920497642422284) (lf 130306155323595) (lf 130306155323595)) (node (lf 1144046262788374734) (lf 8707908152260916215888) (lf 1144046262788374734) (lf 1144046262788374734)) (lf 10939269166)) (node (node (lf 61027123585063) (lf 140751649488910) (lf 61027123585063) (lf 61027123585063)) (node (lf 1745107) (lf 6936714443421567451156) (lf 1745107) (lf 1745107)) (lf 17114783927) (lf 954855485616750616))) (node (node (node (lf 1138699) (lf 7379472340983537303592) (lf 1138699) (lf 1138699)) (node (lf 105015911276715) (lf 7010402333927667777544) (lf 105015911276715) (lf 105015911276715)) (node (lf 1925315) (lf 8707709970787567370278) (lf 1925315) (lf 1925315)) (lf 3178765)) (node (node (lf 12617678988) (lf 139646433230894) (lf 12617678988) (lf 12617678988)) (node (lf 13893165191) (lf 6272532573176966791180) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 140753864360052) (lf 7315742763) (lf 7315742763)) (lf 3342701)) (node (node (lf 90068884532266470469812234) (lf 1144050653250650176) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465414) (lf 8707908114877520871436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192074417) (lf 900822190994817082)) (node (node (lf 499763) (lf 1062965521542905892) (lf 499763) (lf 499763)) (node (lf 1098995421161226388) (lf 7674647256766074994708) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153058410315186392) (lf 112155286683672))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136347495284760) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4094058517) (lf 116010289283114) (lf 4094058517) (lf 4094058517)) (node (lf 974871) (lf 9002857866071852417044) (lf 974871) (lf 974871)) (lf 8523833403)) (node (node (lf 11476770955) (lf 9150359772062875484200) (lf 11476770955) (lf 11476770955)) (node (lf 1126004373065261226) (lf 6272559592575707807752) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 7315726437) (lf 1153049059096592422) (lf 7315726437) (lf 7315726437)) (lf 3457297)) (node (node (lf 303139) (lf 900819985864589366) (lf 303139) (lf 303139)) (node (lf 44535120437257) (lf 8707502790911056789516) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 1153029268692303922) (lf 15906726059) (lf 15906726059)) (lf 3375473)) (node (node (lf 837764100167843978) (lf 9150539933640156676168) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 131405666967755) (lf 9003083041655174840332) (lf 131405666967755) (lf 131405666967755)) (lf 132507057856721) (lf 1080971125435793466))) (node (node (node (lf 1089541) (lf 954865381221548056) (lf 1089541) (lf 1089541)) (node (lf 4228309043) (lf 950367285460631602) (lf 4228309043) (lf 4228309043)) (node (lf 5973385241) (lf 8707628904894762926116) (lf 5973385241) (lf 5973385241)) (lf 17248985277)) (node (node (lf 3154239499) (lf 927833888658145320) (lf 3154239499) (lf 3154239499)) (node (lf 69823350956087) (lf 792727002032717832) (lf 69823350956087) (lf 69823350956087)) (node (lf 16443547845) (lf 8707709972986590625834) (lf 16443547845) (lf 16443547845)) (lf 3195179)) (node (node (lf 30239724216359) (lf 918836583665762362) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311039013001) (lf 7674584201973245181964) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726093) (lf 1153035866433257532) (lf 15906726093) (lf 15906726093)) (lf 107213926793240)) (node (node (lf 97318390292645) (lf 1117009263874277460) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465229) (lf 8707628892800135020558) (lf 5436465229) (lf 5436465229)) (lf 16443662515) (lf 136347495432227))) (node (node (node (lf 13221601413) (lf 109957605818392) (lf 13221601413) (lf 13221601413)) (node (lf 9076653868811560468630) (lf 140751649931332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 7231970443788607258660) (lf 2056403) (lf 2056403)) (lf 141304358953199)) (node (node (lf 1204243) (lf 9150503889449974857772) (lf 1204243) (lf 1204243)) (node (lf 1663171) (lf 1153019370268934152) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1098976177425383474) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 2751782921) (lf 1116994970223116346) (lf 2751782921) (lf 2751782921)) (node (lf 8634004080183119200394) (lf 9002776796880513089548) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 110620845065368920025317422) (lf 1153051259730493502) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 136352529055768)) (node (node (lf 8707655931444491223180) (lf 950340894631034892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 7584096337) (lf 7674728318260832927758) (lf 7584096337) (lf 7584096337)) (lf 8523817079) (lf 1080980471888609364))) (node (node (node (lf 1122313) (lf 1117009263874179096) (lf 1122313) (lf 1122313)) (node (lf 4362412057) (lf 6936606350433440595976) (lf 4362412057) (lf 4362412057)) (node (lf 106994141370981130044981282) (lf 9003074047650059616292) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3187075)) (node (node (lf 12282159251) (lf 136347495432238) (lf 12282159251) (lf 12282159251)) (node (lf 7822338331541218279556) (lf 8560226073697495678984) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 136904835899593) (lf 1044949474571255888) (lf 136904835899593) (lf 136904835899593)) (lf 3228003)) (node (node (lf 792726454291169416) (lf 1117005965339246656) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130306155323589) (lf 8707709956493916209164) (lf 130306155323589) (lf 130306155323589)) (node (lf 62129856946257) (lf 1153052360450097232) (lf 62129856946257) (lf 62129856946257)) (lf 13087014958)) (node (node (lf 16107577516) (lf 950357387842568212) (lf 16107577516) (lf 16107577516)) (node (lf 64327135043605) (lf 1153012774004375572) (lf 64327135043605) (lf 64327135043605)) (lf 13872496543863466164312) (lf 837764092583575576)))) (node (node (node (node (lf 1335429) (lf 900819985864507416) (lf 1335429) (lf 1335429)) (node (lf 7852154901) (lf 950373881993625642) (lf 7852154901) (lf 7852154901)) (node (lf 1777815) (lf 9002947938064399990804) (lf 1777815) (lf 1777815)) (lf 2056379)) (node (node (lf 13624500363) (lf 819747495453573160) (lf 13624500363) (lf 13624500363)) (node (lf 4094124077) (lf 6272631650169745866760) (lf 4094124077) (lf 4094124077)) (node (lf 7315693637) (lf 855780697632653354) (lf 7315693637) (lf 7315693637)) (lf 3178789)) (node (node (lf 1368227) (lf 100062001102902) (lf 1368227) (lf 1368227)) (node (lf 99135754527527676485877768) (lf 6124985642184786214924) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250155) (lf 1153055656971763762) (lf 16846250155) (lf 16846250155)) (lf 3252619)) (node (node (lf 1053944578863022218) (lf 9150666034429723279432) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 113813078204559) (lf 792723703900438542) (lf 113813078204559) (lf 113813078204559)) (lf 132507057660081) (lf 109964249595968))) (node (node (node (lf 4630585349) (lf 1144016568389681176) (lf 4630585349) (lf 4630585349)) (node (lf 105015642841255) (lf 140751649783858) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901705) (lf 801737501701455908) (lf 8120901705) (lf 8120901705)) (lf 140754267570364)) (node (node (lf 5301985295) (lf 9150404810258172526636) (lf 5301985295) (lf 5301985295)) (node (lf 69823216705583) (lf 8560054936911655288840) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892455) (lf 7674728333653995716650) (lf 1892455) (lf 1892455)) (lf 3178813)) (node (node (lf 88859811120682653817520134) (lf 1080966172667019322) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8560226109437932765320) (lf 1153011673955860492) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16175177933) (lf 8781713131959281877052) (lf 16175177933) (lf 16175177933)) (lf 107214866432024)) (node (node (lf 130303739125925) (lf 950336496316022792) (lf 130303739125925) (lf 130303739125925)) (node (lf 62128917192783) (lf 936845489046421518) (lf 62128917192783) (lf 62128917192783)) (lf 2007157) (lf 139648916504640))) (node (node (node (lf 1105927) (lf 927853678659469336) (lf 1105927) (lf 1105927)) (node (lf 991287) (lf 140751650029648) (lf 991287) (lf 991287)) (node (lf 6510321741) (lf 8781496945983028166692) (lf 6510321741) (lf 6510321741)) (lf 140204310388927)) (node (node (lf 945853788350218387) (lf 100062001020974) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 97926681079912863791333380) (lf 8560136001704948105224) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642281) (lf 936852088397889596) (lf 66528037642281) (lf 66528037642281)) (lf 3457359)) (node (node (lf 7046766629) (lf 954873077803057216) (lf 7046766629) (lf 7046766629)) (node (lf 59928820162573) (lf 936845488912203788) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192058063) (lf 8707800059272789360708) (lf 132507192058063) (lf 132507192058063)) (lf 918826693899681832)) (node (node (lf 34637770743847) (lf 950367282910494732) (lf 34637770743847) (lf 34637770743847)) (node (lf 132505178579145) (lf 8781695092272004923406) (lf 132505178579145) (lf 132505178579145)) (lf 16712130803) (lf 136352529055840))) (node (node (node (lf 110512261111943) (lf 1117024657037197336) (lf 110512261111943) (lf 110512261111943)) (node (lf 34638710399019) (lf 8781280757807751200776) (lf 34638710399019) (lf 34638710399019)) (node (lf 1876163) (lf 846773498109460518) (lf 1876163) (lf 1876163)) (lf 3293443)) (node (node (lf 1677910025) (lf 1080973869248479278) (lf 1677910025) (lf 1677910025)) (node (lf 1630279) (lf 1153035862943596552) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 1062977067220303976) (lf 136905372803241) (lf 136905372803241)) (lf 3228009)) (node (node (lf 1044931881915957384) (lf 1117009263874179136) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1062963875027697860) (lf 1153025967607234572) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1657386792662138960) (lf 1153055660595642472) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 878304194132918326)) (node (node (lf 133603213631667) (lf 1062965520469164052) (lf 133603213631667) (lf 133603213631667)) (node (lf 134704738771141) (lf 1153014973027663892) (lf 134704738771141) (lf 134704738771141)) (lf 141303956283609) (lf 1080958476085461016)))) (node (node (node (node (lf 1335431) (lf 100062001020952) (lf 1335431) (lf 1335431)) (node (lf 303125) (lf 116011094638652) (lf 303125) (lf 303125)) (node (lf 2023623) (lf 1153055654958497812) (lf 2023623) (lf 2023623)) (lf 16846315707)) (node (node (lf 9887797121270128132100) (lf 1080956277062369320) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12685107373) (lf 7674584199774221926408) (lf 12685107373) (lf 12685107373)) (node (lf 6778560549) (lf 1062946280492073002) (lf 6778560549) (lf 6778560549)) (lf 3309861)) (node (node (lf 88255274378863047984037892) (lf 7527172402059630149686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 110514274869385) (lf 8559955859918876213260) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 7674728343549600366652) (lf 62129722466349) (lf 62129722466349)) (lf 3219847)) (node (node (lf 59926403964965) (lf 8855365009061525962828) (lf 59926403964965) (lf 59926403964965)) (node (lf 936862535504150670) (lf 8781388847497343172622) (lf 936862535504150670) (lf 936862535504150670)) (lf 141303419117745) (lf 113262784528448))) (node (node (node (lf 4630683653) (lf 116553870213144) (lf 4630683653) (lf 4630683653)) (node (lf 135801968418983) (lf 1062965523153518652) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885013) (lf 1062946280089419812) (lf 16711885013) (lf 16711885013)) (lf 2089087)) (node (node (lf 1006739465) (lf 927836086473326636) (lf 1006739465) (lf 1006739465)) (node (lf 17114325179) (lf 882802293115224072) (lf 17114325179) (lf 17114325179)) (node (lf 16040927463) (lf 8781587021274110623786) (lf 16040927463) (lf 16040927463)) (lf 3375425)) (node (node (lf 819747502366670982) (lf 7822320309438543102010) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1663051) (lf 9002758782482003574796) (lf 1663051) (lf 1663051)) (node (lf 130307497500845) (lf 1153055657642852412) (lf 130307497500845) (lf 130307497500845)) (lf 13086752792)) (node (node (lf 97318390243469) (lf 116010289004552) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418185) (lf 140749300678670) (lf 62127843418185) (lf 62127843418185)) (lf 16712114419) (lf 1080973874818842696))) (node (node (node (lf 9597689991) (lf 1117004865827602456) (lf 9597689991) (lf 9597689991)) (node (lf 3691323417) (lf 140753327775852) (lf 3691323417) (lf 3691323417)) (node (lf 1040479) (lf 7674728330355460833316) (lf 1040479) (lf 1040479)) (lf 1153061708850118846)) (node (node (lf 46730922074117) (lf 102261024309294) (lf 46730922074117) (lf 46730922074117)) (node (lf 125907840344261) (lf 1153024867827154952) (lf 125907840344261) (lf 125907840344261)) (node (lf 108807751456828358694338600) (lf 1098981674983522364) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3375457)) (node (node (lf 92919941079177) (lf 1144024264971190336) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114947084) (lf 1098975075497836556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9372026984762366017742) (lf 1153051260133146692) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 107213926957100)) (node (node (lf 61027123585067) (lf 140751649472524) (lf 61027123585067) (lf 61027123585067)) (node (lf 131955422773448) (lf 6272631656766815633428) (lf 131955422773448) (lf 131955422773448)) (lf 17114783987) (lf 819747494782369816))) (node (node (node (lf 900812293645844612) (lf 6715389554328785485864) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105016045559987) (lf 6272532570977943535624) (lf 105016045559987) (lf 105016045559987)) (node (lf 1892547) (lf 7231970444888118886438) (lf 1892547) (lf 1892547)) (lf 3211529)) (node (node (lf 1548437) (lf 116554675683374) (lf 1548437) (lf 1548437)) (node (lf 15503794375) (lf 1153051256106614792) (lf 15503794375) (lf 15503794375)) (node (lf 8855486620552901755048) (lf 1099008063262589036) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195245)) (node (node (lf 90067113590792198824411146) (lf 139646433230912) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062963875027648652) (lf 8781587004781436207116) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 132507192107217) (lf 100066497658934)) (node (node (lf 1089971177395601554) (lf 950357388916310052) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098997070630109380) (lf 1098975076034707476) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1153058410315284712) (lf 102258474074136)))) (node (node (node (node (lf 1597579) (lf 102258876825624) (lf 1597579) (lf 1597579)) (node (lf 7852236837) (lf 129756533489772) (lf 7852236837) (lf 7852236837)) (node (lf 1777753) (lf 6567806592340562624548) (lf 1777753) (lf 1777753)) (lf 17249034429)) (node (node (lf 13758472325) (lf 900812290893873192) (lf 13758472325) (lf 13758472325)) (node (lf 35738356244535) (lf 6272640657369000624136) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638241445) (lf 8707664936990316838954) (lf 15638241445) (lf 15638241445)) (lf 3227943)) (node (node (lf 1026915284316102818) (lf 918834385984782390) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128107132035269) (lf 6272631652368769122316) (lf 128107132035269) (lf 128107132035269)) (node (lf 13429720636300764741676) (lf 1153029269363392572) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3441023)) (node (node (lf 33538124849165) (lf 9372062994310682837068) (lf 33538124849165) (lf 33538124849165)) (node (lf 1712209) (lf 792727002435371022) (lf 1712209) (lf 1712209)) (lf 9445818464107209818288) (lf 6442999872))) (node (node (node (lf 11074084997) (lf 139646432968728) (lf 11074084997) (lf 11074084997)) (node (lf 1107989974220161190) (lf 1062965523287736382) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1007709) (lf 8707664933691781955620) (lf 1007709) (lf 1007709)) (lf 14093884494345342271550)) (node (node (lf 1225023080049508360) (lf 1116987273641459756) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 175926223028284) (lf 140749300629512) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577847527) (lf 8781713122063677227050) (lf 16577847527) (lf 16577847527)) (lf 3178821)) (node (node (lf 1384489) (lf 918836585008037946) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 6936741460621285212172) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574799) (lf 8560226103384309628990) (lf 69826572574799) (lf 69826572574799)) (lf 13087014936)) (node (node (lf 130304812884133) (lf 950367282642059272) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965261) (lf 8707709957593427836942) (lf 7583965261) (lf 7583965261)) (lf 136905641205973) (lf 112161125564492))) (node (node (node (lf 13355835527) (lf 1117005965339246616) (lf 13355835527) (lf 13355835527)) (node (lf 991297) (lf 5460866824533992112136) (lf 991297) (lf 991297)) (node (lf 1585320401457348688) (lf 1153035864822644772) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358969585)) (node (node (lf 14295408773) (lf 113254932676654) (lf 14295408773) (lf 14295408773)) (node (lf 125907571875973) (lf 1153025967338799112) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835915977) (lf 936856486444400708) (lf 136904835915977) (lf 136904835915977)) (lf 3490145)) (node (node (lf 97318121808009) (lf 1080976068271767616) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082829) (lf 1153019370537369612) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144046262788341966) (lf 8781695128555888640080) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 13086752814)) (node (node (lf 61026049777679) (lf 950349691261059092) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728707) (lf 7674584206371291693076) (lf 1728707) (lf 1728707)) (lf 16577781943) (lf 1116985074618007576))) (node (node (node (lf 1006739467) (lf 7600833269868454576168) (lf 1006739467) (lf 1006739467)) (node (lf 138001528610987) (lf 7674485120582419595272) (lf 138001528610987) (lf 138001528610987)) (node (lf 1925283) (lf 8781496947082539794470) (lf 1925283) (lf 1925283)) (lf 3244301)) (node (node (lf 1237135) (lf 837769590544482358) (lf 1237135) (lf 1237135)) (node (lf 15503777927) (lf 792711609138135052) (lf 15503777927) (lf 15503777927)) (node (lf 7449960491) (lf 8707709977384637136946) (lf 7449960491) (lf 7449960491)) (lf 3162479)) (node (node (lf 90068884532267569981440010) (lf 7600977402648716738632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100948774286038799349235726) (lf 9003056020057410568204) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 141303419363537) (lf 900827140340645946)) (node (node (lf 417829) (lf 1098994318561935396) (lf 417829) (lf 417829)) (node (lf 729159) (lf 9002812830075578630164) (lf 729159) (lf 729159)) (lf 1153058410180968664) (lf 113254932529176))))) (node (node (node (node (node (lf 1106053) (lf 139646432821272) (lf 1106053) (lf 1106053)) (node (lf 7852236851) (lf 950357389318963242) (lf 7852236851) (lf 7852236851)) (node (lf 1777875) (lf 1153024868632461332) (lf 1777875) (lf 1777875)) (lf 2089211)) (node (node (lf 13624254603) (lf 9371720700947792756776) (lf 13624254603) (lf 13624254603)) (node (lf 1126003273486450858) (lf 7674512142180183867400) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 7852597349) (lf 1153052357631524902) (lf 7852597349) (lf 7852597349)) (lf 3522833)) (node (node (lf 319523) (lf 918834384642506806) (lf 319523) (lf 319523)) (node (lf 57729259970569) (lf 8781289767206029213708) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 9002947954557074407474) (lf 16846282987) (lf 16846282987)) (lf 3457393)) (node (node (lf 1053944578930204834) (lf 9371900862525073948744) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 114912858300559) (lf 1153052355886694412) (lf 114912858300559) (lf 114912858300559)) (lf 132507057856689) (lf 1116999922454822970))) (node (node (node (lf 872488965) (lf 102261024309272) (lf 872488965) (lf 872488965)) (node (lf 3691405351) (lf 1044951123972915250) (lf 3691405351) (lf 3691405351)) (node (lf 6510288969) (lf 8781415881189735350308) (lf 6510288969) (lf 6510288969)) (lf 17248919741)) (node (node (lf 5301723147) (lf 94562295332908) (lf 5301723147) (lf 5301723147)) (node (lf 69823350956079) (lf 6936741458422261956616) (lf 69823350956079) (lf 69823350956079)) (node (lf 16443547813) (lf 8781496949281563050026) (lf 16443547813) (lf 16443547813)) (lf 3244331)) (node (node (lf 88858040197222780681601030) (lf 927843783054721082) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035209) (lf 8707601870102859120652) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726061) (lf 8707908141265799938108) (lf 15906726061) (lf 15906726061)) (lf 13086605336)) (node (node (lf 97318390292621) (lf 1144030862041153620) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 8781415869095107444750) (lf 53331750412361) (lf 53331750412361)) (lf 16577880243) (lf 136350381572160))) (node (node (node (lf 11074183301) (lf 1080973869248479256) (lf 11074183301) (lf 11074183301)) (node (lf 532535) (lf 1044951125986181200) (lf 532535) (lf 532535)) (node (lf 2056395) (lf 7674692301558441803812) (lf 2056395) (lf 2056395)) (lf 141304358953151)) (node (node (lf 10134659219) (lf 837769590141796398) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 7010609499510527197192) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 140749435174962) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424585)) (node (node (lf 7046766631) (lf 1144016568389992506) (lf 7046766631) (lf 7046766631)) (node (lf 1679437) (lf 1153014972490792972) (lf 1679437) (lf 1679437)) (node (lf 140203907735787) (lf 9003083069142965534782) (lf 140203907735787) (lf 140203907735787)) (lf 139651063988248)) (node (node (lf 8707709976289488486540) (lf 950352989259120652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858317001) (lf 8781587005880947834894) (lf 114912858317001) (lf 114912858317001)) (lf 8523800691) (lf 1144030864524427348))) (node (node (node (lf 2751668233) (lf 131948912312344) (lf 2751668233) (lf 2751668233)) (node (lf 8120705049) (lf 7010393326728413020168) (lf 8120705049) (lf 8120705049)) (node (lf 1892581) (lf 1153051257985663012) (lf 1892581) (lf 1892581)) (lf 3195139)) (node (node (lf 1237127) (lf 139646432968750) (lf 1237127) (lf 1237127)) (node (lf 8412634141899923931268) (lf 8707800026287440527368) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835899561) (lf 1062963873080770640) (lf 136904835899561) (lf 136904835899561)) (lf 3309923)) (node (node (lf 1044931881915957412) (lf 1144027563506122816) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 114912724033677) (lf 8781496932788888633356) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 1153055658985029712) (lf 62129856913489) (lf 62129856913489)) (lf 131954482479150)) (node (node (lf 16107577512) (lf 950362885400789012) (lf 16107577512) (lf 16107577512)) (node (lf 102762974726248130400632900) (lf 792727002838024212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141303956300021) (lf 94562295316504)))) (node (node (node (node (lf 1597573) (lf 918834384642424856) (lf 1597573) (lf 1597573)) (node (lf 499749) (lf 1044951123436044330) (lf 499749) (lf 499749)) (node (lf 1728711) (lf 1153035863748902932) (lf 1728711) (lf 1728711)) (lf 17114816755)) (node (node (lf 909820592747806859) (lf 837761893963087912) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 4362575917) (lf 792723703497785352) (lf 4362575917) (lf 4362575917)) (node (lf 7315693605) (lf 882802295396925482) (lf 7315693605) (lf 7315693605)) (lf 3195173)) (node (node (lf 1400995) (lf 1080963973643763766) (lf 1400995) (lf 1400995)) (node (lf 99135754527527676485861384) (lf 792714907673067532) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15772246187) (lf 7674701321951836094524) (lf 15772246187) (lf 15772246187)) (lf 3424633)) (node (node (lf 1417261) (lf 9372026963314640552008) (lf 1417261) (lf 1417261)) (node (lf 131405532717199) (lf 6936714440123032567822) (lf 131405532717199) (lf 131405532717199)) (lf 141303419314385) (lf 112161125400640))) (node (node (node (lf 1409392645) (lf 109955995140120) (lf 1409392645) (lf 1409392645)) (node (lf 105015642841239) (lf 950367286131720252) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973286937) (lf 846773497975242788) (lf 5973286937) (lf 5973286937)) (lf 140754267504828)) (node (node (lf 13892706443) (lf 837764092986343468) (lf 13892706443) (lf 13892706443)) (node (lf 69823216672815) (lf 8707628889501600137224) (lf 69823216672815) (lf 69823216672815)) (node (lf 7449944167) (lf 8560172049193664806954) (lf 7449944167) (lf 7449944167)) (lf 3244349)) (node (node (lf 100616656707719) (lf 1116994970222854202) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262138234951729288) (lf 792724803277864972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175177901) (lf 9003074060844199149628) (lf 16175177901) (lf 16175177901)) (lf 4295254040)) (node (node (lf 130304812884139) (lf 950340894362599432) (lf 130304812884139) (lf 130304812884139)) (node (lf 6510223439) (lf 1044931880103510030) (lf 6510223439) (lf 6510223439)) (lf 7852679253) (lf 139651063988288))) (node (node (node (lf 1006706695) (lf 954875276826345496) (lf 1006706695) (lf 1006706695)) (node (lf 4362526761) (lf 1062977069569114216) (lf 4362526761) (lf 4362526761)) (node (lf 6241820749) (lf 9002857874867945439268) (lf 6241820749) (lf 6241820749)) (lf 1153061709118619886)) (node (node (lf 1220629) (lf 1144014369366392878) (lf 1220629) (lf 1220629)) (node (lf 97926681115941660810297348) (lf 8707709954294892953608) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108807751488355205487820872) (lf 1044938479454978108) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3490127)) (node (node (lf 57727112224777) (lf 109957605818432) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551661581) (lf 1044931879969292300) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735759) (lf 8781587035567761784900) (lf 140203907735759) (lf 140203907735759)) (lf 918841537642201128)) (node (node (lf 25841409253391) (lf 950373879980359692) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912791199944) (lf 1153049057485979662) (lf 114912791199944) (lf 114912791199944)) (lf 17114800375) (lf 1144046259834699888))) (node (node (node (lf 110512261111941) (lf 1144046255204073496) (lf 110512261111941) (lf 110512261111941)) (node (lf 33539064487979) (lf 9002641686692668473352) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 855780697364217894) (lf 1876131) (lf 1876131)) (lf 3350935)) (node (node (lf 1677893641) (lf 1144024264971190318) (lf 1677893641) (lf 1677893641)) (node (lf 5302198343) (lf 8707908112678497615880) (lf 5302198343) (lf 5302198343)) (node (lf 132506789159081) (lf 1071984266475061352) (lf 132506789159081) (lf 132506789159081)) (lf 3309929)) (node (node (lf 1044931881915941000) (lf 1144030862041055296) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 936861435992506508) (lf 9002893890470824935436) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1657386792527921232) (lf 1153052362329145452) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 100066497396790)) (node (node (lf 133603213598867) (lf 140751649538068) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311307415701) (lf 801737500627714068) (lf 119311307415701) (lf 119311307415701)) (lf 136905641238745) (lf 1116987273641295896)))) (node (node (node (node (lf 1597575) (lf 1080963973643681816) (lf 1597575) (lf 1597575)) (node (lf 958501) (lf 116011228856382) (lf 958501) (lf 958501)) (node (lf 1630359) (lf 6936723459416915230756) (lf 1630359) (lf 1630359)) (lf 16846250171)) (node (node (lf 11610988683) (lf 1116985074618204200) (lf 11610988683) (lf 11610988683)) (node (lf 1548475) (lf 8707601867903835865096) (lf 1548475) (lf 1548475)) (node (lf 15906709733) (lf 1098975077511102506) (lf 15906709733) (lf 15906709733)) (lf 3326245)) (node (node (lf 95119098552453) (lf 7822320307239519846454) (lf 95119098552453) (lf 95119098552453)) (node (lf 128107132035271) (lf 8707529812508821061644) (lf 128107132035271) (lf 128107132035271)) (node (lf 13429734148749317144652) (lf 8560172059089269456956) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3416479)) (node (node (lf 33538124898317) (lf 1080976068271931468) (lf 33538124898317) (lf 33538124898317)) (node (lf 1071971074416656526) (lf 1153011674090078222) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 9445818464107210014928) (lf 116561319460928))) (node (node (node (lf 4630814725) (lf 6442975256) (lf 4630814725) (lf 4630814725)) (node (lf 105015642742935) (lf 1098994320172548156) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885001) (lf 1098975077108449316) (lf 16711885001) (lf 16711885001)) (lf 14093884496544902529118)) (node (node (lf 5435940877) (lf 954857684640202796) (lf 5435940877) (lf 5435940877)) (node (lf 17114325175) (lf 936845488643768328) (lf 17114325175) (lf 17114325175)) (node (lf 16577798375) (lf 9002947950159027896362) (lf 16577798375) (lf 16577798375)) (lf 3506497)) (node (node (lf 1035927981128999074) (lf 8855337977568157040698) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5302231115) (lf 1153012773467504652) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 7674728344649111994430) (lf 15906480301) (lf 15906480301)) (lf 112161125400600)) (node (node (lf 130304007577765) (lf 950357387037261832) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436448841) (lf 7674647253467540111374) (lf 5436448841) (lf 5436448841)) (lf 16443662549) (lf 1144024267454660680))) (node (node (node (lf 11208302727) (lf 1144026463994478616) (lf 11208302727) (lf 11208302727)) (node (lf 8120623129) (lf 140753461993582) (lf 8120623129) (lf 8120623129)) (node (lf 12986944728738600517712) (lf 8560226089090658467876) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1148555360443678910)) (node (node (lf 5704458261) (lf 1144016568389681198) (lf 5704458261) (lf 5704458261)) (node (lf 112713432342661) (lf 7231979435594699227144) (lf 112713432342661) (lf 112713432342661)) (node (lf 136905372803303) (lf 140750106263612) (lf 136905372803303) (lf 136905372803303)) (lf 3408225)) (node (node (lf 128104447402149) (lf 927853678659469376) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114897932) (lf 140749300662284) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1144046262788374758) (lf 1153052359644790852) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 107214597963822)) (node (node (lf 61026049810447) (lf 950352989393338382) (lf 61026049810447) (lf 61026049810447)) (node (lf 131955422757064) (lf 792723704303091732) (lf 131955422757064) (lf 131955422757064)) (lf 16577880247) (lf 92363272028184))) (node (node (node (lf 109962438189190) (lf 6862963506918730334248) (lf 109962438189190) (lf 109962438189190)) (node (lf 103916399648939) (lf 792711608869699592) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 7674692302657953431590) (lf 1892515) (lf 1892515)) (lf 3293449)) (node (node (lf 1548429) (lf 131948912312366) (lf 1548429) (lf 1548429)) (node (lf 13490512007) (lf 1153055654153191432) (lf 13490512007) (lf 13490512007)) (node (lf 1925227) (lf 140753327489132) (lf 1925227) (lf 1925227)) (lf 3244397)) (node (node (lf 90068884532267570048622626) (lf 1117024657037197376) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1695823) (lf 9002947933666353479692) (lf 1695823) (lf 1695823)) (lf 132507192107185) (lf 107214598307894)) (node (node (lf 1089973376418857106) (lf 950362886474530852) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 972894631594852500) (lf 140749300727828) (lf 972894631594852500) (lf 972894631594852500)) (lf 1153058410315284696) (lf 4295344152)))) (node (node (node (node (lf 1335443) (lf 900822184887795736) (lf 1335443) (lf 1335443)) (node (lf 7852236821) (lf 134154580000884) (lf 7852236821) (lf 7852236821)) (node (lf 6510288981) (lf 6936741473815424745508) (lf 6510288981) (lf 6510288981)) (lf 16846332141)) (node (node (lf 13758734477) (lf 918826689403387944) (lf 13758734477) (lf 13758734477)) (node (lf 35738356244527) (lf 6936723444023752441864) (lf 35738356244527) (lf 35738356244527)) (node (lf 16443613413) (lf 1153019372550635562) (lf 16443613413) (lf 16443613413)) (lf 3309863)) (node (node (lf 8412490009117514285188) (lf 927841585239539766) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455598217) (lf 792723703766220812) (lf 114912455598217) (lf 114912455598217)) (node (lf 13429734148748914294828) (lf 8560226102284798001212) (lf 13429734148748914294828) (lf 13429734148748914294828)) (lf 3473791)) (node (node (lf 59927477723173) (lf 1080977167783559246) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523156041) (lf 6936741461720796839950) (lf 44535523156041) (lf 44535523156041)) (lf 9445818464106941382832) (lf 13087014976))) (node (node (node (lf 13221568645) (lf 918844280247222296) (lf 13221568645) (lf 13221568645)) (node (lf 1107989974220161174) (lf 140751649882174) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 761883) (lf 9002812838871671652388) (lf 761883) (lf 761883)) (lf 115457101795695841518534718)) (node (node (lf 149538950201356) (lf 1144008871808335916) (lf 149538950201356) (lf 149538950201356)) (node (lf 565315) (lf 6936777487219280986120) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 9003074050948594499626) (lf 16040911047) (lf 16040911047)) (lf 3195205)) (node (node (lf 2751782949) (lf 8855355991966666555450) (lf 2751782949) (lf 2751782949)) (node (lf 15772278987) (lf 7674611223571009454092) (lf 15772278987) (lf 15772278987)) (node (lf 69826572574767) (lf 8707800055974254477374) (lf 69826572574767) (lf 69826572574767)) (lf 131952334995480)) (node (node (lf 130303739076749) (lf 950373879711924232) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 1153024868229808142) (lf 62128917192777) (lf 62128917192777)) (lf 16443547861) (lf 1080976073842098252))) (node (node (node (lf 11208417415) (lf 1144027563506122776) (lf 11208417415) (lf 11208417415)) (node (lf 335897) (lf 6051162634893771505672) (lf 335897) (lf 335897)) (node (lf 1585320401457315920) (lf 8707908128071660404772) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 17249018097)) (node (node (lf 116558232961156) (lf 116553870213166) (lf 116558232961156) (lf 116558232961156)) (node (lf 125908377247941) (lf 7674728314962298044424) (lf 125908377247941) (lf 125908377247941)) (node (lf 136904835915945) (lf 1044942877501489220) (lf 136904835915945) (lf 136904835915945)) (lf 3514795)) (node (node (lf 128104984289445) (lf 1144026463994478656) (lf 128104984289445) (lf 128104984289445)) (node (lf 130305886871749) (lf 7010609501709550452748) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983758) (lf 1153049061915164752) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 109964249595950)) (node (node (lf 132503030833321) (lf 950350790772703252) (lf 132503030833321) (lf 132503030833321)) (node (lf 1990867) (lf 8707601874500905631764) (lf 1990867) (lf 1990867)) (lf 9372063017957968363702) (lf 1144006672784883736))) (node (node (node (lf 2885787659) (lf 7822194198753371848744) (lf 2885787659) (lf 2885787659)) (node (lf 138001260109995) (lf 8559928836122088685576) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 1153024869840420902) (lf 1990851) (lf 1990851)) (lf 3293453)) (node (node (lf 1564823) (lf 7379535399074901999670) (lf 1564823) (lf 1564823)) (node (lf 8486430125394151096454) (lf 6936615359831718608908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040960235) (lf 9002857882564526833714) (lf 16040960235) (lf 16040960235)) (lf 3244399)) (node (node (lf 102815948431499) (lf 918844281589432392) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929465358) (lf 1153049057351761932) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 141303419363505) (lf 918841538850160698)) (node (node (lf 417813) (lf 140751649669156) (lf 417813) (lf 417813)) (node (lf 974937) (lf 7674692292762348781588) (lf 974937) (lf 974937)) (lf 2056315) (lf 116553870065688))))))
set_option maxRecDepth 524288 in
private def p26894 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ea735c43709d617ea734c6d51ccf1c6c38c4e658a5a18ba730c8810b7621fc2d68e609cc711542e582a50c71398622587d101ae397272fc53f10e51b4621283d90896035c3684e5d87b2107c368c3eb1b423602344c6d10e2e1a2272dc5b50b72120272cc71b0d69045601b81149caf10cc1fb4e5585a60fda262c4c50986106a729c50b0aad39463098e4f8bb6194223ec47d08e2015c09c4e4d892e13ca725c49909e5392624b85389c8f0fcc2e04e2d8a0a02140d8818a9c0f08a42598e2c8d23381c3484e45886e106a721c11b152a083c543cacb02362a5410a8a869c8314140c34e3f8b0e125c25d815b09e538f625b85a70462191c2f485de8df7044437d4e3b89fe072271cc4fd03ae02040bc4e378976056c6e4470180b2106a358c7010d6138d625a85569c6702040e781789c63044411681369c5f174c21b84f10bf138b6082813f03b604a2715c089031138a608885a503e9389e08885a903e91b0e36986c29c4b1a64346436386c61122711c2f506612a1e07a8a869c430d842244e1f834e02140c24e1d89f6147270dc1a7031538462b18e109c330bdc0114e1780fe025270ac11108e211e409d801303f105de27e81769c2704440088019027611cc0fc4e1189f21462707c433083538362b884f49b5715840f345fd809236aa2fac5f5081617f2376c70d0dd9382e353866b1b8d382623c85568cc7198c00246678cce0012703c70d0d5d381628684489c071c3437b42eb85820dac1754491857e12441f282d09aeb042c6ba4dff86be11226f5c44706e10486085849d0241379e2518dd9821604826ebc2c105d5374625a84f49b93016c09c4aeb894e0476085811c95cb042c6ec4ac18216372237dc0c91bd1147e28f866f8cde1bea34cc7130d311a76085804b0952048208dc11b156d199634c86650de61462335c66b0d392a861c7844894d314042818448918b16a431841338902008c099848100461774075824282f700640bf81f68247042c25385a50246002c0fa411b821605ec4628a8703fe375c108821902362b045558acb15d604f40a9815f0b4a04242538aa115ca048c258800b008637a40fa8a6904d209d41118ad91ba204a46ff86a58d361c543524adf82a6042c56f811f08ce11a46f54adf800e002409c84710311046e0bd8de115be042c08e8de70235380628281889bff01fc0be84fb0c522b9a6e8c1cd1ba22aaa6fec10b0012048a6e8c1db03b237426fdc10b024537e6351867a9bef0b0402584a905cd37d632486609be70b0402584a905d137be085849d02391a8e38986a2918b05ec0858047118a2b9c2518122918b23140798a68918b05ec08588c51bae2aaa6f5c13900220622462c19b0122144c023817b0216048c08d846b093a12a4253815315ca2b7c575834f0bc6084c5658375118a080456080c91ae607dc2e982750bf21034121417b821606dc0d981b5034a2b9c5658a69155637ac0bd8adf095237bc5438df51bee37c46f94df787e6084c5754df3858237cc1754df5819207ec5604df380460cf41b84df18026037a6f7c211159537b604a86f90cff1b4c33f4dd588660fe26e9c67d14fb1c34360417b836a29a401981b715ce0d3c24682bf03662b2c0d28aab1bd601fc27d8109031e042c53e812108d6129c575851d0de61bdc332866b0d461b040bd82d104d209bc1f28ac11baa2a1a53ec1b514d200cc0db8ae7069e0694555807f031e04f40a9815f15422b942588a7d0cca374a53ecae714d201fc27d81090d321a8c6e3817914fa07340808ad89bd701fc27d8109031e042c00580250096011c56f8a87057e12341a780950cf619f4332866b0d461b040bd82d104d209bc1f28ac115d637a62d281f69bcf011c543804314d2009400482bf021611a424184a3094e2b9c575834f07ca0b44360866b0cfa06245558de580fe066c04a4de38216046a6f0c10b009612a408f4ddf8dee377638686909bb7143c046818a9baf375c543821103fe08645658ac115d609dc6ecc4a70b4a07dc00581229baf011c091846b094e2bac109820115962b0413b8dd5819207da6e9c67b01291b9633586e508c9374653e8ae91b9f02246e6c50b0311372e35187130de537260f881f3001611ac0914dc78212014c0e7812a9b8b16942e04dc39a4a0aec6a14dc180a212c40954dbf92a6096c4244dbd880e36ee04684489b73022c2244db7811214140c64db58b2a079a190c3210626106a6d9c50b0ab136c628681888aab36942aa4daf850e36b630b861509010cce17a82f702750cb61998409065936ae16083f3094a0baa6d4c10b0952048a6d3c6470cc1369628485070891368e19f84490a0e0e6a6cdcd9b0cc1368636b8d9f8e2e1b421a8c33706a136761a0839a9b37106c22485d10b9a182c24046cf821604340b546418836190422446718ce21b3a6ccc2f306720f1c1ca4d9785e60e626cac6130ca5364e30686309b230ce41b64d8f8c2616a40fb455d8a1606322adc55d08e2156a6c6c1890a1a143c2244d8b89f614626c4c4af09fa15126c3c0e30205361629385330901360e2b385651a4d3606228841f0896116a6bfc44d077611726bdcd7b04b635f612589109af720ec12388189af311441e2842b08bd115e21584569aef021c2244d75808e048a0bbc10903aa09b40bb4d73819207d26b8c1050229) (ReplayFast.packedGroup 6 0x13c476bced7065d3bd625282e69de70ce41c94ef1891635c2777c4590dae367c76c4eed88b236841ec466d81c60332232c66d08c93bae24d82e69dd3132c1874ee78b5a0fea6d4c04b1b513b9630386509dc71b541f54ee18c1a21d276fc6070c9d3aee75d864e9dbb3aa41bd4edb866e0dea76cc5b307b13b5e20a85f89dab01241734ea78a7e0abc31e4e5d85a639021adc35b08913906278832c9c6716ec73e4e1b858e3632708c36f01b60cf4011435f858e22c41af830b06e20bbc19c88b49b83174c2fc4d9b8592363606b83e89aff0bcc194435f91620b1c01f84a106160b9c17682ef06be0e5445a471b807600fc1fb47178c7618dc14d85cb020603a4455471581ca008a389c6411b351c461ed8ea688a311446bf470f821e3632386c44b1cb91c260218da88dbf114436f4115892a0452381c10d1c811bf62428e108deb043c7204639821e386a22fc1071c6505ee00d817a88a705246e04127820e049a1f5c45108bd04ae083812a8253041c0944179821205e20bac10902e905f6084817c859b0afc16642cf857e0b3a168c2bf05a10df6229837c87b30f641f543e787b20f9a22ec45108b9115622a86388c77115431d463788aa18da31fc4550c7d0e06229838086f7114c1bd437f88a60dfa002c70d000919a638a86688ccf1c5433346bf8e2a1afa347c7150d1d1bc638a86f48d0b1c2434246e78e221c3a364c7170d911aae38d86aa8d671acc38146d38d661bc2362c6b30d8919de36986768cc71c4c33146e38e261bf2232c6e708c919a63718464800b19a40024ed3896204b6083812c9da310ac22cc45108b139fe13d818708f2061400c81f69cef10cc73f463d88aa18f272bc1111ced12461ed8e56806b00d42484e39821238e2715c10f1c5537260868dc89b6f043c6db4dc5894e37126f4c1111bd10cce08683329d9f13046d94db1821e36c26c7c1111b1d1576087855c85c70b0417142e985820ba22d5c3df0b5503361f080cc823f042c08f413b821a04ea0c2c10f030904e60868138826f043409b4135821a04d21fdc3db07f50fde1ed83f6868b0b141a242e585820b92173c2c105cd0bfe16182fe831b043c0c64187821e061a0c5c10f031506260878188952b046c54a41f7822207da0fcc11103f107d608881f483e304440f841f3822207ca6b9c1111ae53b3615888789ca3181c7284e858baa3a12716c10f1c5938de0868e369bb7043c6ed4adf834a2b7a765c03f00e10fd621a83f49d931f9c12f80789d8f028c762c2b710f10fe617a841a87eb0f6c2dd83f907ea17cc73680dd09363a5e7578e9705cd3b0e19c83709d8310dc32f84eb0be539c621585ad0b7622dc1ec844b1ce13afe30386590c593af601c80709cc30f6c2df8e609d7716fc2db8e6e9d73148443b4eb785e6106a75ac5ad0bf13ace15880e9047d380e19a809106e11b0670186c09d63127427a445b88a2116a757c60b0c121202363c7110d8d3ab6294852109011c6638d84550e3218e2155c60508aa0aac2e586389d570f8420d4ea98a82229a727c2b71c9d0fa61ec83e89d4f0fd473f82d90a713a96221841a9d4710d41fc4ea18b9e17da74fc659110119b600286d30cd937360878dcc9d3b125c24046bb82a22a6a343c6bb0d0d1b2e38d86ca8e0b11542e287049c03043c7004e998bee17d420885d10b9a125c224850309011c1629f856d0c7a399c38243f987b60fe273fc3db1cfd39561ed8e548e0f1c243834e978a5a18aa736c5d109ae17ca730c2d907e9394632c8dd58b9e194222bc5db08ae3a0a1fcc5bb07f1373e29485211d1d221e32f8e64910b0f2c6cb44578c260acc22b887981d2040a11ec339089101e603c888504ba21e211dc23b083208f2441ce970bc922061598e5090ff396415e487d87b6375243dc039014121de2ea85d9090121d614b828290e7112c2d98e5c8d731aec35c46dd8e3e1b3638486cc88af373c14240799102115c36e843510fe360437086bb0d0e1b5438d8719086e21ec74c88750cbe220c1df888300f2221c22a887d05360ac443b88730c0a39b236ece611d3221d42e986dd0bf13a6e1ef84488fa312ec27a46dd8992115c3e886dd1106163c275859110f601dc1e08069156d1b763e88079110e35e41e286dc9d3321e412887d09d1b18243164457910221e47308e8d00f2221c15086051cc217d426484550fa210ac12888750ba617dc21b845710f61b5436c806907821c6c38887190d8e18e474bc40106193a5603480f09d270bb41864e5f8a42182c31546df884e0f0422c46dd8dba1b7c3858e5f0ad93a4610e8c408d171c443454e8f8ba217342404e8d90ee3a2e30682970c59396672c871880f301e443c4e898a9e0e4a743c6110c1e1202742c3df0c1e16aa741c613056a195a740c3db07f139fe16983f49cfb0f6c1fa4e7b8dbe1b7273bc0c903e101e632c807890fb103421b87d110f601a418bc0c10146040a03cc1e1062e173c7308e770be613ac03c43178b9e398444181e9144239dc2f9887d08360c5c03c487d81fe03a43288cdb10ea184c14e8876862f0c5c1798ceb076221f273cc2f7083539de21b80798fa221ec0348abd00ef01dc003807888af10d421b87d110fe220443d845108960f0422b4e0d896a125c7064e7580d20c2a739c3d91ce3035c1f54e6f8a8e152c2404e6d8a7e)) (q (ReplayFast.packedGroup 6 0xe8476d4dcf85e60f4a6cdc52d079a0db445cc4470c6122de25a85588eab011417347538b5235ca38bce990e3d0fd604180a086fb0f2c73940bd9dba1c5c738837d0ea61d5405e88b71e16373c1fa40bd86fa02f41ce8d9b117108fe07485db056e08fa730c42f0b5a0fec16385e3061d1f9e22383728e2f1f9c38b8e609cf304c42ee84c68e2f1c5c45c4e7186fa197c76e4e11807e01ca45fc5db056e195a45ec4f109ce0b9a389c2970c1a1c4a45dc05500e522c615a86130ca122ae02c8e7886fb02f41ce8ec90fce22e4215837d11620f541eb80690672384445e88ab1176101c2048435089222dc30586070896116436b86e11b3e1a1c7388f090bea0e6c26f8556917702f445d88b71d4616ec07a8e7d06ca18ca45dc7e7085602f41ce8ec90ea61d5422584590dae367c73885f50bee137c2738411115f3abc22448ab817a0df41ea87e7116201a470888bd07ae0ce445c842b073a19641f588bf0daa1b5c36c86e10db6399c6cf86c70d0e1c1c7388f091156101c204840d08920e6c08185ff0a760a6c31d48ab9176112430688af055622ac2e980e90bf2106c2648e92917722ec208840f0bf20e6c264853b0ad91c4e317862d0892127c281853886fb1c4c3f388b906fa3982708c8b9017a0e743f3842b07d61b8434386d51cce3c421becec909e217d405e839d0b760df445b47138fce22e421580bd073a0fac37086871c221c4c0328717117a198412b88ab1d8e030238bc0bd073a1f9c21583eb0dae367c7648e710e2d386e1b480a09c2322e405e839d0fce10dc21988bd116e22d621580d71ddd1c4e45c80bd073a1f9c21583eb0daa399c38983d3116a22f433086071c22095c4554e119e2e0adc2ed838b0cad22d605e871307a60bcc45c839d0fce10ac1f586d71b3e1b547338ec909e21964738832f117e38bc45582ab115e0a5c3068631094214e4281850509fe0a14080839a8e2722e405e839d0fce10ac1f586db0e0e1b5c6cf86d50d9622ec1e388b50e2619843038e111d520cbc16988b70896386a754c4c91d5215b2389c8b9017a0e743f3842b07d61b5c6cf8ec90ea61d5473884f11dee17e418882d506b2106420887129e5714fc31d4f29882a17ea793c33b06d93c9622086369e4735dc0504f2189023c7e19f854907253c7627c848509a63c6e28d8f198de21baa74cc6cd06fd39762e28636916709fc224435f813239721a8c0891b9902f63f388b908560d44458806907820d7c05e88b3089a1b7c36a86d90dc2399c363868b0d0e3a6445b8f07117a3c4612b88ab1e123c5a74cc44d0dbe1b6436386d71b3e0f043f3806908560b246cd830f07ce178c45e40bd86be22e41a888b107821f9c215852d1d3222dc78588bd07d622c41e087e700d21b543708e670d0e390c12b88ab1e2e028c02a80bd00e6024401f83749e17197c75185bb01ea18ca74cc3c10fce01a422586df0daa399c6cd88bd04ae22ac78b80a31e21366e764865f09da0df21afc8b906a222c41e087e700d210ac45d835f1166113436f86d70db2367c37386c70d16366c45b8f07117a132c74c4f07886a3a8c2dd80cf1cfa03c41638ee788060c2a453c03901420044039435f917622e41a888b107821f9c034842b114e22dc1af88bd09960fac36c86e70d8e1a2c74cc30f061a0b1c201840101e217940678ee686bf229c45b87e706a222c403488b907823c1c21587530eaa0fac21a8ea30b761b6437080f31cfa1b1c3438e9906bd229e3f388b906a222c403483c11176112c36f86d90dce1b1c3458f0b114e22f2785c42b09960c3c1868403080203c41f285e49d33028c02a80bd00e6024401d803f06ea0dbc07d84470c52189c74c48a79172112c1a888b107821f9c03486df0dae367c2158e1b0db61c1c37086871176229c7858659018622fc048853f06ea144c2b54f1781d2040c766829b056e22bc45f8f158c0a3c4e2e284549e23112c3f3842b08b23c3e370868701813b7645e82630fcd3ad66d2838f068939ce179839486a31f9c1a88e6184c622f2720c541015a2f1a708c2ed081e0bcc22488b5066a3b726c6c6070cc10d4645c8ec90ea61d5427883510cbe363445b837d07760ebc45988b50a5a0ce42cb837106da153407b82d51d5e221a6c6c65f086e398475185bb01ea39b4757862c86fb1f9c215844b08b217d436b8d9f1ce10d4676487e7117210ac45d83c506fa22cc226845906a222dc2dd87179c5e092c455435191663b2436a86cb086e13c436b86c906a21b6c38386e10d0e22ec4538f0b0cb2030c45f853f1b1a0d3c2b5437d91720f1476484f10fce10ac3a987551c2222dc22584590dae1b846cf86871ce63ad445f80651e121b5473386cb086e3b242788d99116a3aa438b844106f60bb419482c71b190d4676480651c820cc416382ed05e622d419b8351016a0df272ec33d06dd384621a82d31cba3954037806d01e63842177c2ef06f9363636b8d9f1b1a1f9a334c4d10cd21baa75ac4371c820cc416384151d6a0f9a786c03f05c9220e26588829e1707946754f0981460302783c1e5156d39ce21b85cf0bf216b47394f058676112238ac0eb0e2936866d083e69e0739a422d4f019b3e1b5c22d4eef88963bba77fc38508913bf61c086dd0c751c2e1f48d9f0dae1162338c6710e153bee07180229df310ac1f54ef7886e) (ReplayFast.packedGroup 6 0x3ede2348fb6a113176c2ea81f49f0b113c7c2503f821a40fa80dc1a12035419e28290669d4f172c7534eed88963bb2810c21920413e362188f8ca0c712948314f5782b23d5a804c34120112cee01e8b3aa10f02240c24115820a0452381c1a90e05387e0878e1ea10b169c23c84730ab216a432b470b883e112c3854f138c0a0a8478944418a7a110431d50838bb217547438e6f0ca5383e1ed8e0ea1030f6c83fc4491d6b022c75a437b8c0a0dea83ed07d042634bc10b8c4aa0fb31941078d2e9ddf10a4777507b9fd207f45f050798aae0e6a612c15d023d2d0e6128b42a0ef044c59e819f164d41d680181c2a0e70b141ee87bb8c1a11223d9c3c91ed50e9e1ce8f691ed60e9c1d083b30f650e9e3dd83a70f613dae16082c51ed541c6303906f858a0f742244e89858a0b0c7444f6985820b0c7b4506d82be4162835c43507ed41a60748242a0cf06a429c47c18f821ee416487c88c73021431c50658cba3b226bfc3cb1afd418e1f982e89d53137c7545061896a141c240505f800e004405042eb808a1284175505d92b60edc4a74f458976054c24e8f449ef70444087828688a702147bd4107820e114a7f8c0431fe1416e0428184a0b3127482bc043023d415625d8136a0a719dc34a505188e214e2726c5831c99413e1938074a09b13ec0bc504b9b9638e2824c4c1026d411e02d8134a08b13e428d504386f23622820c4bb027140fe09c8017090140f60289030a07711a40c6503982b2015c260813883a7074c0408178a06f01440965035895e134a819c05303ba40c6259812aa05f371c3528e38a05b15f42ad502b811215727aac41f1ea940a6095902789a61b4c35050258ac2156a811c4c11b9140861088215189d407e0158d70a03b14140d48e2aa037123c80b8ddf0a354066257848b1f7e405e0188d70a02b0c7c6fb50138a8618ea808c541075a0dfa807c21503fe30b2806c0cb045e07d2719c4351c65402e2a682f907254026057808e9daf10dc76b5007884e0faa795c6051e550ff604f80fa86f70eb429e83fd0c6e0ffc20084591d260dea1fec71f0e421b3473d837b07fa1162802cb49185e06846685003830e063404281caa00300fc24d832305cd3ffe28284a3035a14e27e9c4291fa60faa7fec7070db53f4e7e986da9ff7128425286329ff3335c61c819d16ad3fde61b819d16a932766678c330322324a61ecc3d18562d1c0ce8ca8987b30f40cb8191165930f664e8c50984b3094623819316c130960cb819116492d0e6508b3f033a308259ecb43184a2cf40ca8b22984b066c61e4b4396ca312c0c98ca4964f2c9c0cb819d18492c9e5a18191164d3fd60cd8d209fe7181c3174ff18946047a7f7c26f19553bb620f8eec9fdb1a1c3704c9d96d2064c6544c3d8342307a60ec10b021e30aa5adc50b030d2cee0ae8de296432cec590819503262d6a590cc3d03362c8259dcc9d183a068459d4feb894635d27f4cfe9187e08645ec4fe9842e08545fe4fe7894604727f2c3bb078a214a75dcebb0c5d3f8e32986550bb23a1a7eec41701c6039c7ee83949fc3113422c4fdf81623f7605780229fb7011c02583f69fb311d423d85589faf11a42ac4fd58c5e3aec3164fd38e0e15aa7b9c4331ee51106220837a9fa336143174fcf89de0cc27e6c4c502753f2e1ea8e5507a53f266c38103082e039c1ca8341004539562198e549f8f140c1a24fc588660cc27e1c0cd00453aee3038eb91d751d4e14287530501119643b865485e30bc42324f8980863e227e0c08301653efe2698fbd8da61a5a7ddc6050e313ee6223836c9f6f11e42e04f0188963c027dacf4305993ece29b862e9f6306845f94faf8cee1bba7d6c38b07a53eae1d08fa9866e0dfa7d3c52f0c5d3bee0738efa9f4b11e429c4fa3868a11227d0cddd0cf936de0e08db703953e7e29781ca9f3b3e747cf8c8b033a2ce27cfc19103262d227cecc2f163e065c60d4f9b832206546684f9988e617026f8c0071be13e5e0238f95894e37ea7c9c0090032037a218c42908613e460248dd68863108c21888609f1f113c1ec44b9897212dc20d4f8d90ca10ac4d24f5f89323d7a7c5c3c706dd3dde0c88c989d233ddc7c58e911a013e2e103820b18a13dde6348f771a691c6638c84589f13128c0df8dfa9f0f032406f4f8585920fa27c1c5a71ae53e062d28d729eff00240c44f7d8c1a18bc1438f7b836238027bcc60d050d3dde1018d0c9eeb06042404f7385e60f2c1984f71878a11727b7c2db01ba12427b6c52d1e211c6638c86d49ed714b41b64f69886e13ac1944f67897604ea7b2c53f0c793d8e29f856c9ec302240114f5f892e18ca7aec38b07a93d6e30282ad08a93d6604281889eaf015c75e48c187760f044604f55889611627a9c41902053cae1568f2a9ea311241428f4f8a1e02340c44f4d808637ea7a5c4e109d212027a4c61305053d1e27885fa9e8b047c00381389e871b1434b4f4189da17d22a8c5530aa2120279fc4a105cd3cf625282e29e770cf41b94f399cf6116a79bc6130cad3cd620a83309e670bcc1c94f319cf6117275cc5291d713cbe02284a505d13cb6225841f07660b243854f019e020f6278bc7e70c613c461e48d909e130acc32b4ef78b9e17ea76ec6590c0e3b262e7864e9d8f07b42d54ea989ce120274cc4a91bad3a4e36686da9ce3))) (q (q (ReplayFast.packedGroup 6 0x30fa8e1cbd917b6081c5f04cff967a2fe41058c04967b088410d820919fd2c9e008800900e12c7659e8b270346066458e51c18aca41128dfc12b000605e28dec6d51cce3caa8ddc0551f8138760ca8e1ca37346bc6e783d6a36f2b541838d1ca36b0bd419751b3803a003c050400d8036003405051b1894a1d528d7c43707ad46b619f839aa357004c00c80b2a3530d3c80d51a7838618c46c9860b0319469634e8dd9093a0cba7f6c45102eb3fb405f412982ea1a940944de79bce071c6f151a399e2159c67551a18b4a07ca88ac339079244528cfc48509620c242b484d2a33b1224083919b859a1afc34d518f81120632802d005231d444e3099112a33341fc7a944038c263a0c1a8828481db10bc20180ed0619465e286818aa32b465461f820f19fd46560fd81fd189d464e8c88e691e25464621483ea87031b2c7338380a0cb153c3039064824300f40905005a3222d440ce9004a323067c0d08b48a31f30d458f81a32009463612e8d7aa31714340c351898c1a0a5c31751878c0e18aa634cc15042a31a27b2c2a71ec93c461e08f109e4b176c32b438187020dfc2008f24a30b009c242834f23070c1c166518184f615728bfc1ad216d45f60f881f3002611cc09d517b9e623a9a7a8c2971ea145e62828e2a9ea318347a850d7852e0a12732c65f0f6639927c2c537053218c2763c65f1cd50f9e20f83e69c2b175c763442188423e12287c50f21ad384e116827b1c2638540c6517786761442794c4091e5134fe6a08d3f0ac634f2780c41f0422084c780511ba2361b828bac15b03cd401e1e090069ddb035c776517381f60d9c1fb51718ba217ea8b7c6d508b945b6010800f01bd45ae06490c4a2d312746ba516789ba17ea8b2cf971fd618c288bc275048543ee16282c106e504ce0f68132a15b0f841ef81f48c7b42b469244418c7a10042204ea18cba3a827d3c60d052e221a798cf310e41286650c84489de70ce41e491171de53aee14b86071ef641cc32d8ebb1f4d3b662148ed89e13181c1ed8449052e3dec83982b30bb63c2414290a121f6449c2a890f10e1d458e131824d10150d4e04883529dd30b2477451618086442256ec0b515b9457e29b81c8a2bb065c64c515b85fa39e2898c299226145661e083c512a1455e25f8558941b28c40c88a0ca2ab0dcc1ba833907a9454e6158c6703362cb28a8c3df0b8122e607a88b8872f0ce41cb514f8a6e18c28a6c3c507d53b662258ed891730dd41b883f311710f9e22583e6a2970ce488b839aa2930ce41e48370a28f033c385514589a60b348a1c6bf0dd5220e0348882a283027c29a81cb09520dca89fc339078e3cca898c3390a6e027c317863306e20f1c8984f1180d20302732c52d06720f24788900b06e203dc7328ffb1d5d44c6223913101f53a6e2408dad1d353e9e74590731ef63e9c317913f0a5211cc1ef85a521e636ba89fc62f0c5a14a42e0513d83d6033289dc54311c544e617c841aa26f181c32d8e64a107420c32851358942375a130c26304c21f5a899c25304ce2052784c5db1e1144c61b990638092418a84ec0c9213944be1df83ea8d671acc350512d87ee3bd47404f399e721ada895c0471bc544a67fe856ca24f16dc7635125a13621f2891c12f211d4486088810f0501447e02390b0a23b128424f8e7c8e030174380417d83ae05f288dc6b9057944666bb8344a22f103c22450d59ede435484d51158a62027c1b85113a1f61122888c8f70a9e23ca887cb57157a02d45da510d8bba0fe2885c5d7083544260d590b4a20f063c79151058bfa3a2a881c29301f5440614c8fa6a1ff0a5c07d50fd852e364a87dc613214243e614290f78a1e0d1270cc2c31c3119c61de867086a7144c1a950ef9d5e43ba87ac0970e2943ce6dd870e9d77183414b865b1d763a2a878c5bf0a6618c27d3c6070cb63e9a877c62f0c5a16dc6c250eda1ae1122875c0432161435638a90d4a1d3110c1cd50e782760be4260839aa1cb13040b6507988ea0b0c23d82c520f1438e0da8b3aa1c3090c11d85d703ed3a660258e98a1bf3fec17150dd808e376286dc0c903ed43662ee85d71b091c6e18f871b05cd435e046818ca1ab0bdc7074fa588d63e92869cddb08914346282818a86af042c08781c0826704440f5813286a70d4c21d8356a19f3e2407d44cb8996357a775c31d1dd543362548d74a197184c14250c9870e1122863c5050319431602380dea1870bdc036832ea183015403850bf834e42d285ec4a5008a375a117c231045e106a85dc5db0ca93ea62a180ad1f5142e617b8330a16f128c6fd50b5810a0282859c17f050942c62538dd887f721f41fd50af96763142856c21b18b942a60568bc89d7310a422690a88e330ab438c464f8a9e181c3278eb90c5d42ae2ed8e82a15316cc6d04dcf865e373c19650a789423e42852c2c91aa136861d982c91b421162851c39707360bcc1eb50a18c2636ec14243fb9bee0fea84fc3bb1fc11c462198710a13b35cc714846b08f214e431846718a824274338856aa13b15047d4509b81b603740114ba5986a3e6c64a4b93977a2e4c0c88ba4a133062c2348dfaa12f0b0c1ee841a9f4700641f08fa2a12b3f9c08e84a70c55424e1a0808ea12310441ef81f70481423e17b8062a11b015401c8074a11732e4684826f1a491b7631e86dd1f51) (ReplayFast.packedGroup 6 0x48c415e50f781463c4439350ed8eba099c39350a5860e0b3a848c0830716480278cc485095e1bf478c84d2a0f716047d64403856a100a83cc02d2339108e1da84229a0f00dc6834f43806e3d0a1d3c44d074d3fb61f08fec85a312541684fc58c2a3f127dac0eb1f6941de83c837a9d6b110c75a506d836a41b27f8c1bf1fe1023604690f69d133a241bd47b38f660dea441c42d11053c1e2178f069dd3142c876442388463ba2327c65b0c9d19c605686709fdb104c8484fe5884e44ba7ecc29907f93f162eb912684c309741304fb580da448a168c03705a13b461dd8fec9c2b185470a4e4181de01aa683c4951f6a0452606c04505d60dac7e28f3e965f123c6b847af9fca219c1de88508f47341c0ff8c0c8f130eec1db88448f0f123c80f4783965e2d4c0ee8afc8e7303a487042ff86020bfa1bdd07306f61ce43bc82670e591e0683987588e731ce41bd90730f051dfe1c0916e8efb0534547476d85921d7a39cc7870f4641cc39c4669891219a239cd07106f61de41bd877f089a1ce41d7872d1da21b5473387890f5e197c1608e330f0239043b69097086e1df41e790a49c83398c2ff906e8f5f0dec160800f0586005c1e987af0efa10dc195832909e201c26d0c437065d1e8e3c3907306f61e8c3d7877d0e5a10dc84b824b0ed91ebe39c83af06020f541bd87850e72007400b875901663f6472047a386f61ce43d7877d0f46368439647a3875e0b043d14da18dc21a1c78880ad0eb11ebe1e68f688f473d5471987808f0f0dec83987868e33171421486050e310dee3d7837b0f461ce41d791930e8e0dec13387a286f70dec3d1825b0e891d1e83887468f9b319c5c1819319811ebe1bd87a30f9a099c39e47a386f61eac39c879f20e21ebc1d791910daa399c3ae86050b8a150c31b437ba0e20dea1d3c41f1b410dee1bd83a70f3d0dee1d387af074e1cd4010800f058238cc06f8739074e1e5c1d7844b004209a423f81f7001e11b477685ad06f60a646fd8fe886f70084134847f03ee003c23680fb167a37ec7c483fd0c661e4432f833706f61e8a7f4d07b04023fa258ed07716393cc68ca821323b50eb679882aa874f0e9c12d873c874f41c412d8739058238cc3a3873b0c0a0a841d38f550daa399c8098726874f1ce41d683a70e811f161608e330f891dde12587769cd7170c73547c3858238cc3e15245816a2b523cac2b71ca11ce639c825b0f29490e0598102a0f73fa40ff907a8243058409050978ba603a484b4ddf888a106a28cc4f9091e14646ef901ea48305d422c523f91f60a7c4a3523d92ce1504473523b83662baa91cc5d30bb6198291bc1a5184948d60db91d89ecf0b047194c1d82160444620810b18a209bc60e416582ca3d9c0b745f38cbe17ca919c25104a61fba918c2890c5d48be224835d1e4548b62e984ed0bf539d61648e748883399c365853d0762110243fc87f0c753896712901e9d2b10bc74a50bb856e42ea915cfdb1f2948a619383d68bab17540f95183805a460a74bcc6d1752073c6454e6d8076037a2f9c4351c6616ec7518e6d0be6126c76080dd1d2d489e1e58f32a44b0d3480d4fd58c0e3f52911c4ff0aee14e2775c3671dd5488622486070aa9487e077802900d544b6172912d07ae0f3c20485810735487625784d30dd21a640e88106a43701147108f22a4230424040804f0cc5409e0c792108a2b05242588307005a12348ce81070a2a409a90cc043242f063c6f152158dde133a909c18f1b51484624e8f4ca41f063c59d5029828612c402990288fa3056c3e845178d82145a33cc6c50cf201aa906c04505ce21f46eb4e498b0e3922612c03d1849482e01f8f3e9f5f13547d7806aa4130c0403952078a72182c6bb427984f238762d481f69b97123c6e58e1ca40b14bc705520384ce215a77bc6591ded3d1e21b85d31e8d3d0e24a82cf1e860452900c05b016547fe77d841a9dfb150c77e51fd8c0a18ea8fdc0551d7947e62e98240a3ef17147b251f58a6e382a730c3db1d4616ec719862b009237fc79f40f18b9e22c2076ce61019e03c42f180ec921f05d422e4817921e096c40b51f38a120d128f8c4371d6d3c5e29b8f16a3df0e2c2ad51ed8222043411d51838912460a8dfc613056a0a126e3c4b309fa07448df44638d321a8c6e3846308bd2aae6568307155531561838c54a3d714bc32f8e0aa3d30ad472851e79a6632a40e88c7e9cef42b46b985a90891006e1e98e7707a9005600a801b016537e604a8df902f147961ef81f6a3c7022c05951df8c8635dc8ef84489ba7374c04a51e18336306a463c271039a08ac4635157883636948ab51df9b4a0e141a24e458b2a0792279c4f509e6174c7224d83a3be360c68f85631a41477e6918d290ad234b27cdcc2f1f36322a25bc435096d4776628813f18fd476e1008217187547660af8deea3af42cc01151d58052121c18383e5059e450c26a51d3805640dc7128d70a3a306cc59d51cf84ee07da8e6c48f0342405a38bc543015a1c5c31b51cb8772117279ccf3905793c167828480a3930f7c20d44b78c5a17d42fb84b71d5d471e6988c51032a32a28e2c0c701bd470e14c81e49c17183414a862e99ff382c22f41d389f6074a61fc18f0a712ff6008800900e92cf661f8b3d19fe08741018bfc987f470c61f8c4f041a30ea61fc205043e)) (q (ReplayFast.packedGroup 6 0x195a76fcedf0a4e21da6cac2b51b293d4e7a98654a4ef22c415a8f52a4eb070c87581c6a4e7091c40a455988e61562938c4c51b91404605690108ab311e42ac526f8982090a701c60510fd0dfe2a083b1015a15ac1bf80bf0a26380a8f1d1e308351c1619f8510899b1334382526d888e0a0a841c4470c5911962329082a2fb0a7c15e511b8716040a3e4d11b1ee11f1e3e487c700450a5614a917ca4d73fe42298c34a4d30e6c1bd5267878a45ea8dec367039525668de8d78909f213c4ac52658c260ad445891271b29213e12d884ea4c714bc87e5261811a09f282dd05b2009478e02e840f08920e348f1525f83ea2cf292ecad518a2053c695525b96d234c40cd8ca8a4b3396c31947d78fae096c12387d48faf223412587d68fbb098412d82590fb93fde7fb8cd4a4af2f5c10f8c369923324461881911999495632692538b46177a928c22119893cfe4ee89f5041a27f2760c5290a5a38cc74780491d823cfa915d22b17cd457685b8f950c653e6e559819115493dde66b915d16ad30d666b8f771871306e16182c507260dea5d2cf9b174a30d40cc8c1a974b3e6c0cf8ba4a49f0214716924da32e18ba925c60d2315062e042818aa4930e4c1a88f4f07293dfe7bf811ea1630024858459d8b3a12d42d052478c1216dc3164cc3a48e08440ff8cc2a48f2fc40fd8beea46710a422c4e359b5238d2915cb0f03362fca8f0cd7508d6436a6fec187030a11a46fe4e35a45639f22b8c4ff0ae238d24e3c9c7246606848f05233963e065459c52318ba6090a807d00f042a07f45f7500fa01e2f5a901c20113e9135e26b8e5a98d331a4900c21704322f8a8f2c4a71e99476e6ed818716e23eda8cec1571bdd3c3e1e28f0f1af105d61e281751af1466618e90628adf0f142b74e699cd23a9a8cac0af1b3938262398e089c4f0a047138284a2fb18348a748a1878a0eec450516f888e192c1cd512f8a6e4552619c14b18653bf60568efc992b181c32c862e938f30d464a819316a11476360851c915b271c91988aca143061c8508188a24f10448cc5123a0fe040a7a4c2b51e91433602a838b1f5d41162b19044a0a3123401982cc9e3b158c78e4faf811202ca7c6c48b029e35c2786c4fd03a205e274ec46720a139be03f814103261a92720c5b50b552f8629b9076948310d41744a13886a106a508c49d02be13d20dec4a3037a35d2218cf8d0862107c212886884e32b1c5538271157d283e2588cfe94171d9486d8f30941303bc3d74a079a26281c68044658c1e18447378464940f09c46544a058262090a500c05b1f9927c61f091e4936726cc5208a48835f06bc37a49e1863e3c324ebc9ed14a60f9452149c784ce48cc3f143dd821e0f7c1ee85051d3926ce1a58be08fb7450c2694123940a28444f883df07c2048c0d98a090fb607dc0fd8a068fb7448c4d98a1113e2048c0da89c7036611144eb8284890f447c07d4123942227c42438aeb224626cc50889f1090e3e5c4f08029027a054c0af8a01141e014425887db14160c1c72086730d3204b411182270246281a3edca111b5227c2243d123142227c450987db1f5e04f40a9815f1402283c24385e3219a283c25889b300a2282c016830709aa1ba437786990cee04b4125806a9f5f284489589f09e8b16340f447dba24626cc4f08029142227c41ed80ef0fb604f40a9815f1402283c02884b1090e178c8ea8a0b1be60c047d747dba24626cc0778a1113e20f6c6f08a0b07ca1f6c0a2815114023d145075123942227c459d8a1113e243dc0da81b301f543de01e90ed87b60f8406f50798ac23eb283bc03f2269408624581430962134a7f2c30100ed3efe18390789423083c10a8a11141109d61ef83e104ea07da508c0f513c1275e05a810113ad27ee50889fb033227c2508c19f032228427b5c9e701de26e27b4c40708913bde25990330d671acc2a24e899d123bdc59c819916913bde0d1819b19153a265a88c95032e334271dd11f1cf9358e257802b029e0c247df8d708f031e044af4d558b2a0f5a520c34f1481301623384690aad2f861a68a42948f29041838a4693030f041e2898096e30f6c2244ae7991235b40a48af695c70ef41e2897e933b26745b88d51069a35521c6c40f071a11224cec99d1ac60d2c5c1499d86920d3c5bc4781a40626723b6c0f30ecb1d948108bdb042e30123b5c5571ca638ea3b4d15507ad1d96810820f04262f823b1c4b323a51d861808f3e8ebf07f467e475d869e341a352c4fd03a21a923acc4fd03a201fc352d03d0d4a05e213ec27d08911d5e33085eb0c611c9e116917c8adb0c0c68343c98eca1d5c3ae83c90ed20e7483890730ed6464c3ac43c986f615b43ab83cb0ebe0f243b082c11c661d8c164865f001e005c39380730ecf01a457147578eae15b43b28f6b07761d823abc56d1d121dac3b2875d1ed61d8422687570ed210a422c86d51cce3c4c3c047578ada3dac3b082c11c66197c7b487630eda35423a4c30715cd15b63b28767078a43b43b48fe50ada35e4393456d886e1d7416082c30dc21a1c2b680a30182425c0328757065e093c27887488adb1b6c38384370ece0dec16282c3073641dc29d856d09923bda7f2d0ed0ed21d943ae8767078a0dec16282c30ebe3f9437086db0d721a1c38390f7073641dc29d86071ca219642b5829b0a26) (ReplayFast.packedGroup 6 0x3b4c34d868f022a347410b8ef51a690ed648688e1024a224a0ecc3b503b2247c32982b111d623e49168f411e8e10d44668f3d1a3923e615888eb106e23de131897291d7344c44088f9245a3d047a384351e7a347447582a711ed23e6689888111f1248618083ce923f2404481c90d049620da329ccd7240a07821dac1d9123e3b3444083b512e223844ba86530a7e4a5c69243b592060ac4689888101d2335c47c85d31e8e090c1eb917502b234946958ad506120ed44c448f992420a9c400826711f1248612e89aa923f07644808971121a23843298d25123e25d429f8ea70e3e1c1c2b585132311247e6ca8fad24ed240e0f38cd69203096c93948fba03a2efa47bc98b133523d61c58db2919b256c4b482c9129d2166244921c853b063c05041d999ae0a740ec885923c6183a42cc85912ea24ac156860f8202344a0ecc1d9053a216430780e9020623d45df88cd11ee077c47d8d250b0234cc0eb81dd195231fc70f8159248a2da247dc0b701722da44538ad491ef4a9403b8d2515aa160405a8d3316d2075c95348cd977e02b414d82bd0d6a399c46689a312823c4c7ad8e6b134123d65df895b106e02b44b088cd129e269c03481df15aa4a3c05e48cd977e0df41e5850f1a4a32a405b80b9039e2da456a88859eae31fa42cc8e104b6200214ec1d90ac20a7415b8ec52176344c2a78859110a349483d8cd6910b221414f893d074a2502442c8f1074a444242cc95b12c20e947828cd6853b076444288590202344c14e9255119921664428bbf11ea02b442c8bbf0a9e34cc0eb81dd195231fc287839b05f6439a47ac8cd04a2200242cc85904a2247a442c83711c224ac48682a91a2604045df80ad12c2153c4428d33129e269c0ee806919ae31fc0ac8ad491d723c447582c911e923560c781e88ca346dc69546119a3a48fc5b4450d8a1a463a0ecc94703b225c44cb861119ae079c46a8d25076e19444c448d583b225c43088cd703ce0f5c328cf4710ce099c4d44611845625c20ecc6111a4a0ed446a82f30ca607648f18cd71a26079c7a382bd02021ad45df8d97072a399c19f850f0ca2155c65484c125450ed61da897e91ab076430743b5876a2b8a329c3bd12b518461eb81d91472183c07486110ba646bc75b46118c22478c15e86b51cce1944329826712062512329c8271e5621aa328c8fb11aa3c4c47c46118c1e0f5c179839d0f361e7c49588e112ea3cac29f871f1a661c1c6028e090ad6144c31786331d5e177470785c08c1f0ae468991e31242240447041d983b225c44a188f7053e344c15b822b848e205a0ecca390456173c0ec8d250c1e03a415b90bb02060e4420d83bd086e25fa307ca390c1e256c478897f24aa10dc68980ff1d6d183e1de8d2483b308ac2e78a3907ae46bc75b80e901fe03f40ec422b845634943d783bd12b6099c4cc422b845603a493d82b7223508ae1eb8eff1a2607640588fad24f2194c2ec86110276463c8f388e1053a23320eccd1302063d4c5df8d870832039c2a986510276183c63f81f903b208ac6804eff85e604045df916f25363bfc6999195235a075c0c68ca89dff28e477f52a79c3e32a294dc8e1226623e229ed29b0a7e14f294dc9a30a8223ea4a3c3d31a4a251c4cb83a5133d251e1e98d25077a4a6a490c94712420aa447d528f8126229c5b449a780ee4a3c56a498b934e0b244c552a580ee02e456a52a3839e31fa7c7c0d7084a3e3a950c19316d14a7e81c8c7ea53b143c224529b87a6264c1d88d2492ff0f5c4bf83c31a494a662878e04a3bb31448ee814b20722b5294bcfad1a653b9e034842f0d8e1a2c7735295831e364c318919717494a4e0c781e4845708ac466453d8a7a23ca3afc75f189514e65348538a5230734645528f80d2019c448513ba2764a3629f853d11b944ee89d8962a3a736b48e94901855a0abc4804ee79dce3a52945c0b11f691b762a183a5015a1b72177c0ad05dd4a260908ad4a4ab0a7414f8900940b17745025053805601ac8298eea9edb14b47b6913f22923cbc31842a3956602d45d4429d853a0a8c46a523f869e34c28dac80d0592203a7b2c5271b0a3d2c8da4e599eca39646bf51d39eea0a12457c3391faa22ba78cc5631e31467e0a091d2a14b12f492a5045890a4112828c4892149410e2b390429f1b05248cf4eeb80563e32720c34f20a1152e2e68e408a8f0114775442d9dba151c2a5906506f6396a076c42d01d9481e04b9206896f16ec25b48838786220a90ec1492439478e8f1923ea053122c814504383ae410a78ec4af1e39175e2ee85d69e43386419845d7882a175c790526986f2077477b51398c263b3483f90aa9ffb15240c087049fab177489c42ef866e0bba32dc65b1fa9397e16182c524d1240e4d4890313550e7e2dd8ea30cbe397c3068ec10c550bbe1cf82ee9f573ff47b14f058b0234922aac5d30aa9017602e83911f5d3a4e6d68f0487430e847d58e9308b94a1e1ca837a9207181443f48d79afe2012467c8d712060a7c46748d78546235a942c2a3057935fe15382bc89d713ac21b8d7ea3c70a9c9424555a3c63b3225fc4bf0aa90f468d683d0a50b0a8446a48d7853a235a7c1cf8308354a0e8be8802a503126c27a527f854e0a943f9487f8a7e0a9c43f48858a9e221293ec15b20d3176c15b9068a4f7176c15b92798c0e)))) (q (q (q (ReplayFast.packedGroup 6 0x13ec460834b03be165c8469039046e2efa08fc1631142158408f4057807242fc6548195091e13ec3298d2b00ae0c0418f8d1d128e045469986970da624f202bc6531a5600e485f8ca907ae160469984af05f6423403a8bbf00ae33fc63f42fb807242fc654815903be31fc0508cff05f5194e2c992288a3f00e482745178692341a1a5c3bb1301047e24790011a3a04541a4851f0d2d00ae026802b0086335c0da811f039f04f46f1411f95aa34c48368d2b036a010c85f80a11952020c27d8bbf0696047c63f81cf0a2a1c2468e411f836a010c050801102a6047c1a8c46702710d2e03c8153046f283c63f402b809a076466b8d3118a200ac0ca8ca903a702140c78a390e1d00ae628848f15aa28e411b8d2506961e1c015868d0d2e151c02286a30cde1b4c69590bf19520d441808311127a34cc2c0907b07a62efc1c2846303a631fc68984c11b4611248b7855686a334941eb85611b150d2e628814b15a900ae68e82bf1a4a123c56a802b022a1a3434a86970cee1b4c1a583d706023d0c28b80090136010403c8c070ca634ac49e8d3320f637345df8351195124f62b190348ca7056c63f8051243d145e68e8d2515aa123c08a86970da60d2c1eb83011e861a5433b868d057e00ac69290bf19523d54370868707ae0c0404880bf06a3013c908806b01a2194a1a5c5610b2616046958d33060e40d211bcc5115aa08dc68e814b008a123c56a87870d2e19bc1dd83c5217e145c28d423798a22b5418283490296341a026c2371a3a0d2c250893d009a0d4466b404d846e347449e90011a56013418f8d25069612841808b69147231444a0818f1ff2064c9118ca91a6640742b38bbf130631fc0ee902893071c0c4bfc60d21e5250611b8d1d127a4004695804d063e34941a581d919ae122c5b4803111f625044bec67d1bba05346b849418776025249eccd7046e347449e834b036e36a249ec34b19ae31445b48ad5128202ec49e8d249283314456a819319524074454c0b5177d0d2e11b8d1d009a0c045b48d3106960c7c01f9001128222a466b88c382ba1a72017c07f09f6301c28d802f1bd922a66958d311a4a15a45b48c51034216bc63f88a90396168446148a9816e2efc0ac90c08b5f050c8108fbd23990d2e6988cd7046e34745b4804d06962b541808a390b5e349418e8d2b090a1a045df907b1a66158c3898ca9243a31fc0a9869c8e270694372c0890e1d1a0605a8b688b5f25fc5b4434b99ae31440d08ad5060225fc692831d1a56497405a8bbf20f634cc2b19018846f335c11b88a9069634c4246c4a306a306dc612434b846e22a4026830116d225041a58d25064e34ac9078e410d861be424686c5208a01f4699907b177d0d2e1a5818f0336309465484691c5602dc5df434b9c821b0c37c848d0d8a470403f807d1a6632a45df82cf834a0d4211bccd716d2013445486811a62314451c8237032632a480e8bbf016e34942c68712846f2da402688a90d0234c447d8c51092a0c040ec8a390d8a0d2c692858d064e0c9469587131952251c69984af059e053427e8a39022a1a3434c86a31b8e05e463f81d502b237248238d13046e1312167cd3309fa12540828b6900660afc5df8e390d4e03ec53e86e5019e0b3c2d7870c928f41ec81c8bbf18fe050c231868d02291c4e0d487128d8b00cc6e982cc8d03314424a80330602250472081a11a0e1b0c36286f90d02025403f807d19522efc4be8d25128e335a4bec327219a34ac8228d32928f31440d089412382477469948a999ae013451c8947115206dc251897d0b1a14e24bec1b712f922a64a38ad516d200cc02683011a6212341a78e410d861b1437786811152063c0cd8ca915be31fc4be89831a56052425880b509a62efc2b183511a65260e2c9815f03c525f616391d9065922a605a8095177e02ec03f8d25195241ec0808adf034a34cc6898c7f03b622a24a3cad516d201341808a3918a2251c69880bb1a4a163449e818f032632a4389c7130de924f647d893d1a563bac34686a3016a2efc83d901d1a6632a408084fd1a2607540bc493d8b1a125c8338ca9016a0f4c5df838b1c6e24f24a3cc5115aa0d3c0d08d0724ba050463f8943816a38dc5df404d809a335a45dc18f216d22b618182cc8a9f12d40b08eb08a2f13ec654404d8a2e01349058d1d0a2e2da44a3804d0b1a34944a185871a5623ec0198303091202dc1668bbf0d8a40744c18681195231440c98094809b251c2b0851716d234c42a78d250b020f3c69984f9130631440d0897d1a3a00fc77a8077117638440ef804d017a3d04456498382ba01da4becb69235204f403b454f92860e740ec898b0b2e02dc1e083af177e25f4080854f11d2344c4c182a71291262e0b18076928f145c5b481d907ae34944a189808a2f2da456a89470a2e34c42c689448a2f158456a80bb1a4a164c2c08d331a562b5428b8d1d1bee314492e81a10a31145e27c8485069e145c8c248fb80fe01f447d8ca892ff02ec56a494795aa2da41eb8945817634923aac4a10ea9250e1a6834b1a62482c68e4941869a0d3c692831f1a3924f66998e6f18fd23e6180816302b20c7c6958c7f1a4a15a481048eb84523b4a466c70f010a2da2329c0f3180d0bee0418bbe81d709746df404d844604f4003804d01d604bc17d8c7f00c6058c0ae8d2b18a2) (ReplayFast.packedGroup 6 0x34cc66b802b068e014c819869b0d7e07a45b488fb0062491405b8d2506ca347415f82d103a6199a0f4c48b068e0da41b58d251a3a00dc456412b9a66073c69584af18a2122c03c803519ae00ac1a3812b1952064c5b4836906d6349468e8567006e0c0c16686bd0d861b8c377904309a62efc2a7925c82573144095803519ae40745df845316d249140ac8f450a89073e03c8c51025600d46998cd700560d1c2c3851718fe073c65491e703262da41b4836b1a4a34742bc81e915a915e624a803702820144182919b2061145e24b85871c6e1f445df913f06f6145c654819316d20da469280b91eae2b5228bce3f0976056c08684970a0a1c0c81f90551cb6385203ccc51006a00ac1a385791a56122c2cb8ca900f231fc0a1851716d2183e2b68fa1202d145e1a3836906d6145c6924079806a183c56a812b19ae05640a680788c1f00ac1a38eeb0d2a19fc361856d2306183a2cbcc510af204ac2cb80348c1f34741b58b688b2f3144695848b00560d1c2298e0116d201ec018897d012915e6628812b006a335c0158587039e15e409e81e28af332a4699807902c6056c56a8c7f23ce39bc81e8b690d360dac34781151a39073e66b80350b0e314409581cf03d3058c0f44545816e349223eca7d020a0afc168800503a70f8c06280d31cda301a0e7c03519ae40745df8ad50d02335c01a901d177e00ac1b480b91a4904ae01a8d3319ae00ac1a3818f037206a42988b69195223ec27e856d0cfa19ec6ee86a302f238e48f38bbf1c6e34ac2459017023f04f40f3403599ae34c401a818f023e04ac6548195215d04ae0c78b3b031e34c451c8c510342233208fc035031e34cc6988cd700560d1c56a81d3025632a40cd8b69008641b469584850ac611f40e7811e88fb41b46958de106ce054c6928c7f03b30c2490e412b95aa04ac5b488a919ae28e438941d398a234c401a8195195206840e98b68825728e428e411f95aa047c68e40359a6634c427c8cd700560d1c0958d2b095e158c82286f30dee1a8c3718a7d08fa076456a857918fe00d465491e71c723c342a28bbf00fe0ddc02a8fc116d100d60ae9237034a129c2548d351a3a00d48958c068af300f40ae8adf195238e48608bbe83b311f4699802b068e411437c867f0dee29f437686f30d32335c51c91831a3a15e463f81491f1a041c8198d2523ce076c5df8359034a0764689457999ae00ac1a3815315be378465481b516d201fc013809488fb34cc0158347208a1be433f86f71bba1bcc351869919ae31447758ad508fa32a471c8bbf0ada2da42a78c7f0286371a2b6c0311c2d153e0ac80551f8244fc846447d80560d1c82286f71bba31447758ad50dda1bcc34c856309f211f463f8143204240cc08a8301177e347402a8e1088fb31447758ad519ae00ac1a3815908fa0c9c5b4814d20350c9e0d38f58825734c4095928919ae41b45b48d3300560d1c013856d02be06946f7412b9a6234cc66b802b068e31440958ad50a9e2da401883270adb32a403f80950cf61a8c71c904d177e38dc8f343278056335c6998d3102562b542a78b6902c615b45df80b7064d15b60b180551f5e44fc03b454f82c6314424783470a9e32a42b68bbf1c721aa433791c1064f349419380768adb123c02a908d0a3e0c041918d251a3a470401b86c10599153e51c81a70a3b0214387412b98a2123c699812b16d2153c28e8c7e8a9f050480f868d0d3240f481981db0a73183c5df451d9286335a095c48f1a66335c015851d195214e463f91e700a205042598e25025514e61a38e37177e372c71c451d891e335c51c81a70a3a31fc0a0901f0d1a1a648198e07177e344c7a781d88a3b335c0d3815b029601e228bc56d1a390bee34e8d1c846f05540384057864e015a0ecc27d210d047e8db9183228624f2050c31d1bed015e2bc854e809b016c7d7402b83b20134015811f19ae015c628815d1fe1015e51c8cd70372047c01c80a1046e34ac0438083217e32a402b8d2505f615dc1a58e9d1ce6488217dc48b1a4a2efc699856706f213f40eb8d890dfe1bb417d813d164d0bee2578ef709a631fc180815917f908de2c38497240d04b624584b120421ba437586990d1e04ac0008d70823f28e466b81b9023e010c7f8906d094604f40a98d2b244634cc0968d250ace34cc63f80432212028465491e7010613f45df83791ded04b60dc858d240e028208fcc51025a34ac245925d023e349456a8cd7037228e48d9800d046e0cb402284a1181a3c8c17a8eae846f0c241a5875515c615dc68e8d33095e134c37586bf0776460a096ccd7037228e45348e48823f314402bccd7037216341e98e9d00ae13fc911849f0c5a181c2ab40578372015c24f8d350c5a111c8518083014201041108c0680af06e451c8538805701340ec802b19ae438c6988c5100ae047c628812d1a4a04f401c90bf1952065424784fb2002347401b8349046e0c0428e82cc846f400468e8349007242fc65484fb069642342b0857b177e146c8258d32825b194c08fcd2b0286221202bcd31007242fc6548195091e015c692811f1a5615a411b8301025a22842cb903918fe408437586f11b1504b602b8d25007242fc65481950602145c68e84fb02b223e463f86e90dd612c434c868f05f62cbc3d78001049604b211bcd2b1a4a34c401c90bf1952)) (q (ReplayFast.packedGroup 6 0x241a47cc83d119b092c48948b7916e20e2460d1631af522de1318976916344ec91e48ad81762bf2454c8a9160e02ec5e348a9817202d45ba48a191422cfc05c8afa914302d405d8ba08dff002c020925e8af315e437f4885812e03cc7e1487b81ae1c2a37cc6f914c91f6e01690508fa30e941dd89608e1320dc12b890c8e07032c0f846ff9a3e2b2c1838d148b573abc2d58d848df32a9c0c98a928def024c5a442c385860b1494346f3870e0232378c08510f51bbe0df80831c351bb613481f689e714cc76f44bb83422da2030c06120a90b461688ab280c312ec820806109e500d60a780348313063c0c444fb890a3e3427d8f1a85a30b4466646e399423fd45b0405780ae40aa360c6071f651ace68780bb16bd1aa63c38fbd1f191a9e18083d68d03040468844f380be13ca33fcaa7159e066c53245078a0e155a284c4b50ab6155c60285091ce63742335cc7719420744691466787862b8a329c4a9009637640ef8dfa8c9731340ca8ca68b53001c1a8459780b63f022bcc5791a2e0c24564457986060c14566456d876e0eec44e44f589ea349a2a7ca93159e065455345458a3630ec0ff8bda8a3707f410a8bf8891b1234690451784c21f7412f883a88fb11f463d44f59892065465144d1971e06545cf44bd87b6284a24dcd21188e06845b0448d99420654623448787820eac4c9447d982e0654635445f8c123d7c83042fb8a1622da151c2a316910b4605c8ba8859b12d47294187831e061a0f4cefb0205078e25e855e83a7446422441cf84fe16a40fc41278c6643ac093412b8086012c1b94127890e18ca04aca37145e0f944f340758d46371a01bc4af096631e201ac3071a0d00be18082e6804f12cc359903c8003335c01a8001004e06dc03a4027806a335c8ee80268057064c2b6402798a2000401a8cd700560d1c0178ad5004e32a401b8b690062064c2b6867d1bba35c408a848b1a3a34ac0b183231c1901d62bb81e4805f00d466b8001005e349401b80bb16d100de2bb81b903c900be628800100560d1c1b283691a3a2da424a80271952064c2b68fa1203d009e0008cd7147206a4001c97f0de9000601a8cd700560d1c69880371a5612140008b69000601d409e802715aa025469283750ad212a46f0923721ba063c0178ca8812b00d466b8075027a01e203ac0030056335c01a8d31006e34ac0008485068e009c56a903902ba00f463f84b1012a34941ba85690952378491b818f195213ec67f851b177e1bdc02a86ed00ea0c04269409582ba01e62c081e6804f00ac66b80351a6200dc695800116d2251401b8d2b00f231fc0158cd7006a34c40008b691152335c01a8581005634c401b8d2b00022da40138003068e28e48f782cf1952379433e866b14fa041c8c181cd1a3a344c1ac864b089101e60158cd7006a34c401b8d2b00022da40018153204622a2001c0371a5600d466b8c51000649740a1929e800700ac66b80351a6200dc695800116d200c40d08347239a1a3434a86990cfe15b404a8ca900f6000c03e855d177e015c69280bb15aa40e40808c7f11d6344a02bc58111ea47bc25e88b08003000462881b500ae2cec56a4057800231440da834700ae31fc03c8d251f1a1bac35f91831b52347203cc58103c9015e0a99023177e02e478281e28003041465484fb068e065402b8ad5207231fc0a1903918fe12c40828ca9032a13ec2428cff177e01547e0838b1a4a15a428d86f30dee1a646ee86ed165e1344000824d1da5015e24283471dd61a5434b86c30cde460c28d8d1d0ad20d9c69240379a6200d466b802b0af612d403c8c7f024e2da409580371422015c66b8035027a12740e98ca9096a15ec508830100560d1c0138de50cfa29f472082fa806f04ac09e802b19ae00d403c8c7f024e15ec01b81c903c500de03c8c7f025631440a08ad50056335c01a812716d200c469881a1027a12d42bd83471b66073c5df8d9900a601f427a8095093619f401b8d1c839f36cc19c88f506e104ae0158cd7006a01e463f812716d212d42bd8d310256314424e815f1422074c65481cf00af2b5402b832306e9073e0158347004e073c33e8de483a706942858f7e839f0c0453e8e410176347418e8d24825700ac66b803500f231fc0938b69096a15ec6988347034200c48e686950cfe15b404a8ca900fa36cc5df838b1d85049e25a857b1a620d1c8368c51020a32a427d8195024e04f40a08ad5039e2efc029808108be1a9c01b812b1a3900de01b847c839f0154846851f1f820c8c6c84127a0da31440828ca9032a123c25a857b024e2efc231868d0f0e045456a8d1d02c604ae1919280824f0414654906d18a2049c56a816323f5049e80f868d0d3201440808d13039a08a409341058a160c9a03cc035096a335c2bd802b1472056c82481390022018402f84f3093a3014440855d03c6027c0e4403599ae00ac1a38d33006a01e42468ad5020a34ac0958c7f0292073c5b480b5177e40748f38fbf1a3a0d944a241cf895e2b541a3836906d6349468e91b70ace12243ed91828257335c01a8079091a2b540db81531fe22da405d8f451a49041666b8035246a01e601a8d3319ae00ac6288079039e34ac0958c7f020a2efc80e8ca903262da41b4836b03d2349468e86c30ace0c0c3779020820b31440e78d2b025631fc0a18105006a) (ReplayFast.packedGroup 6 0x31440cb8b2c897712ec6288b2d0346319a25dc6c5097634c2362c19f033a2e0a31fcc59033a2dca2d8cc1303fe342a2b7cfb1161d15165aa81a119e914be2978bd489d713ac614452f97be066c58544eb98ca066c595446d93f211221d7c47f08da0e941d7899688ff0ec41de83c5132511b64cf83bb13290f261e4846d0ede092c398447b8a5e02f223ac4350b763a84160446d879211b43d385d3021a0444074824088db0f241318730884b440405e43c984ba091c12d810d02221d0c39480e923f10b0632c82c0858b0a5c16243ad8bb6043408882b7048b03a4122437b8b1a07221abc2971ef50c3607a80f3061907ee0fd8544861b043c08583571f3a02f20e1c1c3174a02f2162c60d1ef50a5614a80bc8587119c7eb42c18c0e0f6c39185bb230e398453482990e210a4e007810f1ec1079637d88c521b501f614980bc801f003c03e82630e6901f612e800f801e1d1412d87aa803b0a9c31d401785323252007c00f00fa096c3cf400f83ca00743d9800f002e0b0c039807d06f60b0471990650cbe1f043b387b883cb079412d807c85870dec16084ea83cb01f4215801d058238cc3d983c90f2e1e4483983bb213e41bc3bc86d50db217fc1568e670d8e079429d863f0802172c3b89097086e39d43c641e58856427c370868706f60b1472f922701463c443c6407d8e6a0b0471990730e8e1cec396873d0542107c225828b1e710076160801d0e8238cc83987470e761cb439e8d810daa399c79583c880430c0c56d401d83ca00743e5802107760f043df846d0f69008600e87c5003a1f2c186844b20e61e1484b9071102e0eb43e7401d83ca008429b801c80430794010801d88ea0074212914d0dc21a1c22583c503ca063c23d847f0a7616c4242856f01860304051807d05860f5c180874f0d8a21ea3a7c34f10f515be23a83c5003a1094225847f0a7616c4264847b229a1b84343830d03ca0b0403280691b9e46e43d882c3014602fc14c8091069e451c07d447f88f611d400e8425229a1b8434383c5061a07941608c1b1cbe0f5c0518f0f164e02fc03280911b9e13c43a7834f0e160a6406780fa88f711d400e8425229a1b6c38383c5058215bc2b584c90a76306c72f91b901462bea23ac777061a425a010c09f21f500763e1830d0856453436a8e670582003c010801d002e38cc3cb909720de41c43b985ff1cc61f1a236c37b05820b1404f8f8a8843035c210430d886e0794160830d08f611d48d78c1b20e2155a0f2cf6722da11b40078dfb08fe008483981f703ca403a3f2c19f18711f8e14c80bc838f3a240e380bc8fc330b461b820d17ad1c9666b8c99033233da22ecca708b9116e4948923059224920e4c1c9163a02f605e825b017a116c12e87ee88b702f412d845b0fe21e543f147238b763afa2f9c28b22f9116e05e8dd31bca35fc22d87e90e4a1c8c3f087e504ba0a2c30287ef10fe174c2f987ec9aff379422d87e907b635fa6f2c0bd1ba61f8e12387e29aff0ac47a84bf987822fe48034353a1fe0d4c6c947eb88963c043e4445b9ba61fac20f844b08b61b8435c80bd0fc23c046bf4de38c1a38a484e865f1d151fae6e987ea8e2f0ebc21583811dc510ee1d782a70efe10f421d8efd08021c5a6f0cf6f1c32383a3f4c7e91ba7096c05e4dd1994e116a6e5c09f22bd371e8e38dc718ce06646154dc78322067c6604cf3821e3dd2642caf102823212677d1a319f12cee59d8ce519da15946774b3b967615a42b38cf296772cec6734dbf88e23f541a24b8b83322e2a60cc19b19312f6682d8ba4954705fc7bc49899d4a0e6a093c1b7024d146e8d08e8d03e507ee28d821103f62f62334c09f0a6e3ecc1fe87e70c6618247fd8e468ccf3abc7e8434b9cd24532186c09f225d0c2e1a5866713120edc4cb40d5813643d2068c30d0cd20c2a002c0d501a200120a5caa3029630626ded299031936ce7988e570ec936a626f91709b33296452283e513dd365e03690b895932b246cacdad00460a0c0f791d29b230f140604d8b9b16105c0814d8b9b3a07a2344c6891d290fe621b83f89b13174421b91669a2f345c8344d7b827e2a6a68bd0ab20463b32687cc6102962bc267fccc704de3262653c44d0896213a51bc469023228da651d275031a42c48014ca19fde340a635c36523792b2600c8ac8987744848eb4bfd86da114c1b74bf99dce1b622d8d12908b50b2e16585b107cd2e7e46c926712091dfe056877e96eb350c1368cb89677158c67443f98ba20fe2597cd8703ed2c9e0338f0e95f701947874ae3a242038c77d8ac982fe389a53ec3cb06591dfe1d785430efd15262a6854924b128de295907493030eec4c048b18ac222c2384d1330e1107662b381d88a2f04f428b412d828604b238dc71b13c1284e1618fc8942309748b148c1a31a2302507c3e10891146e107851a927b121449e46178c2e3ff23aac36b0ea9152e304854a8aab03a42aa49ab8ba249ba4d4cec11d45269e8c591da874311341d0476382821d8a4d1cf030555255e1d789569343421c081499b968e0684615498b81ee271a4c1c10f1ec2040a4c0c44d01264902441c3c107762522076c3c300d21b9c363868b01da220a4bfc4070e1e462c6de497d88ce3e624a3ca4514aa0d3c4ea494582862a8a4a1c2c71dcd25061508e0284e7181413948fb8496))) (q (q (ReplayFast.packedGroup 6 0x218c5b88e0b01ba036c1f9833b067a1d1c8aa87911bc1115e2aa886f10721cfc391829708ae47a440b825310d91c8e2aa886f107220a4401829f02e6181c14492930e46028c056885b142e322c09180f7047a2ce40498852942f267c5718a1721451c8e3918ac113b22c9a391cc8d02022e72144c289051e20e2144c2890aaa21bc39f8e17017a1554437872310da205c12988389c2f218c78088668aab219c41c8803054e155470b8816942f08f48a58101142d155646285549c2f091c41c484788a21b8435c92828aab218c43383db108e20a43068e17086a155270bc83904ba21b2423c83901d20a2c12e886d0ba612f4401917d08761adc42d8e7b05e6401c42347f184be225214cc5cd0ba21d9c39d8630817b0a6405e418f831e1fc23f7c18f0fdd062e0c7818a8c57063c315451d831e1472706c18f2495005e00b80bc95472a8c05e46e5831e1b924d0c18f13412f660c78bd89c1743c405e400f801e02f2651cca301791fa63f480bc8fbb1f7405e4127824e02f2334c66901791f5e3eb80bc8f9f1f3c05e4a37946e02f26dbcdb7017931ae63580bc9c1342cc05e47c78f8e02f21fac18f07e925fe0c7897e8f871f0c05e45ab8b5602f2701c18f20bd000e0c780028de3063c3784e01831e415a360c6c10179185e30b80bc8f731ee405e47b58f6a02f26ffd263017937f690280bc89e713cc05e4dfb831e38026f7cfb3017937b60c7915c9bcb063c9274de3831e49226edc18f22d1374e0c791e49b9f063c8f04dcd831e37f26e5c18f233936c60c78e349b5f063c86949a7831e269a6d6c18f21412f865f080bc8ed71dac05e4d95831e44aa6c6c18f1bdd362e0c791789b0b063c7244d7f831e488a612c18f184935ee0c7921a9aeb47ac05e4d0f9e2e02f2679d1f5017933b60c791d895d7063c5754cbb831e3d32649ce0b0179323e0c78e448807063c2014c67831e465a632c18f2315317e88a80bc9877469c05e4c37831e3d3a616c18f1ea100360c7800c9853063c8b24c23831e3e5260dcf8501792f5e88180bc974b3f6405e4b5ba28202f2595d13101792c9e0c790f2964b063c7f54b1d831e3e92587c18f21691de63bc80bc9617063c84c4afb831e4252572c18f20b12b8e0c78b5a87fb0ff405e4adb831e3732564c18f1fcd2b060c790869457063c7cb49fd9f3e02f2453c18f114d27e60c78e7e88af063c22b49a9831e35d20bdc17b0179267e0c78dda9337063c5724997831e2b024cac18f1b611cee39d80bc8a4f149c05e41bf837e02f20dbc1b70179045e08b80bc9327063c6fd41b3836602f20ddc1bb017906ae0d580bc836b06d405e41b9837202f20d8c1b10179027e04f80bc8137026c05e41ad835a02f20d2c1a5017906a60d480bc834f069c05e4181830202f20c1c1830179025e04b80bc823b063c08e41e1831e07820c2c18f0309148e29180bc83bf077c05e45318a6202f20e5c1cb017907160e280bc8a6b14d405e45338a6602f208cc119017914ae29580bc8383070405e470f831e1c3a0bfc17f0179260e8a780bc8a6f14dc05e478581d24432333c66701790a663038b7107b60a642ed88bf056e03a489183fd013e14dc7c2833d0f0a0fcc8aa41d387be11e430481d292e31e7c3df486792e2096c43348c5883e112c44248af9b9602f2442cf011e711b761d286dd08023bf243dc79f0bf121de0918a15032227ca3f8c32d079a363491747efa1a249323f6c5e31a4d1bd66768199192518ae37a918b0c5501d634c807481ab1c54121400f801e03523f4c00f21dd199e00786668fbb003c67947d7801e36523e7c00f15911f360078d8a8f97003c7ef47c7801e30ea2a4c00f0a911f1600789828f87003c44245ab801e16aa22fc00f08bd1f060078fe28f7f003c8ff41e9801e07a23dcc00f23a51ed60078f648f67003c74945d7801e175a1cfc00f073d1ec600788ae89e7003c27944d7801e135a3d5c00f13511e7e0078e8e88cb003c2324797801e3ab232dc00f0cb51e460078efa8f1b003c89244b7801e12da3c4c00f1d351e1600790d48267003c099464f801e193a3bcc00f21b11dde007909a8e2b003c38a4773801e3aa23b8c00f1fb91dbe0078f4a8aa3003c2a84767801e3aba3a7c00f1cb51d1e00788768e8b003c7434741801e36b239ec00f1b5d1cee0078d848903003c2404023801e008a39ac7cd22a606544cd46bb9596159c566463f8c7e317c0c88cba8c7f067c0cc8c228937126c31f819f03462c9230acd0f029a1aea2fbcced199e068c5a745738332323a2a2c545186d0d1692b8c2e82cb059420c840d0c4e17da0b2cdb30eca3cc46b984790e5200243968735068a00ec0038615082603fc14281650a6e1c3a0b2cdb30eca3cc46b98615050a11ac833816504910d1620b84130ae616243dd852d068a03f41cc4735883210342fbc5f711811ca6394872da1fa36ca124c7d70492096412f880a8e531d947988d730192037c6d986150826103473e8dff0e521cb40d480ff05091cb63b28f311ae636cc30a80c901be104c2068e7d1bfe1ca43b681c1001e3cc43b28db30192037c6b986150826103473e8dff0e5209ec57147298192378c460408f801e106c8ff80fd011d098613087dd112d052e0a5920313f9052e0fe8217145505160a581451af51c463c488508d8b1b140c892a08d8b) (ReplayFast.packedGroup 6 0x374c0da40f9837628a407c81b31bba08045158a5281f306ec51480f9146a05c409180fb034a28ac10083fc82e328d451489d107b604846f98a4308860dcc222840f02e209bc143845b0576295451e8d55020226cc1ca8a49126624ec18183a9149e164449f41bb81f211140dd815315be048c106863915be048c0a980fb041b06cc6ca923b033608320ddc1bb10c7011c8764639a23e18c20ddc0f9037603e422183db024237cc1b98639036603ea31cc4110826090467686390496245443189ca922b07fc11389de90c70f6c0908df3144a26dc513834f060e20fa31cc3db024237cc31c886301ae07fc8da8a2490c70f6c0908df313d227ac4d7834f060e245231cc3db024237cc4e689c501ae46d207cc10b088a010c07c90e301ee0a1c1418adf010a040454b40f9836a18e407c8a2b10c518e631c8123036a010c1ed81211be6264c61189d6932706d407b8199132518e60da804302162b7c0428639158211a46128a96932706d402183db024237cc611809487fb274c0d18a52824304841fe92130fc50ff61ed812100960f8406f812124260f6c1fe8e9890c7111431847b5939228540d18a1c8edf055c5724511812e008a090c5110ede048401e87b51846264a142c44507be0f841428287056207d2090c407081e0cbc3b781210822104c07d87b51b1a372c27888c110c63fb24c9c9e30432287a3dac1210ede1f8c07d420d938a274c10689ca8edf042c22283df07b6103c203804721ee0cbc8d2849d09e2264c2e080f50f6a18c2288c3db07c2431420784070a220cbc195859302be079a288c1210377474407d4121881e101c079812120da06d4907832e82433e240218ba30216111422183df081e101c090832f06564694277849d0ede055c65d81ab0a223eb404b8a9682432e8c2038121153a06ec085804307c2025c01190c321d6278c50a821f143d2a768b080f715392e8e08583e1080e30c471c8043243232ec24e90c3174538e6618810b08860f7c207840706e622ec564803d065e14943b74c59824627240cb8a1498631f8c1fe804721da0ff25d3cccd033a30c23bec76501923cc20a8c1510ef9177e5348c3f0c360d8a118c2310bbd2e8e04c802297432e9c5d185671741315e1958163065119e61839183005a19e2556caef159a06645564839986e39bc41c4c2188d232ea5c9c407081e0ca25c5cc57033e356a54bc413081e0f8471c44d1972613440cf8b8a891b123454b8199033e308254bccb303223162546ca8d03322a5a5c5cb8b172532f66938151159d2dce5b981971965318e65e8d2d0322318a31fcc3704fa39fa27ac63f09e90dee1bd81c09d0f06645c14e7f986e31942244e758032002c14e4e73a522332272dce5b186939be6fd800922fd39ae706862e8e2f164c2c281ca8a87150c38b4e5b8e4a3e247bb447988e211e266cc2bb19b139263168e5b0c6511e623c8e489cd302343d7465d811a3f1c0e1442d8cba181c216862c953b21dc7c48a9c9cc711ec0ef84ed0cbe1662360c6590d81398622691ca8f8b03a41588ecd050a0a0c02a81eb0f89397e7018ebc9c6b043471a40bd8ace02f2015c1930055183e0c9860e90f70f2443d4dbf888636fa51bc1df146d1bfe02186fe9bcf379c0e048eba006070a3f0c0b90fc1051e0a388ea915f1f8c45747ab8a421eaa6f0c3c90ecd2a8e0868de08c2f148c30b49c780fa2a8a377c0430ddd07164e381c483833e740e04e1f822216942404c3ba52a30ea3e1c09b0f8516ae29985aa8f7344843dc47ab8b761eaa2a6c54d1c3d396e30487969c931e5c3b3862e839740140e54e3f9c7e0702723c08d1165094e129855e951f3e6c5474a9d824628540cc8a1c83c7078c20d41d583b6075454e4e459f3a38fe2c581c89c73018c0114e35a3563782715c9f3142a067c50e49fb93f6048c51a819513ed389e02a82929c4b19f4712811a9bc730dc387840f1bc538963f08a768e47026c08b81ca8cfb1c8c33e4e1f85f2136c73c4e1b8a6e0dd270bc16303cd05f627e808102f93786041805b0045377651481ff13d937565f681ff193d32365ae81ff16352eb6312862919ee374c3128b39033632645aac6210c4a288459349ad935a112259cc62516ad0e161c291f284c3145c1304a63986e0dc2437c86f1e6122b607487028fe31d1432b47e1816e298a391c0b90e4519f64568bac8cf71f8433d8bef04162fd233dc20924a111863f88016829727c40a5402b806200aa0bcc0750d1900ae03f802b0cfa19ec6ee86a31ae211840bc4a1787760ef4433486f81ea3fa2436c62901ee1cd2431d1170481216e01e8c2290a7197c91648478cba375241cd21306e520a6066802290070a6c79c47af8c1a435a39fc485096205242694723975a02d45a64555992e33d40cd8b5488af1e7c25e42898b0e162c2fa425389b6439205ec489060612bc8a2401788ae20e4144855510de1cfc30387e30e461ebc4018017017a21b4067825301f6205c04d8097001e0adc45f81e922463eb4518480388ae1f8c144855510de219c41c872310a6114437086b9108e20a48df81a9100628549429139102d211e144886710721c8c4238852817b115c3f1855510de219c41c86070e7e005c318886d0b5a1c341298863017a205a391c4570fc6155443788670c0e1cfc4c1809f07fa14dc2d680cf0e1a)) (q (ReplayFast.packedGroup 6 0x226c1e0889e8c4301f43be45b180fa2ea225dc08500862c2c14bcdd321f909e603e872484ef01f470e8b3c843301f43b68200842f01f45ec420180fa072487e8c65033507fe87e8184833701f4318418780fa1db207bc07d097503d603e8dc6817b01f40e1808513a1024e0498cc103462d1a049c1971d0d01f607a8201017a1f8c10c80f7012601f467d4093852e061c05e86291336323410b819b1ba901f667680f7242601f405e8c1515ee2e240ff80ef1a1a09e40a98c8900a2024c33c42198fc6061c05e886d18d1085e05e85b084031f8c07a8201043202f45fb4201817a080410b8219182603dc0cd8626842f02f49008ced24263e245648627027a054c2d6807d017a086431587d115162f942f1827684030a5c0c380bd0432085c1008bed1856373c64f41fd86023b5203ec0f70c421e8c05e8187165a085c10a81fd17122c6c5ae80c91bd218a439a807c841b00e4041820c8f471f8c05e87a3030e024439a862901ea31a23e8c0bd1ada08646084621a3a218823d1d1d10122188601e87e311761882315c0bd1ab208646044627817a086458d4621830e02f467b8c1916ad061e0c387e2835f1e8c6784187830e0a5c0d74187830e02f48c44187817a18ac3108ae3133e02f44d384491d92061c234897f0fa2104c27589a10c4e4a4c42982b88fa32d5405e87d10c550e161ae8384919f267c909812b06e6021458547d1817a3a2a313c7e315d6078431347a399ee158c67c46278c4218a407b898b0c4e2c9a239c47308d61d9c4c1476988163cd207cc0f9038d1d966d4874e8e131c243b246e38dc62dcc0d18199167d1c2605e8c688cf7315454a4279817a485c57d800b04f1189e31489f3143a068459c402180422b6469b83071a7900860108ad7061234e2010c305004118962db85bf090118762348e008adf06645f3455599aa33d40cc8c9686a30d447004545929a150e06b882e86eb00f445d4349886a17e213bc489138907164e5927f119d064e3e8895a829702b42a140bd8fc6189c31280bd029603d407b8554829703d44eb80bd0c4e1874312814b04ee19ea0a5c99f01ee1514224856f13e23cfa05ec297017a373430e8297017a03d4312814b0f463fa205ec6250c4e03d407b81c50326474490981e1027a054c1ba90690a5e19842b0857f0b2a02f410c83490ed224544ef8b6f168a2ddc5c2870916f91da60cd8ab1017632da1a4c9b71ac202ec5c040bd817a26dc58b80bb181502f64f1876914ba2c4c58c8b1513ba0d2405e476983362fac05d8a848a5f197c94943758c4a189c07a80f7038a064c14b88c10cbe0dd20c9c52f03250dd690991d1132e3b5c3b4837493c72fa40cd8b1093af0a5c6e649b795e6086454447a384ee36ba275c3db22a107160e287e286eb0dd43d141c581ee07142758ced175a376c4e644eb8c4e13ac0e28b210c4a08040c944eb8c4a187414b814b1b5d064e27589b70326068465f452f842e14ba1bac375061514be10c852e8adf08842b741c593ae071413b89f10fc618746d749d78b22470a0e2c62713ae03dc0e249d78fc612743138ddb1976275a4efcb3504322c324eec029005a2c422eac6571e4a1752120d2390481275e5d6855493a73b3459747a38f4608641008bfa93a338ac38749cf810a267c633844885070a0c6d749cd939a08640ff8cc4939b2fd41008bee8aab155410c922a93971fdc40e82ad1079271618384b1041213524dbcb45032a2e024d7cbad1ba6071a1a1c34316e1082e6f785370fcd081e1058a931532081c548420b84162b0c10e8abe8417080c1058ad2934b364c0f249938216043c0e1493fa1f2112249dcba7169924ce15b927b01d2448a48aca5d043229ba44ec04307e918e663186390332067c613489b913a0eec44d454f8a9e2a340cf8191155d126e2ca858b0935220e62e819d16f119e65738af71ab219e46b64859947227fc0cf8a548fdf38a40fd47ab86ce011485f470986122162325cc470b2a314231cc64b18c516a68c487ee8a1743f451590fe88b70eec06186850db611421fec88320b90f96124826101d248c208ec153023a16a490b42098dd61afc0499182840b082410289e5043627d2102c205040627721d4c9c9142a06744f94275813e0dca104ca2313ee08244f3420d80aa008a0b8c7ab1e1503e62858598812b05c40da920f02e203dc04a83db02e206d48368043012203e40908df30216110c2088413080e03cc10682750332048c56f808522c22a5c1b680a302020e7405f8243191e1a142fd86db08620fac38489a484eb05c4079906d01f202541ed81211be6290c52789c113da0c1c0778842841b02541ed81211be628bc4dc8f6b14660c1c42141bd82ba079a0d9c15303cd05c609083db1be603e404a844306e6213c0b883d707b6110c1b9884f02e216544a34171936627344e88349139d03e60b880f9219d05c60de86290c4e27bc10c8a58812b06cc04a81710c520f6c0908df30c4e36620fac9ef01de270a0ddc58d252506ce0b890cf012905c604a80f9964a06da04ac3db07c2431407c81bb07b604846f981b3036a05c465d809508d206641938122836703ec07cc1bb01f20f6c0908df307be0f842088413036603dc8e7827503ea048c121819b02a627344e28aeb07ca274a0ddc0f907b604846f983e110c6275c6f490ff02e3) (ReplayFast.packedGroup 6 0x135630e818a898301f43da447d80fa066c51580fa86c701f42fb409380fa024c92d42fd9972065c5bc42cf80fa335a0d9caab1961027619e844880a701f404e8053115e371c0a6c52d2525027603e82cf00a701f445780530c3602740e0887706c50276029852d0299014e03e88af0386014c27a859100fa4a4c0e1405380fa072404e807d039222bc0d989fb08fa086430c8d770792070c2bf9177098218e432f856109920784246851f03d2135407988c105fa08b4029816a8a3f22bc03e81c90386165c26481e1237605aa26ac07d039203cc0fd44c180fa0ce480586251ed911f603e814d038506ce0d9807d0a5a16540e141b380fa06cc457866108fa0da429781c288fb01f40d98661115e14bc0e042fd8422083c5ef819917a906460c88122859f30d445741b380fa22bc0d981c3038221dc3038362837b01f461e41b380fa44dc0a6d293115d017e17e841b00be131a0a1c07d042a0844623414180fa49aa03cc07d1ce631b2000c07d0001017603e8c4d1a4634a43548ad080af01f45688acb14ca13e4912405380fa005427c813d02b246ec268926908f9005603e801519a100a62c091ee802b01f400a8141159d005603e8143005234b40298bbd029a06cc5b28079146a02ec6908581071604048f78559002a46ac0de82cf00ae022402e8faf189619140038f5d20f61efc18083470636341c68c41bd80fa344463d8ca5237e1ce40fb88c719f9050603e8053177a1d7c03e80291a5a05740a0414380fa00a4696813d028305040f3405380fa05340d98b6500f231ec0148d2d016e014c05a8d21159e16040de807d005234b42c08b6518960724018814303ce058c69386ef0d1a1a640a38ed31a22088c1138cfd04f6192415c41b3829a01f40da8768828701f40148d2d027a050c0f3857b1a4d01e603e80291a5a40e4567814d09aa16040d984c1177a02d45b2807d005234b481c8acf0b0206cc2608bbd009e312c8ba8d271dd61a5433b8079027a025c04f809b01e60e14601921f06020c1c8968d18898301f4260909111ea072226ac07d029a00a46969039159e130469080bb01722d945de8dc903be01f404f80f31412300a0a6c07d005234b494981418afe34c2014c141029a00a408e87a2805301f463d87a300fa151c56784d51a42147c0a08a35017602e45b28bbd01e61c4c6018ca5005218a607787d08a8f05349078140829b01f426a8d210282151c5b2862901763344567815d029918a603e854716ca135469080b71779151e03e8141036a334226ac07d19a2050426a86290349135603e851f028232943be815d02be054c5678d2718f600dc02881d10a8e40f434f86a10cee1b4c3158d1909120c1c26a921f0fda300c5158d2e8c57484c0a0454780fa147c0a081b50d4a01fc5b2451f80fa147c5de813d0f4605042a38b65016e348403e876c8a3f01f4668807d027a18ac03e851f1979151e0f081b48a3f04f40a0814d807a43020a0c07d189619e439a8547027a05045678055029a1df40e5414d80fa04f428f814d1a4d050603e814f0282214a340c44904fe273a2a3c07d19a219e439a86810c52151a340c07d096612bc3f1454780fa1cd433c8c4b0a8e349c71b8c7b0d021a6c347811520fa085468c919918051a0603e867910da312a2a3c07d0cf2151c0e4808911362b3c39a8c4b146a122c77586970da61a0426a8301060e34c468c8d5506b21eec6de468180fa226c5678c4b1dd61a3434c807d0a8e072444d8acf0e6a19e448a8c7b020e076c340491580fa34c42f085950cc2181c51a90c90099151e03e889b159e1cd433c8c4b146a18a42a381a70d1a1a5c65286d300ea31ec71b85971a4e122c257877d03be34c448a84d50fda34bc30c90c8922b01f418083071a320d9c1eb48bb808a0fd244dc75f0cf118ae31581e690a733443f1cd271c6e31ea39ac07d0cf21cd4567875f80fa0154625875f042a0f24601803b01920a4c10681c88ddf01f462581151de23464693907d042a0c8c377473580fa19e46258cd10e6a1f8c71b8c7b0966214c24a84931a3234bc3af82151806032402483f301bd21b6703868090a701f48cf82290d011f8e03e8d210a76349c6c1848b1ac51f460e8903d0d3e19dc27e805100d60eac1e180268e6b01f462586790fa21cd40e447d180fa28d437247a380fa33422a3c07d1dd6045469385471a3119e603e86790ed3312c39ac21501e6300a33cc07d177a2d9433c873500fa072c3b485931c2d1da603e81cb0ed21db609e876c8ed301f45b2873500fa072c3b481590ed91df603e876d9b6a34c23b4c07d1896349c5b28031039631ec819869b0d1e3bc4314cc8f0c511cd605a8ace8e4b0c0483146efa0c6300a33cc07d177a2d9405b8d208933126470f46498c9234c2318cdf71d321da4707462b8b2234c2314c07d1a61100e03e82b50826104420181028a4b01f47fc450380fa24ea280c07d186911b61e4848087a311b429285270a0a148453483d10a01064603e89ff032228e2280c07d0a010f4620784ff0dde04841e84501a52621da236c5250a06149c27f852108d218a47998cbb075e140c282850108da29a403e8a0c8c533e2431485250a42140428184690a4e141418586270bbe11b40c881228c5301f429285210a02140c1858a310891189e03e8c5d1a4a064465c456d8ada))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdfc491878b105e43f430680e905623b3459f8e150112097c4488a051bf61cea1bfc24d12a621146c086d51cce02b44aa88d91e56254432f8f41105e097c448424d908a360436b8d9f0a863b62056c845015a4564126849107aa0dfc4a98e510cb2236408090a886ff02b412683d5092221148ac882f1df21b6c38386e10d0e1b5436589510c9e2414762927b014614ec1d0894906fe2362327c257105d093642280ad22b220bc5908953049a0f6c45a894c849b181c11e8933049a2412056c78b0c9e02b42484577964a024a056c845105e10ac544842511b2252405689808a5f16b431644cf84ce005a244c44b073f0a9c20f888482fb183412e856104d20b140758fa7073e197c6ba8a7923123a2c29084d70e9e12b41478983145218e46168b270912133c389852f0dd215dc35189ed02fa04042b7494b8bc23aea422c94f04b62112420c44703351c9e06780fa8a23026c28844919296096c42041d3974a129c27580e90216010c8758097036a06ac0e9843309221e146f08449167e1c9c0818625067e46ac71a90e08e4f03a43934b3f8562435a393c1011f6a20a4393822f06260c540b64b3d84ba266259cc8bf21023b120e9d0eb01d2129c0858dc50b821f0c94581d2966b35dc042812113f52cc61e48170951f00e401e81ca94bb2a7452e8309151d2aee0e5818b03850d1655d821d0689255e1018d088327064c1dd8956885b0f2421640f98a4603e2590c6591641223628990fc8fab223412d87d481df03bc07989b8965f034c4dc4b258dc616540e348398cbe3eda292c8390a4a188c0e54839907214bc31181c69647042c087805296433b743038aeb0c5a127c2da83c90aa12c6e7c980fa95eb0cdc808477d874e087c7964225845208943be47e582821f9242cc45300a51f9616787e519ed0c9e61b80f710b23814193447397062f4c05a8af483130214610818883470f4c0d1407d80fa11ca2bcc07d0af1184603e861093a301f44e8437b80fa0dea2aac07d0aa903e603e80f88cff01f433f428380fa0a0a58cc07d18b1264e03e8992840b01f410245a980fa16a2103c07d040d2a3e03e8a8e875301f41d44b1780fa38aa24dc07d0935216603e88588dc701f4371428580fa0a124d2c07d134924fe03e893e8c9701f432547ef80fa1fba105c07d04151f1603e87c48e2f01f438b472380fa1c8a589c07d1cd527ee03e89fa8d8301f4360442d80fa10b2556c07d1559153e03e854e8cbb01f432e42d180fa0b4237cc07d0df111e603e8478891b01f42464b1180fa3922586c07d1c892c2e03e8e3e95ff01f4614466980fa19a257dc07d1bd921de03e887695ef01f46f2465180fa19424fec07d13f90a6603e829884e301f41384af380fa343a0f2c07d03c91ca603e87288e5b01f439646bb80fa1aea1a2c07d06890d4e03e83528d8b01f4362453980fa14e2575c07d1fe52b9e03e8e0a8a3701f428d4ae580fa328a505c07d14151fa603e87e88ccf01f4333412780fa049a56fc07d1b652b5e03e90ca8faf01f43eb47cf80fa1f3a51bc07d146d2b5603e8db695a701f4635466b80fa19aa568c07d1c111f1e03e87c68a9301f42a446ff80fa1bfa567c07d21051ace03e86b288bf01f422f42a380fa0a8a37bc07d0ded2b3603e9112806f01f401b47b980fa1ee2565c07d24d92b1e03e8f76958701f47bc4abf80fa491a55dc07d1fed2ace03e8cc2956301f46d64aaf80fa3252553c07d1bcd1dae03e876a940f01f450341c780fa071a552c07d1e911d5e03e8756953f01f460e4a9d80fa324254cc07d1d2d196e03e865a952f01f48df44b780fa12da549c07d1b052a4603e8c3a839701f40e5463d80fa18f2546c07d22e52a2e03e8b5a951301f489b4a8580fa44820fdc07d03f529e603e90de8c9f01f432744d180fa1342537c07d2115299603e8ffa94bb01f464e4a5980fa2d0a475c07d11d51d4e03e875294ab01f47af4a5380fa3a420e0c07d0381293e03e8f7c949301f46cd488780fa221a521c07d1b851cf603e873c947b01f45984a3980fa305a51ac07d16c528ce03e8c78946301f4624462d80fa18b2517c07d16bd28a603e8d1c944f01f46654a2580fa31d2511c07d1a2918ce03e86328c5f01f43174a1d80fa2eea50ac07d1a35283603e8d22941301f466949f780fa2b424fac07d1a5127be03e8b6693db01f469949eb80fa31f24f4c07d17b5279e03e8c5093cb01f462649e380fa307a4efc07d1645277603e8c4493af01f462141c980fa07224e2c07d1525070e03e81c2937301f45f849b780fa28524d3c07d1991268603e8a30933f01f4603499b80fa2ffa4c5c07d1371260e03e8a3881f701f407d497f80fa2b1a49dc07d1a3d245603e8acc91eb01f466748c780fa3352457c07d189d226e03e8c6c90db01f4617485380fa33323f6c07d18ed1f8e03e8b608fa301f453247b580fa311a3d1c07d18011df603e8c728edb01f454f476980fa2d223afc07d15651ce603e8b8e8e6b01f457f428780fa0a1a140c07d05011c4e03e8ca88ddf01f464546a180fa2a9a34dc07d14f119e603e8b688c9301f4692463980fa34aa315c07d18fd187603e8ad48bef01f469a459780fa34022b7c07d177d151e03e8d128a5f01f472d44f580fa13d45f8451f9576066455244f58ade2fca0d1c3af19ce01f466681a31699) (ReplayFast.packedGroup 6 0x85626581d91f1200542b08347057a06ac3af88f51136214c27d86ee842700dc16881d9010605a42bc859b0386084c56d809e842705a40ec857903860b448158015099601141fa8eb50426262c3dd421391ea226c42986a910d907663af885301761da20a4c6390c3a052431541478b160c9c30e40759d3244d46eb84a50431017630e8649017215ba028c63f156100de1418227099600dc0f0921302d500de1418227091e162c00a857f099615840ef805106020174506893b006e121403a8045013e06d477a818680eb1fb454387e3016a287408086b30452467c34e87b480bb0c042b683c10756027c8a488a480a301443b6891513ee2a1c49e8f1d0dd20d3403a87d1034e1a82028c05113d61fb4519893d01761bac51e868f036a1e1c51c405180a224ec05d8a35042603cc51882150f450146028873f0dd21bac34c868f020e051c3c3805d0cd609cc3da405d817202ec2a3805d02021cd202ec485036a069c02e81d913c5151e51781b513ad123e31c861d0c56192405c80bb061201442b786790202151c0a3869f0cee487c079899e844f0a0c2b0839d0b2a16342c086390c3a18ac00a89ed00a212c4242848f03be05ac2c9893d243a1ba43898699206e051c113854713f2165a2c9c3010ca20af46fb448f802a18742b081e1091e1464325448f834a06d438987590cf10a0e2c8861d0c5616442bd89ed0b2619242b08587002a13e4934856f130602ec33c810120da020c2a389e70452123c3b180f5186e265434082828d57179c437465b8cc2193e303819a8c771d1c33045799fe215e443680f3042a26e2318c3d1187d17ce1838a268af307840dc45738ac623d22a2c9f7142a0c1c4fa45438eda28941838a328a73289c2b98ce0899f18c4265c32d0af202b2109c1e1036a28d41098a35223e084458a421384262df2248c60d164d0ea60e083a900050ece6c086d70d923cb40678352874f3a2c6ff866086a70ecc1d382c90b5a0d4a22ac2b71d8a22fc3e583e12245112e3c887472246195a21fc123147609b44d0443d813e14dc0e5442d80da02b220fc09f038d100e15b80c903ee27c46c79085154222fa1ffc2f301590fae8f880ac826706040bf813287c704341ecc0070022016c0f443a184d223aa1cbd25324190dfe6c581c086f3484c0e542bd8a5a0af2193c6790176192215ed213057a072461b8371057a07240e58c8f064d0d862968dea858310dc52042bda4260af4222851d00a50af61b5836106ce01147b48e21081e0f841ed8121162e27ec0878085043207840118f2f00da3f3a090c3db024237ca152cb2703910636222888709d5049e32f847b0c660f242dc85bb01f646247c98479031a071c0e481df024d0a861bd8a58853f16ec316427383c20692115ca5d03af0cb4056417d888e18ba0b9ce55015905c679980ac81d70f2432d40bf8786132a056c171015a10b407540ad817e05cc4c684cf015905ce05680bf04561e540b8c84502e6212c056817104ce26420b8c0ad02e605f449c80bf131e1edc0b8828b130e360437086b922fa23ba0bec1d7017e05cc4c782a1017e05cc0be82b503ae263a0bec60d017e05cc0be884b002e252c423884882fb02b405f817304e605f44c74273884a47a405f8263131905d607d8091012e026c0ba824d814607a205fc0ad048e02fc056824d11960a7c47f82b5101a394413942a1952e184c2018b26853f211405680bf053e0a843f58916854302b405f824d0ac22034160827384ce2462126c173109605cc05680bf04a2246a05fc0ad02e602fc12d884a83db183443a81ed140a1d3c12642598dc21ae42f940bf908a158476280a3078a09643038795117e212429d91911fa61b842898687033602fc2d6809101f6033c831870d22aa42044214259908a02b46bc86db0e0e3b14051817501220f142b086070f2a03ec45f80cf0a7615ac289819b0b5a418c386826722aa42044c24173815a05cc12d87f8849b1cec87e417382e602b41bf824d02fa005a126c0ad06fe05cc07585e1108a0a94147824d1b0239841d08295107d09360b980ad06fe2114152860d0a7e158415386350daa399c753880d0426096415880e9167e09346a387d9140a394a0ebc17d015905ce05681730516234c40f80ad108a0a9c0eb8937078a09346bc853f0daa1b6c73387070c7615ac2ff85130335075e056843b09221dec07581711cca24d4653839e82e702b442280eb02e61dec40f842b11a60a9c1528f39126e112c0b8893482e702b442280eb0c0a0a844a082bd0d6a1adc3558e671cf611541ff8f3907d610fc226827302e6075c42283c511d9075e1ce853b0cbe151c29c810106f223a41cb849082e70e7405682a10c0a03ac0b9901303ae124429c865f061614dc04f8ec281d703ac05642a5854e396443f83ff087a3ce2126c5ad049a21141bf82a5019e1c341d0c8490b76210a152c37f049a21141e280ad01f6212404885bb1086112c3f5890f05360a94051887910190dfe12d80ac849b0974056c24d129a20bc05685bb074102b61bf8845105e10ac4a8914d0db61c1c36a8e6722b202b44aa88d91e5614fc491888d0ad50e86131895286ff1e2c126894d02e2254c131882e849b211420f844b07c6360436b8d9f049a16b42a283d8849b09344a98845089602b44aa837f12463a2c32f8951173e)) (q (ReplayFast.packedGroup 6 0x3d60f0815d00de1bc4384829d220e2cd43118190801b00340798e7525260784223860d1c1a0df40c9822102ba09dc30c861f01e900360068e751c06078494984ef1f8222ec1068a7c84430a3c013420983c205740af832c81ab48e406a41a1885e1a241f44151a4f21984677414992c2150447041419cde06b203bc0770342049c0a0865f02a20f242da85b9013e462423c866715ca16746c48e630a920f3a03bc1a1024e03cc0a883c90b72197c2dd81410342049c0d381b508f2135c2da866700a642f43178445029202b40ef80770ca2083c1088be28343050432f8151032a067e5898092832b374c58980f4828305040a8861f08f6197c2dd80fb16362bfc6fd81bc828305441e4852109ae16e43cf85b50f2e14b423d865f1f12114c0a081e11afe16343138ec71e5202b41fe8e79078224020a8c65f0c6611ec0a88f89051205020a8c65f0c660a2432f863308f605443f2418f9f1205467378ac68293026c04b83c90f220fe209bc15118662ae208ec3070a7103de09b822d10dd021e5558199010d03be19680ad1716021c0cf867a810f1d246a6408395de0c146a9406b86120c0c57081991551008601081d680af3684056404d8cc216ec87e404199ba0c1c6724037886a1c043bb402780824a4c0208027006e0782016c0870709009e0138041005a15ec9494027808200b401384cb0b024a4a016c041009a009c02b84cb005a114c6478b1280af01040f0815b027a0a0c949402d805a015c035402d805a010400a81950e26323c00a81950082009c38984cb00bb1644949402d80822794016805d2526164407a405d804e0104265839d0c964a4a016c02713ba2714026804100ae00b42658a3106d212bc0f08631027a127c45780f313d2178c8ea402d805a020c3da402d805a02e439c8e3703c204f407980ee809b01ac026804100ae01742ca80f680bb013402b8041004e132c2c880f680af009c02b8040809b009c020804d00d6015e2c68587099501360209293004e017426580410b02165400a8057009a05242c98a290c7219e44f6820912790176676804080af0474020404d809a1be433f8027008207840af8056809b01344c5800280af06ec265404d8fa2009c02080150c3a013464784ca809b01040d089c50b22057c46a4027831e017401392130391009e0c7804103c204f402e801500d6158461b803701ee16542bf849b009a06840138056809b277c05d89c4806f04f40a98036804f19e42c885950afe009c51a87e30612084c05692270099084e05c80bb0e69031654380c51439063e020818f03ff0af494941db810a26520c7d213008a0fd4587805d0a9e134405c848d0082017464780f4828f38340e44105856642ac07d810515ad042645c80fa820f03141e18a1c81df27a44f186291471017602e806a818b02e405a87e280d74a4c020405d80ba01042c6814680bb1284020836b00ba18c42c68587181901763aa836b0942010417b82f3062218c42c58fc100b901060ff806b00820dac25086310eaa0bac21983db07923e240a085830af2162430d86231b2e35dc3c64079865e02b2020c041099601ac24b8079000201ac0ff89b70bbd01e60358583059d0106035807904e607fc035886d06d20f4461f849f118e031414e8041044226e2062c06b03fe26dc0048213059d020e1b484970b0a18c203cc06b1f1207fa035c1ff01060a8c4db807900d645844e7835d0f7501e60ff82a3136e01e43b782d103b602b4513801511ea12143af80430106227484883471412041c8c18001031e12bc36185e1242901ae37781090ebe0b44513802d057e07fc15189b700f21dbc0ed80ad11ea010c4c985b1009e020403583472306000435e8663018a02640c78e191b4101ae37785b101021d7c027810905a207fc15189b700f21dbc70180f3064e01ac09e835080d707fc3af804f05a2289c01682a3136e01e43b781db01de01aa193c75f144e00b415f88f50ce619d433186bf165e1f6a168d213054501e616882a3064e484c47a889b002a1d7c51385151532040403c4327864e0a8a168c51d03fd0a8e05e81fe810707fc168808305462c5c1a642a383fe409c151434d8e1e070a193d02703fd0a8e90984ca83ff0b3c0ec832703fe26dc30d835a83ff0c9c15181c7011214940ff432785460c9c0e38ac10a16072a193c2a306fe26dc251832714d230fa193c1d904e716241674227879a02b2109c3690c36441a083c5731411009e08382130b12165401380f3044e2e941ae8217162e1eea113c2130b2a009c0838589038602144e882130b2a15f42c48027020e15843af88f5002a089c4f585191471089e0e18085002a21b477586970cde1b4c39f8a9106020c1c37e91b11429009e08382130b2a009c1b383cd015a076e3af85f311e9009e08382130b1200542be85950ac2458401383010ebe226c47a86ef1412121490e4027815a37dc1e785430a8a0ddc27c875f004e074437741078426162400a857d0b2a158411382a311361d7c47a8a09020e076c08089a6820f13e42428665020d089e10985890b2a089c056875f0b2a16241b1830706f2289a113c01506c612142b0830106f2226c25884d30dd61afc3af86f72306289a10cc08b0ece2dc210ac69d0395084e01b84cb05a2076402280830426042c10a8df71d323dcc21991ab1e41) (ReplayFast.packedGroup 6 0x10cc04c819b0ece10cc0214099807216ec14c85f8810f3a646fb84330952042c01c81b7036a021c09384b70b7611d414c80ef0bf1021e02584a91bb200e40db81df010e17f432d8632810f00e40da80fa810b176420d406d81162dc2035c14317ba083c4cd405180d600fc0368dd7094a014487e808388d6282a036c06b00a2400401f8085010617f42528ef507da1c6c18a806d1d96004c0fd8de91c5218343e2406d8072025c03683c9004616ec1ed803901c619b43df808719261fa4886851a810f0f2401c8619010e198491c8da70bb21f3c8d0408783be166c0e19181224d020e0358051033643f4043887d01063842043c0f3010b01ac0288085033643f43048a0a810b17f407d4083802609da035d20b062a00fc01c90770a4e01441e4806b0b761894460843307b61e12035c4331d020f6c035807390de1ca47c1406b879200e40354051a00200e408584a91d3237dc219831500a2149c02e88c100d71de40748e0e80bb16ec43d4051918601446fb8315007e405474c81210216400401c805d0bfa1a742dd806d00d618340e98511234219b2035c5bb0072042c3178d770a2206ac219810b03a61efc33691a121ae2a5c02690a50b35017646180511d3203cc1fd4051838e37dc74c843309520484085900100721a7403680fb0bfa1ddc0cd81830ece21ec021c785118100e600180390106000c01c80bd000600e402e806b0336076c87e8043151e0144909829d114e397c7198e2f132e3e4c4e6406b90b6010a028c03900d6066c028921880d700e400189ae80a3010c01c800301e601744c98051052e2a3c04c87910c121864547899300d601cc00981f7139901ae0368e2f132e20a202ec05d010a000c01c89d103120176028800300d61864043805100d6186400180430072070c07a8609052e01749098a8f00e6292473a81f681eb014403586190c1200e400181c3052e004c0fb808781e62732035c039000601ac0e1405d8072000c0e1805d0c0e01ae4d7819a80bb1984028c003007218bc306805115ee09e2028c19f0073010c1ba80030752114c021803906ea014a01cc04300720a74001805d06ea010e02180030fca0144021806b0006021c07a885908a618c42508497045646e454b866081eb010c00181c3162e1244043c0430006021c305861b1575021e028804300d6000c10b8e2d010e014c24b8630810f0144021806b0006188c716805310ee441c58e8045045646e433091df117e1bfa028c04300060ea40e540438006021c028811d010e010c30d80f4823b071c28588ce81eb2bfc07d4051810e01ac001805109463ffc61f8b1914d101460438003038e0144044814680a3021c021806b00063894028849d0952129c8dc865a80a3021c0018e2500d60f5c0d182f30982071c6d18051010e000c712806b00860f5c085866101de484c8dc408783123e246e980030aaa009c10f80f309e9010e0218087010a37ec2d44087808601ac00180871ffe18bc0c28994810f010c0018525221e18b404489948087000c563804315f501ae00180f5010e01ac317860b0c1a062c13c406b810e03d400180bd01ea021c0a682970006009c28f865f031e127425486f5023a129c2aa84a9093a009c056832d00d60e74146828f043e24ac4978eef1251063e65d8086829b021c07a84ba810f03d404341478006072c0a381c681eb009c147814d0a5a000c3f285830b1203d40c784531539063e1fe8193065a3dcc17540f5800614b40a680270fca16242c186230a520d140208503009203d4173414d800605340cc8589031d0666909800300810616044910e829b160c08585210a52000c56489a909b6120458885a51565044e555830306122aa2020c32d015a044c0a68041156d053618183091569044e19680ad19ca2ae41828cde81df1d5c33084dd0ecd021e00180838396071c2858dcc80d710cc6d8405d90ee35dc30d850080070174035808300060a84949408380d6017400181e12526057401385770b16163417e406b9c1a01ac737806b00ba000c949849b0b1a01d6441864880d70174001862f00d6126c949406b88fa0176035808500ba01d41b4808280eb01ac02e9293057a30dc5fe405d80d6021403a85a90de2009c001829d22c201140c2805d01dd020e64785a880eb01ac0428dfa80d707840c28003029a044c246806b0106057403a80ad1bee021a089c14d03c2061400181130c4e162c949411387a23614001811302ba01d42518a95015a37dc318858b032b357c1838d50829b07840c2805302be05740a68f89015a014c00180832426021e0438026830b06ec0c2929283230d9c6eb41858b2a065431940839962356c0cc893a80d71b8c836848c8007020c00180ad07860f040f0839d10ce14b415e836d186e01ac0294083800602b41db83c106160ff403b899904ce1c42035c15f02ba009c0358aad01060c140cc8cae828f142c0c2400380060e740a3814d00a607840c8851d080e103c62b419183fe000a0a3c003073a051c0a6c1ff0411051e001839d029a298c0294075a0da484c196400da4f21982001c39d03c24a4c277800d01f603d40ae806f00ea2e4c0018147054901d694985fd00ea08041ed80038b16000c0de40f5873a009c196804900ea3dcc1478192801b4a4c0f084ef073a03cc00680f5065a35ec02283db00e9))) (q (q (ReplayFast.packedGroup 6 0x1a2c783842112510da61ad836311fa174c0c485fb0bf216b41ad801d0cbe16ec14f8a171dda24a21b1c24b00390936048809b012e0934487435d8072027a1adc01d0686098c497435187b6065413983ff08360d240ed85d6869b0f1429f8fd31cba144c2ff862e86930a2402880ac868b1a7471d83f68687096c00e4337807e0a3a199c18b08350cc62c881e6865f132407784ed0782401c7d5801685cb08b471941859b6a0c2200ec01d002e061403b882a830b097440e401d830a208400e8823066e0a7c2268f710daa1b2c80887f4803b0a7c0c2882107720b944128f550daa399c40e82471012113439587f5003a0cbc1cf882c865f03a401c8ec508aa22fc051809b20fe0e2c2a98ed101f60f7c171804913650b960c28821053e11347b886d51cce207412388090fea007436d8707030a208414f83b916722dc4169882d067e47dc7b1882b0992017200ec81d0bfe181c416853f0039061640e833306720b9414f8247077e202401c82bf013e09d416380e9066203ec41283ef07b60b7c0c242e586660cbc2b0827706720ffc1ca881d048e202417281890ba60d0c141828906de03bc8fd434384ee0ffc19c83950e5608ac3b88eab0f950b9633082e486670cbc4168823103a0a7c21d87f4866300e404f829f0e4e1c2a197c81d048e2024196c039017a2e9437d823e800b0014357432b85c616fc3194329894a0a5a193c077002d0c9604f802e86470b5c00b432184e60ffc144431f83be005a14fc29f104d0c7632c86070c590a7e12d892a82eb0ffc1cc40f1807205d201bc3db006d035e0c483ff0159005e00b825b063a25e443380f1125a005c1258817116e174c18f896b01ae360436886d50db216b4733868b04be22544718f5b080a3a5414f431f863a005c1258817116e174c074886712f238cc75184bd058e033c471814b12c62fe41ff431d863a25ac23a88b6863b219c00b860704c61b444bb85ad0cb218b214fc18901de17e2078c8b701e2005c433860d05ba0a7c745895d12d616b450b8eec81e303c418e80e905621e8433080390f5e06040f68460863b205c125801681e30c7407888b6863b196445b431b87fe0e52099c27b02650b5616a8a4e80bb10d402e431980720e9a0a7c14f20a505960b2872c862b33fc1674313807216aa084c2bf02110c462e98348861700e43344191808a0642184c03908790c1e26a81aa80fb00e403e420b8072082a182c0391c350c0e5868b0a860300e46ff42fd807237f217bc03913f90bd601c8af285e70afc1b842e980722f82173c03917490b9601c8b2a85c700e439d429580720a5216ec03919e50b6e15f862e85b300e460d42d78072109216ac039138d0b4e01c8ae685a300e429342bf807214da15ec03908f50a9601c853285470c041ea42a1860210e214cc30105c50a5e18082e8851f0c0417240ad866202b2144c32901590a0e19580ac84f30b6c0564277878e02b2139c3cb0159099e18e80ac84630c7c056422d85a602b2115c2d70159088618c80ac843f0c540564217862202b2106c4ef015901be03780ac84131384056420189b202b20ffc2d9015907de16a80ac83c30b7405641db89c602b20e9c4e9015906ee26e80ac835b139405641a3864602b20cfc31b0159066619280ac832b10cc056418f85ee02b20c5c2f50159062621b80ac830b2c8c3d8418380720a620abc0390ccd053601c84f315d5051e00a81c90ac6057c48a412f832a2bb208ecc85029e2512072c0e5227903d620790e881df13c405640eba1123a0a066c3a51f5102f601c85370c9d028601c86c081332db456e8bc2810f021c53380b714f5021e05c80bb160101b65e08b6b016a2b62021c0390ece1cec0cd401b80a2042c6fb801b00861a74277815709c200e474c85b7095216ec6f087e900da06ac18980870866048420d80991aee17f405080bd247207ca05ec23b1181028674c8df708660c4c090841b0096042c3238231019a008c080908e81332b0c71e90d6810f12a46f081211aee012c085879080db3a640218df700361a74254810b007213846f085b70e76021c09081c71b761f746de404380360284043804b095237dc74c810b00a200e434e88bd09de13843f487670336149c0df8e250c76012c34e8df709523a6408584e10ece0fec2198121064222ac0638db90045006e0438e990952042c028803900361fa40218633159e06fc0d68e991bee0bd421981210096042c34e816d0986023a021cdf709523a64085803900361fa417a804b0866021c09080510bfa1a740b684c3021601b200dc10b09523a646fb84330132021c0288039003617f434e816d00860cc407d81d30665010e028808700361a7474c85fd021612a40258df702420c44021810b086601b601c80fb012e1efa021c16d0866130c31284190c3202641a1804324a604bc11a882880870d0c26184190072191432380430fae1754414404381d6016c8d68fca8037042c2548e99009637dc2198099010e014400d804303361d9c261816d1bb1010e08580390a4e11ec31d401b80a2012c74c8df70952021c1fd81210086186c00d8039037e10cc0858e23066216ac17b80c900462dc40458e2480373a6402583fb021637dc1888e0f018e006c02c806d0045006e74c8df70622383c01c81ad037e11ec025810b0036424c3c840438216) (ReplayFast.packedGroup 6 0x110c19d817d10822e943a785ed0bce0124392818b238a106a008c0110072027c03084a7024200f41ac804b00a6067c1168ba5010e1122029c03d002200e40d1403d8072027c10582bf174a09d40088053007a0f2402f83f10bda0a8403f405f810a018400882bf00722e9404f820b008e09d419d83391e761f9c09084a707920a8c443858f0afa1e4405b897d0eee017c2ee88c0816f0f24312846d1be2168c17f841a810b00e404f820b057e004413a8053007a0f2403fc22700fd018601c809f0022014c01e82bf07920c2403082750416165403fc33905460cec221850f15962a9407f866100fe179c199874e80c30044252835905ce0fcc3928049033e018430c8a0f01bd018604382da8023014c15f86330022061414a83070d3a0bd2008c2bf0c660b642228295108202f41e4807d00a600e417382750092018404286610b2a163c54580431b7a004490488c1026205b2042c2bf108200e413a82d90c160f2403e8773010a0b7c02e408585b200e404f8445052a014c58d8dbc80c30b9c15f8841007209d4024863305b202f41e4822700fe08b410b81f70cb647140c18dde80a70afc01c805300c2021405c8841025602dc08c829704e902de15f80530172210401c80b68173014c01c80b9223e2e9205cc053094e02140308039022e0a5c04f809d857e00e40e381df02820dca042c039010a02e40428435057e00e405e86330cc2165420f408580a60afc01c8085017a0b643198e7d0c160d9c254869d038e077c0af887b0cc1021615f85bb00c200e404f830b038e165454683f30319018603082e5061606541168e7d00a605cc88f82bf07b600e41e48619013e02743bb81c7031e10b40af807880c3089c15f80610312021405e86610c6502160308189044e014c01e83c9094e25f43b382db00fe0f2402984a712fa00e439e80851749018601e8ac3044e0b9c0308085857e2abc11f88c080c30b9c029804704ee089c09f84a7010e0b6c15f83c90cc202141738053008e09dc113813f094e447c04382db0cc2179c15f87570072062c0304087879218243b385c103161744043413f80a60afc01c83c900fa02f416c86331082198405080b78d3a09d2050c04700720f2408c80430306062c043d1c51bbd02163a7855b22ed018620f8153205a131a01ec03d00720afc05b403d810e089c13b80610b4a00e401e8407081601fc0c481950b823714029817b1b7a0b0c13d8f36807b00e404f8085007201842d2803d00a605ec0438227057e072c1b9833b027e032c0508e290466079c037816b0412126209fc2bf010a0dcc19d8443007a014c0308087044e09dc01c83c9027e10540c5874f0cc2143c221827b22ae3cda09fc41b24723e045d240a18792032c38a8e28810b00f402980610c32021c01c822b094a0d6422490ad026627c201ec35d027e0d740908061094e021c11382770b4a0f241ac833b067a12040c580850142179c2f5855b00f2131c02f803d046d02163308dc5010a3f6c1fb87151f0104fe09080610c321122090c2bf088604841b94087857e00e409f860d010d04fe0308039027e068e3928ba4827f0afc01c813f031b09d40a0c339054504fe16d80610072165409f84431516063209fc2db0afa16542c7888700c2169415f80390792027c5d283091e761bec7c08dc5094e447c3bb915b0f6502e61f88ba4816f0b74043c1e51749018615f806080ff0624113866080c326941734033834e06d4029402b873a005c1e183b1077a0f1405c8087005602dc01985650ace01845bd8e1716a101860ba807f03ce2d3c4e4849700c21e0c479407f827a01fc5a781a302c22d2c0db8b1e80ff04f494981590352058c5998b41096640ba019c0b713de2d4c0f3815d041e2ca2015c39d002e02e404383bd00562c1c5d981e72526057409e8163172a2f342b4848b17a2183c0d48ba08057005c05c80870aca159c0158bd317962ec40b183308057005c2b3839d078602e404383bd0056079c5d789d9092e01845cc803915fa068c5d58033027e2e340a08b9d09fa01fc0e88df8827f04fc683402b827a00ac5d781a302c22eac5c681b78072341a015c13d002e4a4c0ac815d0352058c5d08b91160600ac5cd40b9802e0e7410980bb017219f445492930aca2c140db820f15f1021e00b837706f2159404380b70fc229ac94981b7041e297a043c0170ace15941de8a7714b62a0453f81e7252606a40db815b027a021c5388a7300570744015437994da02dc54143778fa202dc34d408794c202dc53a406d810e01b21b5c6a707a606241ff87be8367075c01083c306d606ca1bac3c3134107c61e1812e80b30afc1e940138026016487081f0835f06bc2cc801686df1d441dd874c86db0edc1e0895a86d70a6c136836995ae00721b1c26d00390d6e815839286872cec2cd8016861f0a0400e429f9b7a071a00ec01d04b6007414f825f111d0a7e187803906b60d8c1a18925174a0a7c11f8930853f0d6c00b834311a200e41878925174a033c04f801d053e35e436d87070db20f1429f814b0ad6249c28983391d8609d44a18276847f3b14201823e86c700741b1825b11f90d6e03b835a861f007412d835b06d2132407783b7003a01a4217835b053e114436c86c70d163c1c18782c912510da61ad801d06d201a41db829f08a21b5c36c8d9f0d8e)) (q (ReplayFast.packedGroup 6 0x15fc2c88ef30726110c05d8dbd1bc621d40ef80c91c86037c02481d706da0f041db889f04ca214205dc5910b2a0c0c86b8653023600740eb828b06d902560188df11f26040c059802701e64a4c0f3813d017611244d683e1012a26c44dd80df009226f408a86950d86041c80e90d706c6048a083c9bd002e27041b98e410d4e0f0c4df40bb802e009c005803102060ce41c78387006a007486b88750352032472180df078603ac024875703ad00d600b8e430053285c1e2828b12b5009e0188df11f26002c0798103006a262c4bf80bb0166009c224823d071e0e1c4fb8a870052005c50b85650d760f1400a8e3711e240740ea40299be23e4c0144027804e111c08385950afe164462f839309960ffc024828e820f111c4c5801703ce03e430d8147039227dc0af838b07220dc426740f98c1a36f205dc03501e607644c580311be23e4c08180b3070e1124306898b004e00746de8ad522d609c201ac0311be23e4c00580f3020600d40ec89b701660e1c224860d1b7a186c0e34075807a0f4a01ac0311be23e4c1e4800b01e6040c01a80b300ea02ec35980f908120e3417c83ff00d2041c26585f900920ca2083ce370662139c12187410e8a071207cc02701f2132c2c8833101de17c400b8375083503e602480df07c2106c0c482c1051e14d476140bb820603cc00580311be200d403a8f93016616546da838900221a9c0c480ef00f217f42fc4075804e0f2420584150b9e17a42e885cd0ba6179c6b9813b00ea36d40b580938232060a03ac6b3015a0894034880b24fe206a01ac0311be23e4c00581030052198401e860703ce02cc01a838720f611242089278806b0f24460845524fa01242654029804e0f242ca859103be132c059869d0092317c3e585fd0c41002e00080f9020603cc03a80090016011c01d809324ca0124083844513fe275414289c3148a21d40ce80bb092a42b45268a21044606a4014894714ae00d43b18a511c6e280a083c10300ea0024005803b01f2024c024803102120bf477080390302005c13f88b30de6041c316849912fa17bc6df8f80821301d4004800b0f5e024a083c1f103ad024e08480010126041c37d862c821300742228e1d020e36f45034107803a36f406ec0dd194103e603a804901e6082a049c01d13e2024a03ac10301e600c403a80f905ba007207cc26901f2260c083867904d20d1c50387130df645ac36285f70382072408889e681f309a41a380f916da0424655819704de340c37d916b1a9207040e48c530223124c298811f0c1d042651f8107811236f207cc26901f202247c380931b7903e6135826d1f0e327a05ec111021e2a1400e8a07017a0376136826b193d02f6088810f150a00746508a0680eb00c403a80de812728b41358a3e810b005c50b83c50f7901d604280bd020601d4058803101e6007c1f080c9050200740499209062a00e40ef815d1c2e05640e4823b14d223042fa81890ec9024e01c809302320a940e4409385020074503807d1f22024c0af815b039208ec53488c10a961dca049c281003a00e40ef801701261a9c1c58387071201e422481890ece39e4460409394de0f0c0eb4085817a040c03a80f3218203e43e583e101ba021404940f981e60434085830d150a07240f3801d0b1a2a7c07c8587023903e63a5836f1485037605e80f3154e079c0938260817b040c03a80af01620a4c1f080c901733b846de40b78ee6082415084b880fb336c1358cc680eb040c8d5803781be00c6079810307b6036c06e83c90f9600dc008807d07a60ebc5bc80b918ba01d401880f91aca33ac6a1801703ce04f405b80bc81f3448c2ad86131b1e1434537801c817b14ec3e08a43116102de3248483058635c46b2868d0d4605dc65c80b712ad02e61d783d319d602e4949811903cd02e61e98dd90036057c0ae808703ad01f6008803701b6040c1e480dd0f960f6c079807d07e60fbc05c8465012600bc05e869d0ca6083407c8107041a094c0b6859f098a280410b910b0901041e38d821f03c6167a05ec3c90f96294c05b81c103be49c41f240b9895212840e48a53016f02247238dbc812726a437281bc80fb03cc06e8037057a01f2043c921025e0edc243407d8206021c1ed807d01120bf46de408787b60214295807f010e39f42de8260810f10d413040858dca06f4251809280ff077c08c81ca80fb071c04981c903be376201bc07d0cb200da03ec07d0cc200f43038b39118101f606d8103079203743e583db01e600e400882bd00fa01840e3407d811236f4306893e80bf0af40e34037820603cc59884350792037401e8e330b76006c02f8183005e12f401b818b0431017e88e82d303920134286404b80ca0f0c083806d04d62edc05a8b58806706cc265401180220d7401e807700660afc1798841021225f2019c011057e0f24025807d052a0b64021860b1bd63ee4254803311d5012e008803900960d740d18304809700f401c83c900be076c106876705b6164404f804a80bf00f403b803900be01860ef826080bf00f416b8011057e00e41a185a100be317c2af405f807a004415f8839045a3c9a029c28b0039012e00882bf042a0c12019c039006500f601c82bf0022027c1b88841060a00f408484a5061625f419d8e1f0cc22a9419688c0807b004415f80390792027c1b883050212) (ReplayFast.packedGroup 6 0x7240f3800d00f2008404e86a6801b0f2424b800d09fe12d42b8846d0c463a12006c00d0bd6137c1894035801603a43a987030052007200fc00b01d200d400f87530039007e01a80f3003e00dc181800b04d222b40144037803e00dc005840d00820d146d881de8083011c8e240298052281a01ec0fd0015007e00580fd006e00441e9800b01ce105c206801f0076385c9048348803f004407983d3075e005c01a800b01d2105c206801f007a01241418e770ea600740258e42807b03cc01a800b0832105c209840d0792023a00fc06d018a39a4721801f003900de07980350022002c0738417081a0704023803707a603f40e08e2500e248240b08348806f017c01ac00b01ce3ebc0798011011a002c07380e9018e106420b8413081a11240e78035006600dc01e8099007206940d481df026a01042bd87170caa014c4ce81450faa222c15788a28083105c206804100a717f44374041810e01e201ec03b00e200e40ef40378066043c1d783d30c92350c5bc8d09179209ac05a801d15da00ec3df929302fd00ce08782cf221e331c66d803b04d600cc3df40358016104c008808d0892186401b800b01d2039c20c840d006a00ec0389209041a17e44604035806e00d400580c701d2104c008808d0892073c0798417081a00f449085890b1e01e400d81ca807b03cc33e8e25040d00de01a800b08260044046844901e6039c1d783d30cfa186455b803b00e200dc30d81ca806f10642068fff02c217e432d403580160044209808d089200d406380e9039e18644374035881a011c0d29213145639f48e24033803a00e40bf4031813209ac5dc8b5d016a2b12014c0dd061d007e13688a08017002c014801e8017040c013805500764824860800b01e6083407781d302c605841048661061a07040e582bf0ece022428283dd089500a6081802700aa00ec86080f302aa05640e081cb01120a4c86380c91dc1007e081802700aa00ec90490c1006203cc00f815d00520254057827300a500a6018801f004e040c01d90c102ba0154904800b1cda0f84014803500660ffc8d54035802e102c0c4866102a200f4303912280670a240088e98805300ec1108199021600641f087bf00ea0e1c01c84490c82046433086190305007e081802700aa00ec860800b01e6059c01983c9003e01641f091ab070e1124014861b0391007e0818027007643040b380f3001601540198041058e007c013803b006d007e00f80348083040c079800b004e00ec02a90c102ce00cc904803100820f2403b8e6d006a01848d540778792040c013803b00ca03cc051839d01821a1436d8059004e00ec00580310032007c06a80770022117203bc901106d010608180f30016009c01d80552182059c0198017241201940518f0f00ee0104110819900b200641f080c901aa106c35588c080b3389c3e58059039101060138065020600ec8608167014603cc00580550066005c7878077008204f494980351c4e1f2c011807b06be0ebc6568d37144632046a5826d096207341148128806b040c01380550076482400580f301920f8400c91ab07fe00d414481c9031229a4330803d0c360a9422540338b2a00ca020c103004e015401d92092182019400580f3014608c401980171e1e009c03b810301e600ec02a9209006201848d58e270081018601d80af00c21f2a03bd1ed0f3609443ba40618462087c1f080c9006a010617481c8806b03e443a80a080670c0c0ef80890526378c8d5402183ae0084265826d04d6044c64d4029888a022407c402780c200a401380311be23e4c00580f3020600cc05981cb038200d43118a1f043a27ca01ad0c70a0a0f2407c838d10ea08f422480c92246429c1c380eb0cc20a943cf841b0be20102019c0311f2645ac43180b902060254431803122d6011c079800b004e00a403081c705022a9c00e803d0c360e342248387006600d2030c029004e00c4079810300ee018400e40779dc245ac17b40619f2609a41468ad510c60af414f4053857a0bdc0e3859b22d63b842ae4029805201dc01c80608053079c949805300623e4c1e4800b01e600f4014844501f2183430386090c36182c30c81e50cc207243b980471d32054c08c824110f61e7c0c4836b00d207140104029807a040c04a81e7001600c41c68029070e0e2c35384491ed2283c20880df0cae012433080ef00f100a604a8103071a00f40f39293002e014c1e4800b005206a40cd85fd014221d40c08f8103da198489c927d03ae0f0c52340a18a1e0d6a014c09502060e3401e81e72526005c029802700623e4c1e4800b01e61ebc00e8029087e448c224833f006607240f2804702be3a640a981190896075c69f8241014100ce013803d0f5e0074014800b0062429c01940298052005a019c6230f5e007401e8017079210fc8918033016e169c2ea841b0cc217c40c4802100d20aec4e540b78a963a14330403385a21ebc17180b703ae00cc0108e79014301a40e24095806237c47c9924280a7009c0188f93001603cc04a844500a6079c07c860d003a02ec00886a70c0e182430c861b0cc207240c480a08177004401a4053812a111c0188df11f26040c0598027001603cc2ca857f06c20e4c1ff80bb060645ac08d828100a60db205dc44501f102560188df11f26040c0598027001603cc1c680950b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x46243dd85950cb9004e0188007004e0034139822d04f207fc1ed801f0026072401d808d0266387422440138062001c013800d033e012c04b800d04e60f24003827903fe0f6c10b819f0b4a1efc11782350bba274c3dc80130165009e43783f303f500260048007001a08b413c83db003e099c10b8231033e00c40b5816f0d9e069c0ef83d3004e00a42388da31b4a016c55187050276038c0228dde8053025c003800d04f207fc1ed8217033e25c2013c00d000e08b4118803104ce05bc0ef83d30d9e05ac004809704f20f6c10b819f004e0e1c02d8aa308921ddc071866d1bbe08d45004027801a001c11682310062099c0b781df07a61b3c0b58009012e067c10b81ff04f20f6c6d1879103d21efc26280f304721d1c1cb4009806200340cf8231042e099c00f800703fe09e411683db039607240ef83d302d600b407d80090bfa002c32d8e1314a5002607d8da30bfa21ea003c01f0052003413382310062009c2b0800708d2129400490fd11d616042ca8c611ad22bc428c8d6a804b040401e4009806200341188029003e009c00384a50012040400587088013061c2338561039601fc2c08595009e11cc004813901ee0f8a004c009166e2e1c58481dd025900262d79019190d001e0068273044e158400f802904ce08c401881911bae072c0038009004a16040ef85950166017c0278ef10d2e1b4c810803f0916134c2578d6e807f1214269893d095a04e4643402780ea003413b8027007d013e5cb8a9b016a2cb2013c027001a099c118803108de078402c83e114a2270c4ff87cb00c2276c079804f03ea053a02cc027001a0784252846f08d608c400f8267042e067c018805900c63014762927700da00640fc8a5280db1efc32681e880c700c4006819f0462085c133801f004e12940f0805908de1f341cd8c6901e60724287827b14a50166237846b07161f2c05781af0f7e079c0228c691ae6294a022c16b047208d4005866c804f003413b801f042e067c018803f094a0784013923901d2377c0cd4027804e00be0398708804f0f8485680df0409007e006836500b2007c01382730942085c0cf83db04f229a4311861b16e23a041e4834100161efc3cf8da6803f007c1b28027a14e0bac07d401f801a016425082170462067c1ed8279003e06a40dc8027201200bc55f80fb079211b43bb87910f7e130c031402f89fe46b2013c01f03720034118802701f500b6086803b0f95007e006827900b20d94250802904ce085c118819f0062007c0d8802d070e01140178aa301b62dc430f8e80805f32646788abd187231c467c81791dd500b604b81b107b603cc6d18e81157e187c1e4846d16e200b40178c99157a2ed46388cf901021a92017c3db005d007e0068365046200c4887801f15a901661b282bd07a50156312819a808b3eb483d8575038500fe7c8819101f500be26187be805300341338231006200a4018800d0462099c09b4029827a079c2ca8614803f44145eb400d803e01b40068029005e01642528300805f00c40e58bd7094207f2014c00d003e00c4014805908d214ac4754029801a01b400f803103960dec25085230b1200bc01f918f221d0036036801f0b1a00340228029094a1c9402c80fa808b00c40298055039100a6006801f0b2a01c405e85810b1a01b4490803107b600a40e48045005e00246de404588d20b848c787cc8053007c006801d0b2a01c401887ab00b200a423590db0e11003600f859500e202f40368921006201dc0228059094a18843e5800c80ef01c40058bd680e3007c2c085950b1a01b4490803100e2110c1a080771b7a072402c84a5030d01de00f85950b1a00c403b81c901f609ec3928a5280ef007c03689210b1a16042ca8071088e0d5c1a08383070e077c01887ab00a60164143846708d612947188fe5201a31a4031877680e300c40388a6500b101c60e480fb0202012439280f5005e09f4041406d803e00c41b28ad30b2a027c07d87250c6501864ea89c3016a276a02fcb7f179e02d45784059808a0c9202ac28f0532002481d4053808a027c147404b81e63a02023c05501650106046827d159900ee06d80fa804f03f40808026806f09cc00b4035856a0072019c2b3003900c6008801a80431eec00e401f80221a9a005c001003a002c07380e9018e00e4770860d1f021f1c0238164801b284c2c087cc8003002c07e8269001a007c00580e9082e00dc0108001009500861348e57006500060058413082e039c00f800d01e609a401b8035004203a4063803b0aba3ba457181e70012073c0d2813d000248241188031008209ac5b68c531a8a1d7469d404193ce28a43088d0680632d746208d0b0eba3412000c031000100ee134801f0016105c2098041001900d60878035221e012c2c08040806f007c00584170826008400680f30832103401d804b0b2a00da025c50f072900de006801f0016105c2098037008336746de4037801610342098419001a00dc774403b821e072c02387bf14261f346dd857d006f190c30c8661059a17e201ac03b241209cc5094021801600340798020806701f416740218a0a463c07480c70832105c209840d1cfe4a740d481cf0c3600ca006c021001a0072010c00b01d21d4a006c269006a007c00580e90832105c20683c90e0603cc80487910092011c01d83030382) (ReplayFast.packedGroup 6 0x51e6d5800c828b14f400641418022448a09fd28d001904ee8fb800c82731f2400640b9802202e209bc95900190286050800c813f027c006409d813a0032047c08f001904ce220800c826313340064123a2f6003208fc423001901fe008807e822f19c4006410b80223e8a07cc01120fd03de753800c81eb3d8c00640f19e560032073cf710019036e0088eb480b3016400640d9a04a0032069cd790019034629f800c819b00444af40cb80222142063c011109d02f600888548177004439b40b78022203a057c011120d02ae008895a814f00443c7409987460032045c3b90019021e1de800c810b0044426407b8ad6003202fc0111061010e0088856805b00b4006403f80221fea017c01111b500ae006800b01e1006e006895900be3c3a00ac039001a004400a83c5077a256c48e825110a10056008800d002a176c1e1839d08fe0ffc3038b2100560adc7728f250aa6006c1a480af1c9a044a015c2b7001a004430383c308fe0ffc04285db073a3c9400d834903a615441ef80e90835006e0088407081a448a00bc03f001900560068011078a0f0c1de839d08fe02141ff80170692005401685eb01de17a40dd81ad00860f7c05b841b001a032c1ce80e701fa1444063802a802b00444ad8015167a29542da81bb02ad005e0068011077a0f144ad83c303122cf200acacf0c5a117c0b8400d864e022c00a801b0b5a1b44008801b005e0f2404c8017073a0db40c9819507fe01ec2db800d069101de0728510802f022c00a8ef90daa399c0438017064600bc4bd808b00ee09844608323005e25ec01c80990792006c07c88e50c4a3d6c07b401780220c8c017897b0f521e9400d8099002a022c77c86d90d8e0f2421584010b96171c2e4825f1222225c0748077002e03e4034862509ee034204cc02f002a098c4b6408b864e00bc4b9808784c6005202ac8c904aa222201bc64901322dd2006c123001a120200dc055064e230400880f500720c7c0cd860b01060e8400d860901b611b401b85ff064600bc2ee813101f2021c04588e112b625d436e896081170044017819301ea020c1938323002a3be436a86cb0116239c4bd80bb12ce22d4177896f032a39f2045c011002a00bc0c98ef90daa399c78a8076810f0a6c1224077805e005403b88e4806f03d40cd860b0c12020c1938323007200bc00a803700aa036c236826301f223944b9897b00ef052c4b24055864e098201bc0f50106066c304803a805f096c00ac327002a20ec01b811f064e005441d874301ea00e4099804f100a10ec244885d10ca098446080f701f2015200ac011023e005420e825d10620eec7f086d51cce04cc31a802f02163c52017c011023e005420e825d10620eec7f086d50d961cc409980f50072102c19387f7019a20cc13088c1010e0c7c3918061005e1f2a00ac01100720c9c099811f002a01dc418883b089a0eec21484590daa1b2c04585bf0b6e098446087f7019a1c64419802701f202f2045c011023e01dc418844d064e20ec1dd81330c6a045c38c87f680ef0974008801507b603d401c8327118203a401b808300ee008401380610b7e022c6df80bc806f004408f832710aa114437086b902660a2c46b4015864e04cc08f801504ba21942448804802b004409b86d90dce1b5c6cf86d51cce1b2c193843101ea00e41e48133023e20c4399872f106a20ec1dd82cb0b66171476c8a111d720f9c2f285170422036406980e9058e005401b8f19106618dc1c08e71014e180c30080ab05e104de00883270862374408f4013883612f4009412b831210b40c7812b000e02b2099c133064620f2099c323064e09744384121849a01ca08fc32710d2097441b40bb80220c9c3c04037824200dc1ff8123001a01ec05d91c90901017e0518060803b004400e804500be3e0408f412f80221d8200fc01f212504b61078c5c818b03141098376825703bc0c780788083158417d401d8082007200bc351002d02de2b080b68253158435341278ac20f4a042c561010900ae2b0802a8247076c00b41218642005a08fc287003901362b0804d00390416082801c823b0d4c00e411b8766007208bc3190039044e2b0865a8223345c00e410f8ac2141a085c269139504262b084be820f158416140f98a9a005a072c0e5003903de00b8617003903d615e801681d715842ac40e3858a007206fc2690a3503761348ade81b7005c1348a3681ab2b4400e40c78ac2142205ec7b9003902ee2eb80168173498400e40af8ac2392a050c5611809027e2b08df4813b15843b5409984d2463a04ac2692055023e2b08756811b47a400e4089952e0072043ceb30039020e87e801c8103462400e407f9e12007203ec789003901ee78f801680ef3f1400e4075950a0072039d0ff003901c61348ee880db0b5400e40639d3e0072030cecd0039017e440801c80b709a437d40598ac23b3a027c60d0039012e0f7801c808b184c00e403f8ac2155a01ed0d7003900ee13481f2805f07ac00e402d8ac21982014c2690571009e158801c803f05fc00e401387c2037c07d400f952634fc1368cb31962158c65a400d8402005a004c7470fe1001e0048007001a0f6c00f8217033e00c400981e7039609241e4800f0836174c1304013801a09cc003822d04f20f6c00f8217033e00c40138013005e0fcc3f791a10032)) (q (ReplayFast.packedGroup 6 0x25ec3d3883b005635f2011c023001a0f2401588c0806300d4044800b036203ea015c02f010e004403b4023805e021c006800512ea1eb4016844d24661b6441e802300560f6c0ca8abf04ae244c0748fd50656055a015c02f000a25d441e8087116a25ba011c02f0d8e001403480ed023e25ba006c023106e0034486825712e5008e017802308a21b543658163001a23243fb825711c9008e0068909049620ca006c005001a20cc4b38793018a2582006c02f0132008c15b8ec524f600e43038011001603541b4811100e604140238059001a06ac0b44023805e00144ba84510daa1b2c0b188e6803704a4021401380a6004a002c02f0036001441b84510daa399c07887f6803f0a942dc819a803700bc07180050fee20dc226808b0246202c03b877f1065005e0a38cea8027012407d4005805e021c00980690252390c01780050c6a021c0098129002e006c16483c902be288c00f88e101a2353c01180d901e201da011c02f002604a400b815f00360b240438a230e3a0844773401f8efa00ba00dc017000a004c03489690036237a00bc02f0c6a021c009812900d2005c00f813f0045007e00b863501b1005e01783db000a03a4009812900d2021c31a801f004602846d2801708ee0be425a8457005a02fc4b9801b11c9008e6b28ae9005a0144719401f805e004c034842f010e03444708fe10db21b1c34580ed1e0e2392002c02f002610bc0028903089a04dc4d188c8800b004c094803900d200140178087027a3f9403f4005805e007c009812900d2021c31a8023005a00140288e42800b00bc0098129010e38cc015844f02360b243cc879d11c224345118bc5014a02a40708291000a0682015c013085e25a446f81591215008e017808715da3f940288d5100b631740ae8cea803f004c034805e8027004c00f8023014e019c3a5802b1111008e02a802f010e10ac7f086db0e0e1b54733863501a203dc09b807b0a260204041804d0b5a3bb4485401f8026224c00f82551219007e01786350026051c47080d10046224c033879b010e01dc00f82ad026225ca011c02f010e049c06c8ce8803f00bc2e9818901d2034404383ff00ee0fac6ef84bd01e2110c4da8a1b02961c7c50c86850e0e030c1a7807a802700bc01c80130c6a007c016808700660ffc0118007083a06540188fe10daa399c0258635005a00cc3d388e501ee04dc03b89108097059c45a88de8063007c47b40238c6a007c016803309922954104802300621e6c47080f701e201dc4864031805e18d4016808708563f8436c86db0dce1c1c07a875b11ca1d9c2e2852f0bc9008e01780870e3e1c843838e7b01ea3be44704007815a001c03c401f805e004c043818901de00e400f80570e3e1c840ad80d70d9a39ec1768ef912c2052476d401f805e007c14d80ef0312004c04386350072015c0eb815b01ae00c42078109029e2ba48fe8a0d1aba316c14886911dd5007e0778013001600e402b812b01f6035c03080970165004e0178635085a0194009805f00c203fc01c813d010e00a400c812701b200cc09f8a0d149600b45e38291017206243568cb51f9a118c6414019885a018401480e300a200e4037804b01e6007c01188c107fe0624077803900320f8406487bf1b46152c04e404b87fe10b4030802901c603fc028803901f614443e183e10096368c46080ef07d602762e8879f05c61d3c08c84aa80c300e40058d87017603ea02fc02f010e03f4080805f0d061a1473386db1df2243407b88e0802700bc01c842d00ca021c053879b11c2004c0518025018203ec34185111cce03c40724013805e019405388e101a203a4028803900de021c31a810300c20a6c30280f10dba1c7c4b086850e0e0ffc061807b01220d3c009802d19c635445228d5702ba06647ea809c802706242e98012814f00bc0748087089a10ac7f086d50dc2399c343801b00be0a6c080802702663c548fe8fbb11ba239429d85c307fe06244c4405f805e021c18b4033805e021c31a8127027e03646b2402f8066017c055842b017a033405380af02b200ba053c033017a0334055805f014e00bc015c137004e00aa05ec0330156017c05380bd018b0adc01540bd8066054402f40bb8792144205bc63d181d025693f8806809301240b040578252015a042c15d028d016e3248115043a1a4c10d82031ace1ac46078d0900b60a4203fc147156d01d666c885280af049c00383ff00ad010e1ff812680832bac0a685130a7601ea01fc0750072002c09040018002093407d4033848e096c065825b016e096c00a803f0066004630380e924f63b1415b8141012a004421f4033807e02ec01c801500c600cc03f80bd018e055443980cf024100fe05d8043008200fc21d808500ef00e40308025016201dc0394041808600e400a9193017a01040638e331d460144003802501e60a2c06240419b021b5473380f1007d0036020800c801f003c0064011802241e40064167869a0032094c011025200320b2c0110539049e0068011024d058e57a800c82c30044147415f80220cda0adc011069101460088050809b0134006414982920032089c1130019043e087800c817f02fc006410982120032083c107001903ae075800c82b30d2c00641558022329a0a9cd91001903b6076800c82a3004447d414f916200320a5c01113c1) (ReplayFast.packedGroup 5 0x43c01689ab00750026017800d0202001c0a38039034e06e40008087088e0cfc06d803d001e00dc10481d3011e0f24004400d800e003401c809a801b000418d8341000e0594006833f088e110c0ba83c914261e44009809f003e1e7c1f54013805e021c6758c0f036a18f2006c0f3000f00bc043800716f233ac3248013179202d40068aec800f0004003801302e9001e00083ff00260c6c22180fb001603fc003809e8027009407d40018006096c009802f000600e41e4808700420a2c011844d084e200c0004023800620048be86b51cce03c4435802b24e5008600183db079201dc010833f24e600bc001804f05a6021c226803f006a092412388c10fe6206c197805c8027000c1e4801310c21ffc00b8077048e204a00bc02f0006113412c80e680270f24009802f0006113c01c80870236231414d8000802700bc00182c900720f24043801314460a2c03b8900801b0214096400783120fac2f4815a800b0a2c001c01700060014006800712e900360178017028e000c043800d000a001c41e80d300461b6403481290d8e1a2c7218f0702ba25bc0a18f2c800f00bc0438017000e00345908aaf0cb21e5409381a901be29ba00bc02f000e003400b8edd1642181c557865909fe03ac289810b0dda00a40458127149a01c45374029805e238408b8960802f00144ba802f000a005c22680230dbe1b64363868b107a00bc045800d000a04a403488531e0e1df44b74023800a0034077802312de16ec41e83111199008e017808b000a1eb47aa86d71b3e00a42d680228053003407781890072001c6e085f90126037200ec12901de015a00bc01d002e001415b889904be20f200ec00d000a00e472887ad12ea002c07d801b805e022c226824c802f00bc00d801d076a022c00686591642049c00b401b800e003400d8029006619646384033801a412476e401b803604341ec813480370034728801a803b00144738899024a244a00dc007000a239c0148913055231ba003c007001a02340028974800f00bc00d80070116003432c8b21063a00740938a4c803700cc0038045001a0b4403980630cb22c8418e810b1c5201b2003c02f0096022c0028043001a0124835896f1eaa1b5c364804703121eb401980390a26113415282d100e602441aa801b066a01f40dd800700ca116a025c02f008600cc01c808b00e606fc0354049808600cc02482eb00e50126751800c808f010c0198039008e04bc04d80fa808f00bc22686df0dae1b24021800d000a41ac08e896e80870014005802711f100ce017808b001a00140418aaf0b5a16ec4b78f550dae367c011cf8f107900360068023000a))) (q (q (ReplayFast.packedGroup 3 0x1c01383c9002601da002c0050045001e01c83c900220a6c00580fb00362004003886a804f00e400880d9024e0f2400a80270016350407d801b0289009e00880d9024e0054013802b004e00440a28013801a0014009402b800a2832008c03901d2005430383ad00221e5493d82b71c9e05040158031020e13ac08940298cb20102001c0950005009612380028043058c017401f8276000a009c1390005003e1278002801b1134017400984b6000a003c2a70005000600380f3005e000c0068101010e01d40178039000e06d404380b7001a001c000800902e2040407e803901620f2428887c307c203e4303804f0c12) (ReplayFast.packedGroup 2 0x1c00680e70daa399c00a800b0006201c007813305561f4c3fe803f0002040409480190039002e01c800d01ce1b8434386d50d960054007812300421f7c42f80010252007403280190146054a003c005004a20543f98819001a039c36a8e67003e206c00b800d002a00d401f40058792001c0138077000a)) (q (ReplayFast.packedGroup 1 0x1c1e48015001a039c36a86db0d96399c383800b00061fcc40d802101e203d4408803f09920004080805702520064124400b802a00a2001c039000a) (ReplayFast.packedGroup 0 0x12001448f8039000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26894 : (runProg 6 (evenMask 217) (s26894,get4 s26894 0) p26894).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h28 h64 h78 h79 h80 h87 h90 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u76 := (R u80 (R u79 (R u78 Z804 78) 79) 80)
  have u96 := (R u80 (R u79 (R u78 Z806 78) 79) 80)
  have u112 := (R u80 (R u79 (R u78 Z807 78) 79) 80)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s26894 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4974 u76 76) u87 87) u112 112),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 (R u26 Z1311 26) 28),Z6350,(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨(R u43 Z2222 43),Z7260,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u1 Z206 1),(R Z5322 u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1513 u77 77),Z6744,(R Z1513 u77 77),(R Z1513 u77 77)⟩,⟨(R u113 Z2521 113),Z7546,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3380⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z5658 u112 112),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1837,Z6893,Z1837,Z1837⟩,⟨(R u113 Z2712 113),(R Z7704 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3823⟩,⟨⟨Z1077,Z5792,Z1077,Z1077⟩,⟨Z2021,Z7032,Z2021,Z2021⟩,Z2876,Z4532⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5004 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1327 26),(R (R Z6490 u24 24) u64 64),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u43 Z2244 43),Z7417,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u126 Z3191 126)⟩,⟨⟨(R Z296 u72 72),Z5393,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1576,Z6800,Z1576,Z1576⟩,⟨(R u113 Z2554 113),Z7599,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3506⟩,⟨⟨(R Z933 u90 90),(R Z5701 u112 112),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1877,Z6935,Z1877,Z1877⟩,⟨(R u126 Z2762 126),Z7783,(R u126 Z2762 126),(R u126 Z2762 126)⟩,Z3885⟩,⟨⟨Z1114,(R Z5844 u112 112),Z1114,Z1114⟩,⟨Z2051,Z7101,Z2051,Z2051⟩,Z2892,(R Z4574 u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5022 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1410 u92 92),Z6630,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2309 45),(R Z7443 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3238⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z5473,(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6833,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2614 113),(R Z7629 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3635⟩,⟨⟨Z992,(R Z5733 u112 112),Z992,Z992⟩,⟨(R u109 Z1931 109),Z6966,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2797,Z7805,Z2797,Z2797⟩,(R Z4108 u76 76)⟩,⟨⟨Z1142,Z6014,Z1142,Z1142⟩,⟨(R u8 Z2067 8),Z7146,(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R Z2996 u90 90),Z4648⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5042 u76 76) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u28 (R u26 Z1428 26) 28),Z6718,(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u49 Z2491 49),(R Z7482 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5546 u87 87) u96 96) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1777,Z6865,Z1777,Z1777⟩,⟨Z2664,(R Z7669 u24 24),Z2664,Z2664⟩,Z3764⟩,⟨⟨Z1031,(R (R Z5769 u96 96) u112 112),Z1031,Z1031⟩,⟨Z1976,Z7003,Z1976,Z1976⟩,⟨Z2840,Z7838,Z2840,Z2840⟩,(R Z4392 u87 87)⟩,⟨⟨(R (R (R Z1248 u72 72) u87 87) u96 96),Z6182,(R (R (R Z1248 u72 72) u87 87) u96 96),(R (R (R Z1248 u72 72) u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7200,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3052,(R (R Z4952 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4991 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u26 Z1315 26),Z6414,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2228 107),(R Z7277 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R u65 Z232 65),(R (R Z5330 u87 87) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1519,Z6760,Z1519,Z1519⟩,⟨(R u49 Z2525 49),(R Z7566 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3433⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5665 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1856,(R Z6900 u64 64),Z1856,Z1856⟩,⟨(R u113 Z2719 113),(R Z7722 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3830⟩,⟨⟨(R Z1091 u87 87),(R Z5807 u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2029,(R Z7036 u64 64),Z2029,Z2029⟩,Z2880,Z4552⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5008 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z1365 28),Z6518,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u43 Z2248 43),Z7421,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u8 Z306 8),(R Z5423 u87 87),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1583,Z6811,Z1583,Z1583⟩,⟨(R u113 Z2558 113),(R Z7604 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3525⟩,⟨⟨Z958,(R Z5711 u96 96),Z958,Z958⟩,⟨Z1884,Z6943,Z1884,Z1884⟩,⟨(R u126 Z2771 126),Z7788,(R u126 Z2771 126),(R u126 Z2771 126)⟩,(R Z4074 u76 76)⟩,⟨⟨Z1125,(R Z5863 u112 112),Z1125,Z1125⟩,⟨Z2055,(R Z7109 u24 24),Z2055,Z2055⟩,(R u113 Z2937 113),(R Z4579 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5026 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 (R u26 Z1415 26) 28),Z6658,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),Z7456,(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u111 111)⟩,Z3246⟩,⟨⟨(R u65 Z440 65),(R (R Z5522 u87 87) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1742,Z6849,Z1742,Z1742⟩,⟨Z2628,(R Z7652 u24 24),Z2628,Z2628⟩,Z3672⟩,⟨⟨Z999,(R Z5753 u96 96),Z999,Z999⟩,⟨Z1955,(R Z6973 u24 24),Z1955,Z1955⟩,⟨Z2816,(R Z7817 u64 64),Z2816,Z2816⟩,(R Z4260 u87 87)⟩,⟨⟨Z1146,(R Z6054 u24 24),Z1146,Z1146⟩,⟨Z2078,(R Z7162 u64 64),Z2078,Z2078⟩,(R u43 Z3016 43),Z4692⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (R Z5048 u76 76) u112 112),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1466,Z6725,Z1466,Z1466⟩,⟨(R u113 Z2507 113),(R Z7488 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3321⟩,⟨⟨(R u107 (R u79 Z557 79) 107),(R Z5551 u87 87),(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1781,Z6871,Z1781,Z1781⟩,⟨Z2670,(R Z7675 u24 24),Z2670,Z2670⟩,Z3793⟩,⟨⟨Z1038,(R (R Z5774 u96 96) u112 112),Z1038,Z1038⟩,⟨Z1985,(R Z7008 u64 64),Z1985,Z1985⟩,⟨Z2852,(R Z7845 u64 64),Z2852,Z2852⟩,(R Z4412 u87 87)⟩,⟨⟨(R (R Z1253 u72 72) u96 96),Z6206,(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2177,Z7220,Z2177,Z2177⟩,Z3083,(R Z4960 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4995 u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 (R u26 Z1319 26) 28),Z6434,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u107 Z2233 107),(R Z7286 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3145 109)⟩,⟨⟨Z247,(R Z5373 u96 96),Z247,Z247⟩,⟨(R (R Z1543 u14 14) u62 62),Z6782,(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u49 Z2530 49),(R Z7572 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3491⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5669 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1864,Z6910,Z1864,Z1864⟩,⟨Z2731,Z7772,Z2731,Z2731⟩,Z3861⟩,⟨⟨Z1100,Z5815,Z1100,Z1100⟩,⟨Z2041,Z7077,Z2041,Z2041⟩,Z2884,(R Z4560 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5013 u76 76) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1399,Z6578,Z1399,Z1399⟩,⟨(R u43 Z2252 43),(R Z7428 u24 24),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u126 (R Z3209 u110 110) 126)⟩,⟨⟨(R u79 Z344 79),(R Z5464 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u79 Z1610 79),Z6816,(R u79 Z1610 79),(R u79 Z1610 79)⟩,⟨(R u49 Z2579 49),Z7618,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3602⟩,⟨⟨Z971,(R Z5716 u96 96),Z971,Z971⟩,⟨Z1888,Z6950,Z1888,Z1888⟩,⟨Z2776,(R Z7793 u64 64),Z2776,Z2776⟩,(R (R Z4082 u76 76) u96 96)⟩,⟨⟨Z1131,Z5970,Z1131,Z1131⟩,⟨(R u8 Z2059 8),(R Z7114 u24 24),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2960,Z4592⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5031 u76 76) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z1419 28),(R Z6686 u64 64),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7460 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3260 u111 111)⟩,⟨⟨Z463,(R (R Z5532 u87 87) u96 96),Z463,Z463⟩,⟨Z1756,Z6853,Z1756,Z1756⟩,⟨Z2650,(R Z7656 u24 24),Z2650,Z2650⟩,Z3708⟩,⟨⟨(R u28 Z1009 28),(R Z5757 u96 96),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1965,(R Z6978 u24 24),Z1965,Z1965⟩,⟨Z2827,(R Z7822 u64 64),Z2827,Z2827⟩,(R Z4294 u112 112)⟩,⟨⟨Z1161,Z6086,Z1161,Z1161⟩,⟨(R Z2098 u72 72),Z7167,(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u107 Z3033 107),(R Z4937 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z5055 u76 76),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1477,Z6733,Z1477,Z1477⟩,⟨(R u113 Z2511 113),(R (R Z7511 u24 24) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3337⟩,⟨⟨(R Z587 u16 16),(R (R Z5561 u87 87) u112 112),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u43 Z1801 43),(R Z6877 u64 64),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2674,(R (R Z7681 u24 24) u64 64),Z2674,Z2674⟩,Z3800⟩,⟨⟨Z1042,(R (R Z5779 u96 96) u112 112),Z1042,Z1042⟩,⟨(R Z1993 u110 110),(R Z7021 u64 64),(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z2867,(R Z4476 u96 96)⟩,⟨⟨(R Z1301 u90 90),Z6298,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2197,(R Z7229 u24 24),Z2197,Z2197⟩,Z3095,(R Z4965 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4999 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 (R u26 Z1323 26) 28),(R Z6466 u24 24),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u107 Z2240 107),(R Z7410 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 Z3185 126)⟩,⟨⟨(R u78 Z282 78),(R Z5381 u96 96),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z6791,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨(R u113 Z2550 113),(R (R Z7577 u24 24) u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3498⟩,⟨⟨Z922,Z5677,Z922,Z922⟩,⟨Z1870,Z6914,Z1870,Z1870⟩,⟨(R Z2756 u62 62),Z7778,(R Z2756 u62 62),(R Z2756 u62 62)⟩,Z3880⟩,⟨⟨Z1104,(R Z5829 u112 112),Z1104,Z1104⟩,⟨(R Z2047 u111 111),(R Z7083 u24 24),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2888,(R (R Z4569 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5017 u76 76) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1404,(R Z6598 u64 64),Z1404,Z1404⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z7433 u24 24) u64 64),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u8 Z360 8),(R (R Z5468 u96 96) u112 112),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z6824 u24 24),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u113 Z2604 113),(R Z7622 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3619⟩,⟨⟨(R Z985 u87 87),Z5724,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u109 Z1918 109),(R Z6959 u24 24),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2783,Z7798,Z2783,Z2783⟩,(R Z4096 u76 76)⟩,⟨⟨Z1137,Z5994,Z1137,Z1137⟩,⟨Z2063,(R Z7127 u64 64),Z2063,Z2063⟩,(R u126 Z2983 126),Z4620⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5037 u76 76) u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u28 (R u26 Z1424 26) 28),(R Z6710 u64 64),(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R Z2457 u16 16),Z7475,(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u26 Z479 26),(R (R Z5542 u87 87) u96 96),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1771,Z6857,Z1771,Z1771⟩,⟨Z2660,(R Z7661 u24 24),Z2660,Z2660⟩,Z3760⟩,⟨⟨Z1021,(R Z5762 u96 96),Z1021,Z1021⟩,⟨Z1970,Z6986,Z1970,Z1970⟩,⟨(R Z2836 u87 87),(R Z7832 u64 64),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(R Z4380 u87 87)⟩,⟨⟨Z1165,(R Z6122 u24 24),Z1165,Z1165⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7191,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3042 107),(R Z4943 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R Z5317 u96 96),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨Z1499,Z6739,Z1499,Z1499⟩,⟨(R u113 Z2515 113),Z7534,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3359⟩,⟨⟨(R u78 Z714 78),(R (R Z5578 u87 87) u112 112),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u107 Z1827 107),Z6886,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),(R (R Z7686 u24 24) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3816⟩,⟨⟨Z1065,(R Z5785 u96 96),Z1065,Z1065⟩,⟨Z2006,(R Z7026 u64 64),Z2006,Z2006⟩,Z2872,(R Z4516 u96 96)⟩,⟨⟨Z1306,Z6326,Z1306,Z1306⟩,⟨(R Z2204 u110 110),Z7239,(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R Z3102 u92 92),(R (R Z4970 u76 76) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4975 u76 76) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u26 Z1312 26),(R Z6398 u64 64),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2223 43),Z7261,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u65 Z221 65),Z5323,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1515 u77 77),Z6745,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2522,Z7554,Z2522,Z2522⟩,Z3392⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),Z5662,(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1849,Z6896,Z1849,Z1849⟩,⟨(R u113 Z2713 113),(R Z7711 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3825⟩,⟨⟨Z1078,Z5795,Z1078,Z1078⟩,⟨Z2023,(R Z7033 u64 64),Z2023,Z2023⟩,Z2877,(R Z4536 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5005 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1360,Z6498,Z1360,Z1360⟩,⟨(R u43 Z2245 43),Z7418,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u126 Z3195 126)⟩,⟨⟨Z300,Z5396,Z300,Z300⟩,⟨Z1577,(R Z6805 u64 64),Z1577,Z1577⟩,⟨(R u113 Z2555 113),Z7600,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3517⟩,⟨⟨(R Z934 u90 90),(R Z5708 u96 96),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1879,Z6937,Z1879,Z1879⟩,⟨Z2764,Z7784,Z2764,Z2764⟩,(R Z4062 u76 76)⟩,⟨⟨Z1115,(R Z5846 u112 112),Z1115,Z1115⟩,⟨Z2052,Z7102,Z2052,Z2052⟩,(R u113 Z2921 113),(R Z4576 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5023 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1411 u92 92),Z6638,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2322 109),Z7453,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3239⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),Z5484,(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6837,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),(R Z7634 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3639⟩,⟨⟨Z993,(R Z5743 u112 112),Z993,Z993⟩,⟨(R u109 Z1936 109),Z6967,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2807,(R Z7807 u64 64),Z2807,Z2807⟩,(R Z4110 u76 76)⟩,⟨⟨Z1143,(R Z6026 u64 64),Z1143,Z1143⟩,⟨(R u8 Z2068 8),(R Z7151 u64 64),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2999,(R Z4676 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z5043 u76 76),Z139,Z139⟩,⟨(R u28 (R u26 Z1429 26) 28),(R Z6719 u24 24),(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u49 Z2495 49),Z7483,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3317⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R (R Z5547 u87 87) u96 96),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1778,(R Z6868 u64 64),Z1778,Z1778⟩,⟨Z2666,(R (R Z7672 u24 24) u64 64),Z2666,Z2666⟩,Z3767⟩,⟨⟨Z1034,(R Z5770 u96 96),Z1034,Z1034⟩,⟨Z1979,Z7004,Z1979,Z1979⟩,⟨Z2841,(R Z7839 u64 64),Z2841,Z2841⟩,(R Z4400 u87 87)⟩,⟨⟨(R (R Z1250 u72 72) u87 87),(R Z6186 u24 24),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2155,(R Z7201 u64 64),Z2155,Z2155⟩,(R u28 Z3067 28),(R Z4954 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4992 u76 76) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u26 Z1316 26),Z6422,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2229 107),Z7279,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R u65 Z233 65),(R Z5332 u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u26 Z1520 26),(R Z6763 u64 64),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u49 Z2526 49),(R Z7569 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5666 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1859,Z6902,Z1859,Z1859⟩,⟨(R u113 Z2720 113),(R Z7729 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3831⟩,⟨⟨Z1093,(R Z5810 u112 112),Z1093,Z1093⟩,⟨Z2032,Z7069,Z2032,Z2032⟩,Z2881,(R Z4554 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5009 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1371,Z6526,Z1371,Z1371⟩,⟨(R u43 Z2249 43),(R Z7422 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u126 (R Z3205 u110 110) 126)⟩,⟨⟨(R u8 Z307 8),(R Z5444 u96 96),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1585,Z6812,Z1585,Z1585⟩,⟨Z2574,(R Z7611 u64 64),Z2574,Z2574⟩,Z3589⟩,⟨⟨Z959,(R (R Z5712 u96 96) u112 112),Z959,Z959⟩,⟨Z1885,Z6944,Z1885,Z1885⟩,⟨Z2773,(R Z7790 u64 64),Z2773,Z2773⟩,(R Z4078 u76 76)⟩,⟨⟨Z1127,(R Z5867 u112 112),Z1127,Z1127⟩,⟨(R u8 Z2056 8),(R Z7111 u24 24),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2942,(R Z4580 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5028 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 (R u26 Z1416 26) 28),Z6662,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u45 Z2330 45),Z7457,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3252⟩,⟨⟨(R u65 Z446 65),(R Z5523 u87 87),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1748,Z6850,Z1748,Z1748⟩,⟨Z2645,(R Z7653 u24 24),Z2645,Z2645⟩,Z3680⟩,⟨⟨(R u28 Z1003 28),(R Z5754 u96 96),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1956,(R Z6975 u24 24),Z1956,Z1956⟩,⟨Z2818,Z7818,Z2818,Z2818⟩,(R Z4274 u96 96)⟩,⟨⟨Z1147,Z6058,Z1147,Z1147⟩,⟨Z2081,Z7163,Z2081,Z2081⟩,(R u43 Z3018 43),(R Z4696 u112 112)⟩⟩,⟨⟨⟨Z165,(R (R Z5050 u76 76) u112 112),Z165,Z165⟩,⟨Z1467,Z6727,Z1467,Z1467⟩,⟨(R u113 Z2508 113),Z7492,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3322⟩,⟨⟨(R u107 Z558 107),(R (R Z5554 u87 87) u112 112),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1782,Z6872,Z1782,Z1782⟩,⟨Z2671,(R (R Z7677 u24 24) u64 64),Z2671,Z2671⟩,Z3794⟩,⟨⟨(R Z1039 u92 92),(R Z5775 u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1988,Z7010,Z1988,Z1988⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z7847 u64 64),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,(R Z4420 u87 87)⟩,⟨⟨Z1292,Z6214,Z1292,Z1292⟩,⟨Z2178,Z7221,Z2178,Z2178⟩,Z3089,(R (R Z4961 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4996 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 (R u26 Z1320 26) 28),Z6442,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u107 Z2234 107),(R Z7289 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u8 Z263 8),(R (R Z5377 u96 96) u112 112),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u78 Z1553 78),Z6784,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u49 Z2531 49),(R Z7573 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3493⟩,⟨⟨Z883,(R Z5671 u96 96),Z883,Z883⟩,⟨Z1866,Z6911,Z1866,Z1866⟩,⟨Z2734,(R Z7775 u64 64),Z2734,Z2734⟩,Z3866⟩,⟨⟨Z1101,(R Z5818 u112 112),Z1101,Z1101⟩,⟨(R Z2043 u111 111),Z7078,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2885,(R Z4562 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5014 u76 76) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1400,Z6582,Z1400,Z1400⟩,⟨(R u107 Z2270 107),(R Z7429 u24 24),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z5465 u96 96),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1611,(R Z6820 u24 24),Z1611,Z1611⟩,⟨(R u49 Z2588 49),Z7619,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3613⟩,⟨⟨Z982,Z5717,Z982,Z982⟩,⟨Z1889,Z6954,Z1889,Z1889⟩,⟨(R u126 Z2778 126),(R Z7795 u64 64),(R u126 Z2778 126),(R u126 Z2778 126)⟩,(R (R Z4083 u76 76) u96 96)⟩,⟨⟨Z1132,Z5978,Z1132,Z1132⟩,⟨Z2060,(R Z7115 u24 24),Z2060,Z2060⟩,(R u26 Z2962 26),Z4596⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5032 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u28 Z1420 28),Z6694,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7467 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u26 Z469 26),(R Z5533 u87 87),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1768,Z6854,Z1768,Z1768⟩,⟨Z2651,(R Z7657 u24 24),Z2651,Z2651⟩,Z3756⟩,⟨⟨Z1016,(R Z5758 u96 96),Z1016,Z1016⟩,⟨Z1966,(R Z6979 u24 24),Z1966,Z1966⟩,⟨Z2830,Z7823,Z2830,Z2830⟩,(R Z4330 u96 96)⟩,⟨⟨Z1162,Z6094,Z1162,Z1162⟩,⟨(R (R Z2099 u72 72) u112 112),(R Z7169 u64 64),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,(R u107 Z3035 107),(R (R Z4938 u76 76) u87 87)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z5313 u87 87),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1490,Z6734,Z1490,Z1490⟩,⟨(R u113 Z2512 113),Z7513,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3351⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z5567 u87 87) u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u107 Z1815 107),Z6879,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2676,(R Z7682 u24 24),Z2676,Z2676⟩,Z3810⟩,⟨⟨Z1044,(R (R Z5780 u96 96) u112 112),Z1044,Z1044⟩,⟨(R Z1994 u110 110),Z7023,(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z2868,Z4492⟩,⟨⟨(R Z1302 u90 90),(R Z6302 u24 24),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2201,(R Z7234 u24 24),Z2201,Z2201⟩,Z3099,(R (R Z4967 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5001 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u26 Z1324 26),(R Z6470 u24 24),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z7411 u24 24),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u126 Z3186 126)⟩,⟨⟨(R u78 Z290 78),Z5382,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1572,(R Z6792 u64 64),Z1572,Z1572⟩,⟨(R u113 Z2551 113),Z7583,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3500⟩,⟨⟨(R Z930 u90 90),Z5679,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1874,(R Z6916 u64 64),Z1874,Z1874⟩,⟨Z2757,Z7779,Z2757,Z2757⟩,Z3881⟩,⟨⟨Z1105,(R Z5831 u112 112),Z1105,Z1105⟩,⟨(R Z2048 u111 111),Z7090,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2889,(R (R Z4570 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5018 u76 76) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1407 u92 92),Z6606,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2299 45),Z7435,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u8 Z366 8),(R Z5469 u96 96),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u28 Z1626 28),(R Z6825 u24 24),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2605 113),Z7623,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3620⟩,⟨⟨(R Z988 u87 87),Z5725,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u109 Z1924 109),Z6960,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2787,(R Z7802 u64 64),Z2787,Z2787⟩,(R Z4100 u76 76)⟩,⟨⟨Z1138,Z5998,Z1138,Z1138⟩,⟨(R u8 Z2064 8),Z7139,(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u126 Z2984 126),Z4624⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5038 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z6713,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7476,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u78 Z492 78),(R (R Z5543 u87 87) u96 96),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1772,Z6858,Z1772,Z1772⟩,⟨Z2661,(R (R Z7666 u24 24) u64 64),Z2661,Z2661⟩,Z3761⟩,⟨⟨Z1022,(R (R Z5763 u96 96) u112 112),Z1022,Z1022⟩,⟨Z1972,Z6988,Z1972,Z1972⟩,⟨(R Z2837 u87 87),Z7833,(R Z2837 u87 87),(R Z2837 u87 87)⟩,(R (R Z4382 u87 87) u96 96)⟩,⟨⟨Z1166,(R Z6166 u64 64),Z1166,Z1166⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7193,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3044 107),(R Z4946 u76 76)⟩⟩,⟨⟨⟨Z194,Z5318,Z194,Z194⟩,⟨Z1503,Z6740,Z1503,Z1503⟩,⟨(R u113 Z2516 113),Z7535,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3372⟩,⟨⟨(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R Z5580 u87 87) u112 112),(R (R u78 (R Z722 u77 77) 78) u110 110),(R (R u78 (R Z722 u77 77) 78) u110 110)⟩,⟨(R u107 Z1828 107),Z6888,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),(R (R Z7687 u24 24) u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3817⟩,⟨⟨Z1067,(R Z5787 u96 96),Z1067,Z1067⟩,⟨Z2017,Z7027,Z2017,Z2017⟩,Z2873,Z4518⟩,⟨⟨(R u28 (R u26 Z1308 26) 28),Z6334,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨(R Z2206 u110 110),Z7242,(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R Z3103 u92 92),(R (R Z4971 u76 76) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4976 u76 76) u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z1313 26),(R Z6402 u24 24),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u43 Z2224 43),Z7263,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z226 65),Z5324,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1516 u77 77),Z6751,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u49 Z2523 49),(R Z7560 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5663 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,Z6897,Z1850,Z1850⟩,⟨(R u113 Z2714 113),(R Z7717 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3826⟩,⟨⟨(R Z1089 u87 87),Z5804,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2025,Z7034,Z2025,Z2025⟩,Z2878,Z4540⟩⟩,⟨⟨⟨Z35,(R Z5006 u76 76),Z35,Z35⟩,⟨(R u28 Z1361 28),Z6506,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u43 Z2246 43),Z7419,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u8 Z303 8),(R Z5398 u112 112),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1579,(R Z6806 u24 24),Z1579,Z1579⟩,⟨(R u113 Z2556 113),Z7601,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3519⟩,⟨⟨Z941,(R Z5709 u96 96),Z941,Z941⟩,⟨Z1881,Z6940,Z1881,Z1881⟩,⟨(R u126 Z2768 126),(R Z7786 u64 64),(R u126 Z2768 126),(R u126 Z2768 126)⟩,(R Z4064 u76 76)⟩,⟨⟨Z1122,(R Z5854 u112 112),Z1122,Z1122⟩,⟨(R u8 Z2053 8),Z7103,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u113 Z2928 113),(R Z4577 u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5024 u76 76) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1412,(R Z6650 u64 64),Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z7454,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3242⟩,⟨⟨Z406,Z5485,Z406,Z406⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6838 u64 64),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),(R Z7641 u24 24),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3641⟩,⟨⟨(R u28 Z997 28),(R Z5744 u112 112),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1939,Z6969,Z1939,Z1939⟩,⟨Z2810,(R Z7814 u64 64),Z2810,Z2810⟩,(R Z4112 u76 76)⟩,⟨⟨Z1144,Z6034,Z1144,Z1144⟩,⟨(R u8 Z2069 8),Z7152,(R u8 Z2069 8),(R u8 Z2069 8)⟩,(R u43 Z3005 43),Z4680⟩⟩,⟨⟨⟨Z141,(R Z5044 u76 76),Z141,Z141⟩,⟨(R u28 Z1430 28),Z6722,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u49 Z2505 49),Z7484,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3318⟩,⟨⟨(R u107 Z554 107),(R (R Z5548 u87 87) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1779,Z6869,Z1779,Z1779⟩,⟨Z2668,(R Z7673 u24 24),Z2668,Z2668⟩,Z3769⟩,⟨⟨(R Z1036 u92 92),(R Z5771 u96 96),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1981,Z7005,Z1981,Z1981⟩,⟨Z2843,(R Z7841 u64 64),Z2843,Z2843⟩,(R (R Z4404 u87 87) u112 112)⟩,⟨⟨(R (R (R Z1251 u72 72) u87 87) u96 96),Z6190,(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨Z2175,(R Z7214 u64 64),Z2175,Z2175⟩,(R Z3073 u64 64),(R Z4955 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4993 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u26 Z1317 26),Z6426,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2230 107),Z7281,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R u65 Z239 65),(R Z5353 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1524 26),Z6780,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u49 Z2528 49),(R Z7570 u24 24),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5667 u96 96) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1862,Z6903,Z1862,Z1862⟩,⟨(R u113 Z2725 113),(R Z7732 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3854⟩,⟨⟨(R Z1094 u87 87),Z5811,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2035,(R Z7070 u24 24),Z2035,Z2035⟩,Z2882,(R Z4556 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5011 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1397,(R Z6530 u64 64),Z1397,Z1397⟩,⟨(R u43 Z2250 43),(R Z7423 u24 24),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u126 (R Z3207 u110 110) 126)⟩,⟨⟨(R u8 Z310 8),Z5451,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1587,Z6813,Z1587,Z1587⟩,⟨Z2575,Z7612,Z2575,Z2575⟩,Z3598⟩,⟨⟨Z960,(R Z5713 u96 96),Z960,Z960⟩,⟨Z1886,(R Z6945 u64 64),Z1886,Z1886⟩,⟨(R u126 Z2774 126),Z7791,(R u126 Z2774 126),(R u126 Z2774 126)⟩,(R Z4080 u76 76)⟩,⟨⟨Z1128,Z5954,Z1128,Z1128⟩,⟨Z2057,(R Z7112 u24 24),Z2057,Z2057⟩,Z2946,(R Z4586 u96 96)⟩⟩,⟨⟨⟨Z88,(R Z5029 u76 76),Z88,Z88⟩,⟨(R u28 (R u26 Z1417 26) 28),(R Z6670 u64 64),(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u45 Z2331 45),Z7458,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3255⟩,⟨⟨(R Z455 u77 77),(R (R Z5527 u87 87) u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1754,Z6851,Z1754,Z1754⟩,⟨Z2646,(R Z7654 u24 24),Z2646,Z2646⟩,Z3684⟩,⟨⟨(R u28 Z1004 28),(R Z5755 u96 96),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1959,(R Z6976 u24 24),Z1959,Z1959⟩,⟨Z2819,Z7819,Z2819,Z2819⟩,Z4282⟩,⟨⟨Z1159,Z6074,Z1159,Z1159⟩,⟨Z2087,Z7164,Z2087,Z2087⟩,(R u107 Z3028 107),(R Z4700 u112 112)⟩⟩,⟨⟨⟨Z177,(R Z5051 u76 76),Z177,Z177⟩,⟨Z1468,Z6728,Z1468,Z1468⟩,⟨(R u113 Z2509 113),(R Z7503 u24 24),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3325⟩,⟨⟨(R u28 Z573 28),(R Z5555 u87 87),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1784,(R Z6873 u64 64),Z1784,Z1784⟩,⟨Z2672,(R Z7678 u24 24),Z2672,Z2672⟩,Z3795⟩,⟨⟨(R Z1040 u92 92),(R Z5776 u96 96),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R Z1990 u110 110),(R Z7015 u64 64),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7848 u64 64),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z4472⟩,⟨⟨Z1293,Z6218,Z1293,Z1293⟩,⟨Z2195,(R Z7226 u64 64),Z2195,Z2195⟩,Z3090,(R Z4962 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4997 u76 76) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 (R u26 Z1321 26) 28),(R Z6458 u24 24),(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u107 Z2238 107),(R Z7292 u64 64),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R Z272 u14 14),(R Z5378 u96 96),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R u126 Z1554 126),Z6787,(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨(R u49 Z2532 49),(R Z7574 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3495⟩,⟨⟨Z906,Z5672,Z906,Z906⟩,⟨Z1867,Z6912,Z1867,Z1867⟩,⟨Z2750,Z7776,Z2750,Z2750⟩,Z3868⟩,⟨⟨Z1102,Z5819,Z1102,Z1102⟩,⟨(R Z2044 u111 111),Z7079,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2886,(R Z4564 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5015 u76 76) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1401,Z6586,Z1401,Z1401⟩,⟨(R u107 Z2271 107),(R Z7430 u24 24),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3211⟩,⟨⟨(R u8 Z354 8),(R Z5466 u96 96),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u79 Z1614 79),(R Z6822 u24 24),(R u79 Z1614 79),(R u79 Z1614 79)⟩,⟨(R u113 Z2602 113),Z7620,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3614⟩,⟨⟨(R Z983 u87 87),Z5719,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1890,Z6957,Z1890,Z1890⟩,⟨Z2779,(R Z7796 u64 64),Z2779,Z2779⟩,(R (R Z4084 u76 76) u96 96)⟩,⟨⟨Z1133,(R Z5982 u24 24),Z1133,Z1133⟩,⟨Z2061,(R (R Z7117 u24 24) u64 64),Z2061,Z2061⟩,(R u126 Z2973 126),Z4608⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5033 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1421 28),(R Z6698 u64 64),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7468,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3262 u111 111)⟩,⟨⟨Z474,(R (R Z5537 u87 87) u112 112),Z474,Z474⟩,⟨Z1769,(R Z6855 u64 64),Z1769,Z1769⟩,⟨Z2652,(R Z7658 u24 24),Z2652,Z2652⟩,Z3758⟩,⟨⟨Z1018,(R Z5760 u96 96),Z1018,Z1018⟩,⟨Z1967,(R Z6980 u24 24),Z1967,Z1967⟩,⟨Z2834,(R Z7829 u64 64),Z2834,Z2834⟩,(R Z4332 u96 96)⟩,⟨⟨Z1163,(R Z6098 u64 64),Z1163,Z1163⟩,⟨(R (R Z2100 u72 72) u112 112),Z7189,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,(R u107 Z3037 107),(R Z4940 u76 76)⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5315,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1493,Z6735,Z1493,Z1493⟩,⟨(R u113 Z2513 113),Z7532,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3352⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5572 u87 87) u112 112),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u107 Z1818 107),(R Z6880 u64 64),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2677,(R Z7683 u24 24),Z2677,Z2677⟩,Z3811⟩,⟨⟨Z1063,(R (R Z5782 u96 96) u112 112),Z1063,Z1063⟩,⟨(R Z1995 u110 110),Z7024,(R Z1995 u110 110),(R Z1995 u110 110)⟩,Z2869,(R Z4494 u112 112)⟩,⟨⟨(R Z1304 u90 90),Z6306,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2202 u110 110),(R Z7236 u24 24),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R Z3100 u92 92),(R (R Z4968 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5002 u76 76) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u26 Z1325 26),(R Z6478 u24 24),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2242,Z7412,Z2242,Z2242⟩,(R u126 Z3188 126)⟩,⟨⟨(R u78 Z291 78),(R Z5385 u112 112),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1573,Z6793,Z1573,Z1573⟩,⟨(R u113 Z2552 113),Z7584,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3501⟩,⟨⟨(R Z931 u90 90),(R Z5682 u112 112),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1875,Z6933,Z1875,Z1875⟩,⟨(R Z2759 u62 62),(R Z7781 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩,Z3883⟩,⟨⟨Z1112,Z5836,Z1112,Z1112⟩,⟨Z2049,(R Z7095 u24 24),Z2049,Z2049⟩,Z2890,(R (R Z4571 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5020 u76 76) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1408 u92 92),Z6614,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2300 45),Z7440,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R Z5470 u96 96),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R Z6828 u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2612 113),Z7627,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3632⟩,⟨⟨Z989,(R Z5727 u112 112),Z989,Z989⟩,⟨(R u109 Z1925 109),Z6962,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2795,Z7803,Z2795,Z2795⟩,(R (R Z4104 u76 76) u112 112)⟩,⟨⟨Z1139,Z6002,Z1139,Z1139⟩,⟨(R u8 Z2065 8),Z7141,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2986,(R Z4630 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5039 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u28 (R u26 Z1426 26) 28),Z6714,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7478 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3295⟩,⟨⟨(R u78 Z503 78),(R (R Z5544 u87 87) u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1773,(R Z6862 u64 64),Z1773,Z1773⟩,⟨Z2662,(R Z7667 u24 24),Z2662,Z2662⟩,Z3762⟩,⟨⟨Z1027,(R Z5764 u96 96),Z1027,Z1027⟩,⟨Z1973,(R Z6991 u64 64),Z1973,Z1973⟩,⟨(R Z2838 u87 87),Z7834,(R Z2838 u87 87),(R Z2838 u87 87)⟩,(R (R Z4384 u87 87) u96 96)⟩,⟨⟨Z1167,Z6174,Z1167,Z1167⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7196,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3045 107),(R Z4949 u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5320,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1507,Z6742,Z1507,Z1507⟩,⟨(R u113 Z2517 113),Z7536,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3375⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5653 u96 96),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u107 Z1830 107),(R Z6889 u24 24),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2694 49),Z7701,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3818⟩,⟨⟨Z1068,Z5789,Z1068,Z1068⟩,⟨Z2018,Z7029,Z2018,Z2018⟩,Z2874,Z4520⟩,⟨⟨(R u28 (R u26 Z1309 26) 28),Z6342,(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨(R u43 Z2212 43),Z7246,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3104 u92 92),(R (R Z4972 u76 76) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4978 u76 76) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z1314 26),Z6406,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2226 107),(R Z7264 u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R u65 Z227 65),Z5326,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1517 u77 77),Z6758,(R Z1517 u77 77),(R Z1517 u77 77)⟩,⟨(R u49 Z2524 49),(R Z7565 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3399⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5664 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1853,Z6898,Z1853,Z1853⟩,⟨(R u113 Z2718 113),Z7721,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3829⟩,⟨⟨(R Z1090 u87 87),Z5806,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2026,(R Z7035 u64 64),Z2026,Z2026⟩,Z2879,Z4544⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5007 u76 76) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z1362 28),Z6514,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u43 Z2247 43),Z7420,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u8 Z304 8),(R (R Z5421 u87 87) u96 96),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1581,Z6809,Z1581,Z1581⟩,⟨(R u113 Z2557 113),Z7602,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3521⟩,⟨⟨Z957,(R Z5710 u96 96),Z957,Z957⟩,⟨Z1882,Z6942,Z1882,Z1882⟩,⟨(R u126 Z2769 126),Z7787,(R u126 Z2769 126),(R u126 Z2769 126)⟩,(R (R Z4068 u76 76) u87 87)⟩,⟨⟨Z1124,(R Z5856 u112 112),Z1124,Z1124⟩,⟨Z2054,Z7104,Z2054,Z2054⟩,(R u113 Z2934 113),(R Z4578 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5025 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 (R u26 Z1414 26) 28),Z6654,(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u109 Z2325 109),Z7455,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3244⟩,⟨⟨(R u65 Z434 65),(R Z5521 u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1731,Z6848,Z1731,Z1731⟩,⟨Z2626,(R (R Z7642 u24 24) u64 64),Z2626,Z2626⟩,Z3654⟩,⟨⟨(R u28 Z998 28),(R Z5746 u112 112),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1943,(R Z6970 u64 64),Z1943,Z1943⟩,⟨Z2815,Z7815,Z2815,Z2815⟩,(R Z4120 u76 76)⟩,⟨⟨Z1145,Z6050,Z1145,Z1145⟩,⟨Z2076,Z7160,Z2076,Z2076⟩,(R u43 Z3011 43),Z4690⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (R Z5047 u76 76) u112 112),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u28 Z1432 28),Z6723,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u113 Z2506 113),(R Z7485 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3319⟩,⟨⟨(R u107 (R u79 Z556 79) 107),(R (R Z5550 u87 87) u96 96),(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1780,Z6870,Z1780,Z1780⟩,⟨Z2669,(R Z7674 u24 24),Z2669,Z2669⟩,Z3773⟩,⟨⟨(R Z1037 u92 92),(R Z5773 u96 96),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1982,Z7006,Z1982,Z1982⟩,⟨Z2846,(R Z7842 u64 64),Z2846,Z2846⟩,(R Z4408 u87 87)⟩,⟨⟨(R (R (R Z1252 u72 72) u87 87) u96 96),Z6198,(R (R (R Z1252 u72 72) u87 87) u96 96),(R (R (R Z1252 u72 72) u87 87) u96 96)⟩,⟨Z2176,(R Z7215 u24 24),Z2176,Z2176⟩,Z3079,(R (R Z4956 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4994 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 (R u26 Z1318 26) 28),Z6430,(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u107 Z2232 107),(R Z7282 u64 64),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z244 u77 77),(R Z5363 u96 96),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u26 Z1530 26),(R Z6781 u24 24),(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u49 Z2529 49),(R Z7571 u24 24),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3489⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5668 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1863,(R Z6905 u24 24),Z1863,Z1863⟩,⟨(R u113 Z2726 113),Z7770,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3860⟩,⟨⟨Z1095,Z5813,Z1095,Z1095⟩,⟨Z2038,Z7073,Z2038,Z2038⟩,Z2883,(R Z4558 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5012 u76 76) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1398,Z6574,Z1398,Z1398⟩,⟨(R u43 Z2251 43),(R Z7425 u24 24),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R u126 (R Z3208 u110 110) 126)⟩,⟨⟨(R u79 Z341 79),(R Z5454 u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1590,Z6814,Z1590,Z1590⟩,⟨(R u49 Z2576 49),Z7613,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3601⟩,⟨⟨Z970,(R Z5714 u96 96),Z970,Z970⟩,⟨Z1887,(R Z6947 u24 24),Z1887,Z1887⟩,⟨(R u126 Z2775 126),Z7792,(R u126 Z2775 126),(R u126 Z2775 126)⟩,(R (R Z4081 u76 76) u96 96)⟩,⟨⟨Z1130,Z5962,Z1130,Z1130⟩,⟨(R u8 Z2058 8),(R Z7113 u24 24),(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u26 Z2956 26),(R Z4588 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5030 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u28 Z1418 28),Z6674,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u45 Z2334 45),Z7459,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3258 u111 111)⟩,⟨⟨Z459,(R Z5531 u87 87),Z459,Z459⟩,⟨Z1755,Z6852,Z1755,Z1755⟩,⟨Z2649,(R Z7655 u24 24),Z2649,Z2649⟩,Z3686⟩,⟨⟨Z1005,(R (R Z5756 u96 96) u112 112),Z1005,Z1005⟩,⟨Z1962,(R Z6977 u24 24),Z1962,Z1962⟩,⟨Z2821,Z7820,Z2821,Z2821⟩,Z4284⟩,⟨⟨Z1160,Z6078,Z1160,Z1160⟩,⟨(R (R Z2097 u72 72) u112 112),(R Z7166 u64 64),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,(R u107 Z3031 107),Z4720⟩⟩,⟨⟨⟨Z183,(R Z5053 u76 76),Z183,Z183⟩,⟨Z1471,Z6729,Z1471,Z1471⟩,⟨(R u113 Z2510 113),(R Z7504 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3328⟩,⟨⟨(R u28 Z579 28),(R Z5558 u87 87),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u43 Z1789 43),Z6874,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2673,(R Z7679 u24 24),Z2673,Z2673⟩,Z3799⟩,⟨⟨(R Z1041 u92 92),(R Z5778 u96 96),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1991 u110 110),Z7020,(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7850 u64 64),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,(R Z4474 u96 96)⟩,⟨⟨Z1299,(R Z6230 u64 64),Z1299,Z1299⟩,⟨Z2196,(R Z7227 u24 24),Z2196,Z2196⟩,Z3092,(R Z4963 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4998 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 (R u26 Z1322 26) 28),(R Z6462 u24 24),(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u107 Z2239 107),Z7402,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u78 Z281 78),(R Z5379 u96 96),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u126 (R u78 Z1555 78) 126),Z6789,(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨(R u113 Z2549 113),(R Z7576 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3496⟩,⟨⟨Z921,Z5674,Z921,Z921⟩,⟨Z1869,Z6913,Z1869,Z1869⟩,⟨(R Z2755 u62 62),Z7777,(R Z2755 u62 62),(R Z2755 u62 62)⟩,Z3875⟩,⟨⟨Z1103,(R Z5828 u112 112),Z1103,Z1103⟩,⟨(R Z2046 u111 111),(R Z7081 u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2887,(R Z4568 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5016 u76 76) u96 96) u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1403,Z6594,Z1403,Z1403⟩,⟨(R u107 Z2276 107),(R Z7432 u24 24),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u8 Z357 8),(R Z5467 u96 96),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u79 Z1617 79),(R Z6823 u24 24),(R u79 Z1617 79),(R u79 Z1617 79)⟩,⟨(R u113 Z2603 113),Z7621,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3618⟩,⟨⟨(R Z984 u87 87),Z5721,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u45 Z1892 45),(R Z6958 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u126 Z2780 126),Z7797,(R u126 Z2780 126),(R u126 Z2780 126)⟩,(R Z4090 u76 76)⟩,⟨⟨Z1134,Z5986,Z1134,Z1134⟩,⟨(R u8 Z2062 8),Z7122,(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R u126 Z2978 126),Z4618⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5035 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1423 28),(R Z6706 u64 64),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R Z2456 u64 64),Z7474,(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u26 Z475 26),(R Z5541 u87 87),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1770,Z6856,Z1770,Z1770⟩,⟨Z2659,(R (R Z7659 u24 24) u64 64),Z2659,Z2659⟩,Z3759⟩,⟨⟨Z1019,(R Z5761 u96 96),Z1019,Z1019⟩,⟨Z1969,(R (R Z6981 u24 24) u64 64),Z1969,Z1969⟩,⟨(R Z2835 u87 87),(R Z7831 u64 64),(R Z2835 u87 87),(R Z2835 u87 87)⟩,(R Z4376 u87 87)⟩,⟨⟨Z1164,Z6118,Z1164,Z1164⟩,⟨(R (R Z2101 u72 72) u112 112),(R Z7190 u24 24),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,(R u107 Z3041 107),(R (R Z4942 u76 76) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),Z5316,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1497,(R Z6736 u24 24),Z1497,Z1497⟩,⟨(R u113 Z2514 113),Z7533,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3357⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z5577 u87 87) u112 112),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u107 Z1819 107),(R Z6883 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2681,(R (R Z7684 u24 24) u64 64),Z2681,Z2681⟩,Z3813⟩,⟨⟨Z1064,(R Z5783 u96 96),Z1064,Z1064⟩,⟨Z1996,Z7025,Z1996,Z1996⟩,Z2870,(R Z4496 u112 112)⟩,⟨⟨(R Z1305 u90 90),Z6314,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2203 u110 110),(R (R Z7237 u24 24) u64 64),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R Z3101 u92 92),(R (R (R Z4969 u76 76) u87 87) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5003 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u26 Z1326 26),(R Z6486 u24 24),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u43 Z2243 43),Z7414,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u78 Z293 78),(R Z5392 u112 112),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1574,Z6797,Z1574,Z1574⟩,⟨(R u113 Z2553 113),(R Z7587 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3505⟩,⟨⟨Z932,(R Z5688 u112 112),Z932,Z932⟩,⟨Z1876,(R Z6934 u24 24),Z1876,Z1876⟩,⟨(R Z2760 u62 62),Z7782,(R Z2760 u62 62),(R Z2760 u62 62)⟩,Z3884⟩,⟨⟨Z1113,(R Z5843 u112 112),Z1113,Z1113⟩,⟨Z2050,Z7098,Z2050,Z2050⟩,Z2891,(R (R Z4572 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5021 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1409 u92 92),(R Z6626 u64 64),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2301 45),Z7442,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3237⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R Z5472 u96 96),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6830,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2613 113),Z7628,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3633⟩,⟨⟨(R u28 Z991 28),Z5728,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u109 Z1930 109),Z6965,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2796,Z7804,Z2796,Z2796⟩,(R Z4106 u76 76)⟩,⟨⟨Z1140,Z6006,Z1140,Z1140⟩,⟨Z2066,(R Z7144 u64 64),Z2066,Z2066⟩,(R u126 Z2989 126),Z4636⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5041 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 (R u26 Z1427 26) 28),Z6716,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7479,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R u126 Z3301 126)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z5545 u87 87) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1774,Z6863,Z1774,Z1774⟩,⟨Z2663,(R Z7668 u24 24),Z2663,Z2663⟩,Z3763⟩,⟨⟨Z1028,(R Z5767 u96 96),Z1028,Z1028⟩,⟨Z1975,Z7001,Z1975,Z1975⟩,⟨(R Z2839 u87 87),(R Z7836 u64 64),(R Z2839 u87 87),(R Z2839 u87 87)⟩,(R Z4388 u87 87)⟩,⟨⟨Z1240,Z6178,Z1240,Z1240⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7198,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3047,(R Z4951 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5321,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1510,Z6743,Z1510,Z1510⟩,⟨(R u113 Z2518 113),(R Z7538 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3378⟩,⟨⟨(R u80 (R u79 Z756 79) 80),Z5654,(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1833,Z6892,Z1833,Z1833⟩,⟨(R u113 Z2708 113),Z7703,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3821⟩,⟨⟨Z1076,(R Z5791 u112 112),Z1076,Z1076⟩,⟨Z2020,(R Z7030 u64 64),Z2020,Z2020⟩,Z2875,Z4524⟩,⟨⟨(R u28 (R u26 Z1310 26) 28),(R Z6346 u64 64),(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨(R u43 Z2213 43),Z7259,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3105,(R (R Z4973 u76 76) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26894 ok26894)
