import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s18829 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274616856) (lf 57349) (lf 57349)) (node (lf 10994736881380184383522) (lf 1144016568389894202) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 696403) (lf 1062953978281427006) (lf 696403) (lf 696403)) (lf 3227941)) (node (node (lf 756683911430455428) (lf 16912449564) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 103915996995733) (lf 936823494652919816) (lf 103915996995733) (lf 103915996995733)) (lf 1876069) (lf 3490145)) (node (node (lf 88520417992845) (lf 7600896314765679738910) (lf 88520417992845) (lf 88520417992845)) (node (lf 35738356211743) (lf 8707800029585975410702) (lf 35738356211743) (lf 35738356211743)) (lf 69826572574823) (lf 13087014940)) (node (node (lf 10551960965571011592206) (lf 12483035194) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 114912724082829) (lf 12617777208) (lf 114912724082829) (lf 114912724082829)) (lf 16980484317) (lf 927853686511222860))) (node (node (node (lf 1597587) (lf 837768490630152216) (lf 1597587) (lf 1597587)) (node (lf 11611234469) (lf 138546787287104) (lf 11611234469) (lf 11611234469)) (lf 1007643) (lf 3162419)) (node (node (lf 11476885643) (lf 6442975260) (lf 11476885643) (lf 11476885643)) (node (lf 105015642841255) (lf 720657313635139596) (lf 105015642841255) (lf 105015642841255)) (lf 7986815079) (lf 3162479)) (node (node (lf 10403094675) (lf 9372080983420424912926) (lf 10403094675) (lf 10403094675)) (node (lf 21475369022) (lf 765693304271880212) (lf 21475369022) (lf 21475369022)) (lf 62129856913489) (lf 1144021518340046878)) (node (node (lf 1319056) (lf 13690994764) (lf 1319056) (lf 1319056)) (node (lf 8707800064226900869260) (lf 1062957274937262148) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2089201) (lf 79169132363792))) (node (node (node (lf 13221568645) (lf 1080966172666970136) (lf 13221568645) (lf 13221568645)) (node (lf 16174653585) (lf 630578718380752904) (lf 16174653585) (lf 16174653585)) (lf 6241820701) (lf 3408193)) (node (node (lf 112709673787525) (lf 6862945487022662680606) (lf 112709673787525) (lf 112709673787525)) (node (lf 1531963) (lf 846767998806310924) (lf 1531963) (lf 1531963)) (lf 7315742795) (lf 3416479)) (node (node (lf 10000416900) (lf 100067101294636) (lf 10000416900) (lf 10000416900)) (node (lf 1026932878448541828) (lf 103365100175396) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 68727329300565) (lf 786467)) (node (node (lf 99517413499013) (lf 9371765743541136310324) (lf 99517413499013) (lf 99517413499013)) (node (lf 114363102478478) (lf 1062952877159186468) (lf 114363102478478) (lf 114363102478478)) (lf 3293449) (lf 102264245534736))) (node (node (node (lf 11208351879) (lf 918821190502694940) (lf 11208351879) (lf 11208351879)) (node (lf 6863008549520194945170) (lf 87970057879560) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 876647) (lf 3359055)) (node (node (lf 113809185431687) (lf 131951999451166) (lf 113809185431687) (lf 113809185431687)) (node (lf 9224227824150619963546) (lf 720657313769357326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 62129722466349) (lf 1597464)) (node (node (lf 1946378259) (lf 139650057355316) (lf 1946378259) (lf 1946378259)) (node (lf 13758980235) (lf 91270203473958) (lf 13758980235) (lf 13758980235)) (lf 8523833403) (lf 1144021519950659638)) (node (node (lf 31338833174565) (lf 100062001266742) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535388905489) (lf 103365502369834) (lf 44535388905489) (lf 44535388905489)) (lf 3408153) (lf 102258473926680)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94563637493784) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102815948431499) (lf 9372080998813587701818) (lf 102815948431499) (lf 102815948431499)) (node (lf 12544308438262509879316) (lf 1062957276816310340) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3162407)) (node (node (lf 1138699) (lf 98960341893148) (lf 1138699) (lf 1138699)) (node (lf 103366241173668) (lf 936852085713534984) (lf 103366241173668) (lf 103366241173668)) (lf 7047258149) (lf 3195235)) (node (node (lf 10805715087) (lf 9371783745845017919518) (lf 10805715087) (lf 10805715087)) (node (lf 69823216705591) (lf 765699907515662356) (lf 69823216705591) (lf 69823216705591)) (lf 110621361578709332567834702) (lf 10940039198)) (node (node (lf 88521357615247) (lf 589888) (lf 88521357615247) (lf 88521357615247)) (node (lf 121510062301381) (lf 129753110380600) (lf 121510062301381) (lf 121510062301381)) (lf 1139548160517701820) (lf 6443139107))) (node (node (node (lf 1409359877) (lf 98962489376792) (lf 1409359877) (lf 1409359877)) (node (lf 130303739125901) (lf 131948912214088) (lf 130303739125901) (lf 130303739125901)) (lf 1810587) (lf 3309875)) (node (node (lf 15944059559947) (lf 6443040796) (lf 15944059559947) (lf 15944059559947)) (node (lf 12752183462) (lf 801728703997820940) (lf 12752183462) (lf 12752183462)) (lf 6912794663) (lf 3457393)) (node (node (lf 1220629) (lf 6862963506918730334248) (lf 1220629) (lf 1220629)) (node (lf 565315) (lf 1062930883168108564) (lf 565315) (lf 565315)) (lf 1657386792662171728) (lf 13087703092)) (node (node (lf 417827) (lf 138552290541646) (lf 417827) (lf 417827)) (node (lf 1695823) (lf 129753110380648) (lf 1695823) (lf 1695823)) (lf 3187075) (lf 837748699420655632))) (node (node (node (lf 11074183301) (lf 112156629106712) (lf 11074183301) (lf 11074183301)) (node (lf 131952939434128) (lf 720654014831771656) (lf 131952939434128) (lf 131952939434128)) (lf 16980353229) (lf 3547567)) (node (node (lf 918813498284261508) (lf 9371702681051725103134) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11585104751532957843482) (lf 882782497342423052) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16040960235) (lf 3359103)) (node (node (lf 1677910035) (lf 7527082324569524437036) (lf 1677910035) (lf 1677910035)) (node (lf 40136939708425) (lf 90170691747876) (lf 40136939708425) (lf 40136939708425)) (lf 13724904574675183108148) (lf 16107044931)) (node (node (lf 8412490009117514285188) (lf 9371864822732938641460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1712209) (lf 91266444886054) (lf 1712209) (lf 1712209)) (lf 3244301) (lf 819734303461523472))) (node (node (node (lf 40133852209157) (lf 927833887449874460) (lf 40133852209157) (lf 40133852209157)) (node (lf 8929061901273685835922) (lf 846766899026231304) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1925349) (lf 3375445)) (node (node (lf 7600770206283894702214) (lf 810734799177547806) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 139100906021045) (lf 103364831592462) (lf 139100906021045) (lf 139100906021045)) (lf 110016824868412175078228012) (lf 138551552344088)) (node (node (lf 3959676955) (lf 112162400469046) (lf 3959676955) (lf 3959676955)) (node (lf 1679437) (lf 855777398426681386) (lf 1679437) (lf 1679437)) (lf 17114816755) (lf 107214866645050)) (node (node (lf 57728185999399) (lf 1144014369366736950) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192777) (lf 1062947375842525234) (lf 62128917192777) (lf 62128917192777)) (lf 3391773) (lf 138546786828312)))) (node (node (node (node (lf 1335429) (lf 524312) (lf 1335429) (lf 1335429)) (node (lf 8633913990596238000266) (lf 131948912115776) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 974871) (lf 129754989428840) (lf 974871) (lf 974871)) (lf 3309863)) (node (node (lf 2885804043) (lf 100062001020956) (lf 2885804043) (lf 2885804043)) (node (lf 103366241058964) (lf 7674701293364533772296) (lf 103366241058964) (lf 103366241058964)) (lf 7852564549) (lf 3211625)) (node (node (lf 10805715085) (lf 1134993975838048286) (lf 10805715085) (lf 10805715085)) (node (lf 105015911309471) (lf 855771900063236116) (lf 105015911309471) (lf 105015911309471)) (lf 9372026984762366017742) (lf 878304192522305566)) (node (node (lf 855771900802187406) (lf 786496) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 121510062301325) (lf 107764757299268) (lf 121510062301325) (lf 121510062301325)) (lf 14093884496544365527102) (lf 139651063988308))) (node (node (node (lf 2483134469) (lf 100061195714584) (lf 2483134469) (lf 2483134469)) (node (lf 12684992653) (lf 138546787385428) (lf 12684992653) (lf 12684992653)) (lf 137453719077018) (lf 3277113)) (node (node (lf 42333143965709) (lf 113256140750876) (lf 42333143965709) (lf 42333143965709)) (node (lf 35737953558553) (lf 936836692819181580) (lf 35737953558553) (lf 35737953558553)) (lf 13282160193960349040712) (lf 3195253)) (node (node (lf 29139004497941) (lf 92363809095720) (lf 29139004497941) (lf 29139004497941)) (node (lf 1613893) (lf 1062952876085444628) (lf 1613893) (lf 1613893)) (lf 1974511) (lf 1335360)) (node (node (lf 1466531) (lf 16912449620) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465414) (lf 747687705076613156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 3285391) (lf 6715326490739862650896))) (node (node (node (lf 1105927) (lf 131948912214040) (lf 1105927) (lf 1105927)) (node (lf 1466419) (lf 738678308946083848) (lf 1466419) (lf 1466419)) (lf 1040479) (lf 3260741)) (node (node (lf 918828891648401540) (lf 98966650126366) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105016045559979) (lf 936852085981970444) (lf 105016045559979) (lf 105016045559979)) (lf 16846282987) (lf 107213658325027)) (node (node (lf 3691241495) (lf 102266661453876) (lf 3691241495) (lf 3691241495)) (node (lf 57729796874249) (lf 765703206855852070) (lf 57729796874249) (lf 57729796874249)) (lf 8523800679) (lf 16913031292)) (node (node (lf 88859811120682653817520134) (lf 1144013269855010868) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 53331750412361) (lf 103365233934374) (lf 53331750412361) (lf 53331750412361)) (lf 3326223) (lf 1143993478645547024))) (node (node (node (lf 79791760533807327459983364) (lf 12482723868) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 64325255864371) (lf 747672308692598792) (lf 64325255864371) (lf 64325255864371)) (lf 1925351) (lf 3359063)) (node (node (lf 1187857) (lf 6863008537417445982238) (lf 1187857) (lf 1187857)) (node (lf 138551150198964) (lf 846766899428884494) (lf 138551150198964) (lf 138551150198964)) (lf 139104127590605) (lf 1597468)) (node (node (lf 12550627475) (lf 131953610063926) (lf 12550627475) (lf 12550627475)) (node (lf 59928820162573) (lf 1062942981286101034) (lf 59928820162573) (lf 59928820162573)) (lf 68727732084845) (lf 13086916672)) (node (node (lf 57727112224777) (lf 102260219052090) (lf 57727112224777) (lf 57727112224777)) (node (lf 101553901283135817486237712) (lf 104466221613112) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3522845) (lf 819741997224149016)))) (node (node (node (node (lf 1597575) (lf 786456) (lf 1597575) (lf 1597575)) (node (lf 59926403964965) (lf 1144026463994478656) (lf 59926403964965) (lf 59926403964965)) (node (lf 761883) (lf 8707800059272789360708) (lf 761883) (lf 761883)) (lf 3244331)) (node (node (lf 13624254603) (lf 102261024309276) (lf 13624254603) (lf 13624254603)) (node (lf 65424767508531) (lf 8707800026287440527368) (lf 65424767508531) (lf 65424767508531)) (lf 15906676901) (lf 3342697)) (node (node (lf 14027071633) (lf 1144001175227105310) (lf 14027071633) (lf 14027071633)) (node (lf 105015844192414) (lf 1062937482922655764) (lf 105015844192414) (lf 105015844192414)) (lf 1144046262788341966) (lf 86867056287774)) (node (node (lf 10805821584) (lf 13690830920) (lf 10805821584) (lf 10805821584)) (node (lf 130305886822541) (lf 130854501482606) (lf 130305886822541) (lf 130305886822541)) (lf 17114718399) (lf 1144046259834699888))) (node (node (node (lf 4630814725) (lf 102258876825624) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 1144052852273938528) (lf 130303739076749) (lf 130303739076749)) (lf 8389402717) (lf 3162431)) (node (node (lf 81000833945388945089052676) (lf 139646433230876) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 31339638497305) (lf 738667308461096972) (lf 31339638497305) (lf 31339638497305)) (lf 13282160193960348811304) (lf 3449251)) (node (node (lf 46732801187861) (lf 927833888658145320) (lf 46732801187861) (lf 46732801187861)) (node (lf 97926681115941660810297348) (lf 747687708834709540) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7852679219) (lf 13826023502)) (node (node (lf 88255274378863047984037892) (lf 17046683744) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644899552838074382) (lf 90166933258276) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3547567) (lf 9297870661063897497616))) (node (node (node (lf 4764803079) (lf 139646433230872) (lf 4764803079) (lf 4764803079)) (node (lf 92487031301390908245950482) (lf 87970057486344) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 193520556818524) (lf 3244363)) (node (node (lf 43432789794823) (lf 10603790366) (lf 43432789794823) (lf 43432789794823)) (node (lf 138001394393267) (lf 7674728317161321299980) (lf 138001394393267) (lf 138001394393267)) (lf 15772246187) (lf 86865915133976)) (node (node (lf 1261038683667218440) (lf 12080283700) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 5302231115) (lf 882796797167697958) (lf 5302231115) (lf 5302231115)) (lf 8389615723) (lf 107214598111286)) (node (node (lf 1035927981128999074) (lf 9297996782744185028662) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 53331750412305) (lf 93465468141610) (lf 53331750412305) (lf 53331750412305)) (lf 3195157) (lf 94560953008152))) (node (node (node (lf 79791760605869320014209028) (lf 13825064988) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 64325255864357) (lf 846770197561163784) (lf 64325255864357) (lf 64325255864357)) (lf 1925315) (lf 3375457)) (node (node (lf 44531361882121) (lf 9371765731446508404766) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564735) (lf 882808890587643918) (lf 1564735) (lf 1564735)) (lf 8855504637150434525356) (lf 13086752796)) (node (node (lf 1279072873654468628) (lf 12482838586) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 100344827885064449117683724) (lf 882803394237464626) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 1711436585663037532) (lf 113262784528456)) (node (node (lf 11342766217) (lf 9298077849736501100602) (lf 11342766217) (lf 11342766217)) (node (lf 132505178579089) (lf 12617416760) (lf 132505178579089) (lf 132505178579089)) (lf 3490079) (lf 86867861291032))))) (node (node (node (node (node (lf 90117) (lf 92363808899096) (lf 90117) (lf 90117)) (node (lf 10994736873683535806474) (lf 1135009369001033786) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 64327672045589) (lf 104466222055486) (lf 64327672045589) (lf 64327672045589)) (lf 3260709)) (node (node (lf 92368171745412) (lf 17046683676) (lf 92368171745412) (lf 92368171745412)) (node (lf 99517816152213) (lf 74773770469384) (lf 99517816152213) (lf 99517816152213)) (lf 7315726437) (lf 3514795)) (node (node (lf 9731956877) (lf 837756397747126302) (lf 9731956877) (lf 9731956877)) (node (lf 69823350956087) (lf 8781587005880947834894) (lf 69823350956087) (lf 69823350956087)) (lf 69826572574799) (lf 131954482479132)) (node (node (lf 10551960982613777399830) (lf 131953878499386) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 130305886871749) (lf 107762877497400) (lf 130305886871749) (lf 130305886871749)) (lf 16980484285) (lf 1080976073842098252))) (node (node (node (lf 7158066364012550996100) (lf 98960878764056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12684992683) (lf 139646433132608) (lf 12684992683) (lf 12684992683)) (lf 104576584825608356753915930) (lf 3195187)) (node (node (lf 13624500363) (lf 139646432968732) (lf 13624500363) (lf 13624500363)) (node (lf 104465887019174) (lf 738678309214519308) (lf 104465887019174) (lf 104465887019174)) (lf 7047274567) (lf 3285391)) (node (node (lf 12013707411) (lf 94569274638376) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028280) (lf 8707664924895688933396) (lf 175926223028280) (lf 175926223028280)) (lf 62129722695761) (lf 107213658587176)) (node (node (lf 303139) (lf 13825114190) (lf 303139) (lf 303139)) (node (lf 8707854109071898132620) (lf 107762877890628) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2072817) (lf 79171279847440))) (node (node (node (lf 10000375941) (lf 1135009369000722456) (lf 10000375941) (lf 10000375941)) (node (lf 16174620817) (lf 846753704886501384) (lf 16174620817) (lf 16174620817)) (lf 8389369933) (lf 3440961)) (node (node (lf 112711552868493) (lf 756691604454309918) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638576115755) (lf 765688906225369100) (lf 34638576115755) (lf 34638576115755)) (lf 7315742763) (lf 3441021)) (node (node (lf 12080816274) (lf 11543248940) (lf 12080816274) (lf 12080816274)) (node (lf 125357547602052) (lf 855774099891798052) (lf 125357547602052) (lf 125357547602052)) (lf 68727329169461) (lf 786499)) (node (node (lf 125906229436549) (lf 837768492375031860) (lf 125906229436549) (lf 125906229436549)) (node (lf 1071971074416656526) (lf 1071960076413943844) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 3326217) (lf 9664200720))) (node (node (node (lf 91268995678343) (lf 1080950779503951900) (lf 91268995678343) (lf 91268995678343)) (node (lf 8929061901273753084066) (lf 87970057977864) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 942183) (lf 3457359)) (node (node (lf 113810124972175) (lf 138549069316126) (lf 113810124972175) (lf 113810124972175)) (node (lf 9224218816401005428890) (lf 738678309348737038) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 68726792233005) (lf 107214597963800)) (node (node (lf 1946378251) (lf 102266795671606) (lf 1946378251) (lf 1946378251)) (node (lf 15772278987) (lf 801734202898137130) (lf 15772278987) (lf 15772278987)) (lf 17114833147) (lf 102258876825635)) (node (node (lf 22542605918217) (lf 1135007169977679926) (lf 22542605918217) (lf 22542605918217)) (node (lf 62128917192781) (lf 1062952877561839658) (lf 62128917192781) (lf 62128917192781)) (lf 3424537) (lf 4295196696)))) (node (node (node (node (lf 1106053) (lf 12080021528) (lf 1106053) (lf 1106053)) (node (lf 837764100167843978) (lf 112155286896704) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 778263) (lf 114361826607184) (lf 778263) (lf 778263)) (lf 3211559)) (node (node (lf 1006739467) (lf 1144013269854748700) (lf 1006739467) (lf 1006739467)) (node (lf 103366241173652) (lf 103363220668424) (lf 103366241173652) (lf 103366241173652)) (lf 7852630117) (lf 3260771)) (node (node (lf 114909770817679) (lf 918821190502973470) (lf 114909770817679) (lf 114909770817679)) (node (lf 69823216705567) (lf 801728704534691860) (lf 69823216705567) (lf 69823216705567)) (lf 13503521126143666995278) (lf 13087522846)) (node (node (lf 105014166282383) (lf 13690830912) (lf 105014166282383) (lf 105014166282383)) (node (lf 130306155323589) (lf 130852622024760) (lf 130306155323589) (lf 130306155323589)) (lf 2089087) (lf 6443139139))) (node (node (node (lf 2483101701) (lf 1080962874132037656) (lf 2483101701) (lf 2483101701)) (node (lf 12684992677) (lf 131948912312392) (lf 12684992677) (lf 12684992677)) (lf 2056395) (lf 3359031)) (node (node (lf 42333143932939) (lf 112155823800348) (lf 42333143932939) (lf 42333143932939)) (node (lf 35737953558581) (lf 87970325921804) (lf 35737953558581) (lf 35737953558581)) (lf 16040911015) (lf 3482023)) (node (node (lf 15944596496403) (lf 774711499179786280) (lf 15944596496403) (lf 15944596496403)) (node (lf 614467) (lf 1071938082557067284) (lf 614467) (lf 614467)) (lf 1657386792662138960) (lf 12214255651)) (node (node (lf 1351843) (lf 139651802185806) (lf 1351843) (lf 1351843)) (node (lf 61028331806735) (lf 10738368616) (lf 61028331806735) (lf 61028331806735)) (lf 3219847) (lf 927820693310242832))) (node (node (node (lf 13221666949) (lf 1080976068271767576) (lf 13221666949) (lf 13221666949)) (node (lf 16107536528) (lf 7674485120582419595272) (lf 16107536528) (lf 16107536528)) (lf 16913244364) (lf 3178821)) (node (node (lf 7527046280383705464964) (lf 94568603549726) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11585104749883086422042) (lf 76972793724940) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 16846266603) (lf 3383707)) (node (node (lf 2080579607) (lf 94564443127852) (lf 2080579607) (lf 2080579607)) (node (lf 57729796874309) (lf 1062939682751217700) (lf 57729796874309) (lf 57729796874309)) (lf 112434676543674628493180980) (lf 16107724912)) (node (node (lf 8412526040113556504708) (lf 98962489638964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535523156041) (lf 1062940778772758566) (lf 44535523156041) (lf 44535523156041)) (lf 3293453) (lf 837748699823554576))) (node (node (node (lf 40133852274697) (lf 11543085084) (lf 40133852274697) (lf 40133852274697)) (node (lf 1482805) (lf 7231862342004387381256) (lf 1482805) (lf 1482805)) (lf 1990885) (lf 3391829)) (node (node (lf 927820697673220230) (lf 810734799982854174) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 139100906021037) (lf 882793497424855054) (lf 139100906021037) (lf 139100906021037)) (lf 139104127639757) (lf 139651063988248)) (node (node (lf 10671579283) (lf 113261912113206) (lf 10671579283) (lf 10671579283)) (node (lf 59928551710733) (lf 882798996190953514) (lf 59928551710733) (lf 59928551710733)) (lf 17114816699) (lf 1080971125435793466)) (node (node (lf 57727112241161) (lf 102259413745722) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750363153) (lf 855787295239290930) (lf 53331750363153) (lf 53331750363153)) (lf 3440925) (lf 139646432673816)))) (node (node (node (node (lf 1597573) (lf 589848) (lf 1597573) (lf 1597573)) (node (lf 1053944578863022218) (lf 138546787188800) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 12618104422855913029654) (lf 130854501073000) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 3326247)) (node (node (lf 9597722763) (lf 1135007169977434140) (lf 9597722763) (lf 9597722763)) (node (lf 1499191) (lf 7674728314962298044424) (lf 1499191) (lf 1499191)) (lf 7852564517) (lf 3228009)) (node (node (lf 14026940557) (lf 86867861733406) (lf 14026940557) (lf 14026940557)) (node (lf 140200551866551) (lf 882793497827508244) (lf 140200551866551) (lf 140200551866551)) (lf 1144046262788374758) (lf 107212987498526)) (node (node (lf 104464343359630) (lf 16107044928) (lf 104464343359630) (lf 104464343359630)) (node (lf 130306155323533) (lf 114361827065936) (lf 130306155323533) (lf 130306155323533)) (lf 14093884494345342271550) (lf 138551552344160))) (node (node (node (lf 4630618117) (lf 100062001020952) (lf 4630618117) (lf 4630618117)) (node (lf 15906349229) (lf 139646433230932) (lf 15906349229) (lf 15906349229)) (lf 1810525) (lf 3359035)) (node (node (lf 42334217707533) (lf 131948912214044) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772715033) (lf 87970326315020) (lf 31339772715033) (lf 31339772715033)) (lf 13282160193960349040680) (lf 3277173)) (node (node (lf 46731190542357) (lf 918826688061112360) (lf 46731190542357) (lf 46731190542357)) (node (lf 46734412161093) (lf 103364026073108) (lf 46734412161093) (lf 46734412161093)) (lf 1974509) (lf 1597504)) (node (node (lf 1351717) (lf 17046683732) (lf 1351717) (lf 1351717)) (node (lf 100948774286038799349235726) (lf 765702100364902436) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3293443) (lf 6862900443329807499280))) (node (node (node (lf 1006706695) (lf 138546787287064) (lf 1006706695) (lf 1006706695)) (node (lf 32439284441139) (lf 747685508200841224) (lf 32439284441139) (lf 32439284441139)) (lf 778271) (lf 3293509)) (node (node (lf 1171471) (lf 100066161770526) (lf 1171471) (lf 1171471)) (node (lf 138001528627387) (lf 103363489103884) (lf 138001528627387) (lf 138001528627387)) (lf 16040943819) (lf 1597475)) (node (node (lf 31337759285257) (lf 12080119860) (lf 31337759285257) (lf 31337759285257)) (node (lf 12101532530700077023300) (lf 801732003874881574) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 8523800631) (lf 17047249022)) (node (node (lf 100616656707719) (lf 1144013269855109172) (lf 100616656707719) (lf 100616656707719)) (node (lf 62127843434569) (lf 1062952877293404198) (lf 62127843434569) (lf 62127843434569)) (lf 3375377) (lf 9372080975723843518480))) (node (node (node (lf 79791760605864921497911300) (lf 524316) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 64324987412517) (lf 7674593206973476683784) (lf 64324987412517) (lf 64324987412517)) (lf 1990887) (lf 3359067)) (node (node (lf 9346855575561) (lf 819741999237611550) (lf 9346855575561) (lf 9346855575561)) (node (lf 138551150198956) (lf 846767998940528654) (lf 138551150198956) (lf 138551150198956)) (lf 139104127393965) (lf 100066497314844)) (node (node (lf 12550627467) (lf 138550679928886) (lf 12550627467) (lf 12550627467)) (node (lf 59928551661581) (lf 93469226729514) (lf 59928551661581) (lf 59928551661581)) (lf 1711436586065756268) (lf 138551552344128)) (node (node (lf 57728185999369) (lf 1144016568389730362) (lf 57728185999369) (lf 57728185999369)) (node (lf 132505178595533) (lf 114361826410552) (lf 132505178595533) (lf 132505178595533)) (lf 3359007) (lf 837756396002066456)))) (node (node (node (node (lf 1204363) (lf 16107044888) (lf 1204363) (lf 1204363)) (node (lf 59926403964941) (lf 113256140750912) (lf 59926403964941) (lf 59926403964941)) (lf 1007699) (lf 3260715)) (node (node (lf 10403045515) (lf 1135009369000722460) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930791) (lf 8781587002582412951560) (lf 34638441930791) (lf 34638441930791)) (lf 15369543845) (lf 3178861)) (node (node (lf 7674566190327676371080) (lf 1080950779504492574) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 139650796044470) (lf 1071944682177413140) (lf 139650796044470) (lf 139650796044470)) (lf 1974385) (lf 107212987596830)) (node (node (lf 1319070) (lf 13825065032) (lf 1319070) (lf 1319070)) (node (lf 130306960629901) (lf 12617777268) (lf 130306960629901) (lf 130306960629901)) (lf 140204511707326) (lf 711647907975200784))) (node (node (node (lf 9463472261) (lf 918836583665713176) (lf 9463472261) (lf 9463472261)) (node (lf 8707709974640019669132) (lf 90170691575844) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510321693) (lf 3244351)) (node (node (lf 81000834017446539126980612) (lf 1144052852273938460) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737953443865) (lf 846766899294666764) (lf 35737953443865) (lf 35737953443865)) (lf 13282160193960214593576) (lf 3187075)) (node (node (lf 83417800140907063963435012) (lf 1134999473396383784) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97926681115943859833552900) (lf 765702107344224292) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16779206834) (lf 688163)) (node (node (lf 88255274414891845003001860) (lf 139654083887216) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131405666967695) (lf 1062939679261130788) (lf 131405666967695) (lf 131405666967695)) (lf 3178761) (lf 92368640737296))) (node (node (node (lf 2617368583) (lf 1135039055815114776) (lf 2617368583) (lf 2617368583)) (node (lf 92487031319405306755432466) (lf 103364831543304) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 193520556818512) (lf 3391821)) (node (node (lf 9961376916589078724614) (lf 112160789856286) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103916399583387) (lf 936825695286984716) (lf 103916399583387) (lf 103916399583387)) (lf 1941613) (lf 107212987154456)) (node (node (lf 1261038683667202056) (lf 12080382004) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 7181295691) (lf 936839992696242214) (lf 7181295691) (lf 7181295691)) (lf 8389615675) (lf 918841538581725238)) (node (node (lf 1035920284480454790) (lf 918834384642506806) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62127843434513) (lf 1062942977796014122) (lf 62127843434513) (lf 62127843434513)) (lf 3277077) (lf 229400))) (node (node (node (lf 92918464454791) (lf 688156) (lf 92918464454791) (lf 92918464454791)) (node (lf 64325255864341) (lf 7674611221371986198536) (lf 64325255864341) (lf 64325255864341)) (lf 1925283) (lf 3408225)) (node (node (lf 1225023080250851340) (lf 837756396404949022) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 35738356244535) (lf 936852086116188174) (lf 35738356244535) (lf 35738356244535)) (lf 9298240007368015970476) (lf 13086818332)) (node (node (lf 1279072873654468620) (lf 112162668904506) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 100344827939109294114947084) (lf 936846589766008882) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980599021) (lf 13086916680)) (node (node (lf 11342749833) (lf 102261024522298) (lf 11342749833) (lf 11342749833)) (node (lf 1080978823360118928) (lf 1062957271447273528) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3522847) (lf 1134993975837704216))))) (node (node (node (node (node (lf 155653) (lf 92365419511832) (lf 155653) (lf 155653)) (node (lf 90068884532266470469812234) (lf 1144016568389992506) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135043605) (lf 936856487249707076) (lf 64327135043605) (lf 64327135043605)) (lf 3309861)) (node (node (lf 92368641532038) (lf 819754091852234780) (lf 92368641532038) (lf 92368641532038)) (node (lf 103915996881045) (lf 1062924286098341896) (lf 103915996881045) (lf 103915996881045)) (lf 7852597349) (lf 3539297)) (node (node (lf 88520417992841) (lf 837756398552432670) (lf 88520417992841) (lf 88520417992841)) (node (lf 69823350956063) (lf 738678309751390228) (lf 69823350956063) (lf 69823350956063)) (lf 69826438324303) (lf 138551552344092)) (node (node (lf 10551960982613777399822) (lf 138550948364346) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 112713566560397) (lf 114359947362360) (lf 112713566560397) (lf 112713566560397)) (lf 16980353213) (lf 1135019269370642508))) (node (node (node (lf 1089541) (lf 918833285130780696) (lf 1089541) (lf 1089541)) (node (lf 11611234445) (lf 131948912312384) (lf 11611234445) (lf 11611234445)) (lf 1810635) (lf 3227955)) (node (node (lf 7453250302387237781643) (lf 112155286896668) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12752183474) (lf 747685508469276684) (lf 12752183474) (lf 12752183474)) (lf 7047274535) (lf 3342703)) (node (node (lf 12013756563) (lf 6641602578033813061672) (lf 12013756563) (lf 12013756563)) (node (lf 21475369016) (lf 103364025581588) (lf 21475369016) (lf 21475369016)) (lf 13577312605488510992464) (lf 918841537642201128)) (node (node (lf 319523) (lf 13825212494) (lf 319523) (lf 319523)) (node (lf 8707854107422429315212) (lf 1062963872007028816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17047716080) (lf 1143993478645219344))) (node (node (node (lf 11074117765) (lf 1144016568389681176) (lf 11074117765) (lf 11074117765)) (node (lf 11544101008) (lf 7231754255613330292744) (lf 11544101008) (lf 11544101008)) (lf 6241755165) (lf 3506497)) (node (node (lf 112711552835717) (lf 756691605259616286) (lf 112711552835717) (lf 112711552835717)) (node (lf 32439015923739) (lf 846770197829599244) (lf 32439015923739) (lf 32439015923739)) (lf 7449960491) (lf 3506557)) (node (node (lf 98966046916740) (lf 11543412780) (lf 98966046916740) (lf 98966046916740)) (node (lf 1026932878448541828) (lf 882795697656070180) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 64328208916533) (lf 1597536)) (node (node (lf 6641602578041397330052) (lf 837768493180338228) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130855844044942) (lf 103365099814948) (lf 130855844044942) (lf 130855844044942)) (lf 3178765) (lf 9664364560))) (node (node (node (lf 1122313) (lf 11274616860) (lf 1122313) (lf 1122313)) (node (lf 8929043885775664726162) (lf 6125057697579801018376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 106994141370981130044981282) (lf 3211601)) (node (node (lf 113810124955787) (lf 139648580960286) (lf 113810124955787) (lf 113810124955787)) (node (lf 9224227823600260169882) (lf 747685508603494414) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 110016824881924623630630988) (lf 13086752792)) (node (node (lf 3959660571) (lf 12214337590) (lf 3959660571) (lf 3959660571)) (node (lf 13893197963) (lf 93469226237994) (lf 13893197963) (lf 13893197963)) (lf 16980599027) (lf 102259078201402)) (node (node (lf 57727112241189) (lf 1144014369366638646) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750395921) (lf 1071960076816597034) (lf 53331750395921) (lf 53331750395921)) (lf 3522841) (lf 5637373976)))) (node (node (node (node (lf 1138821) (lf 12214255640) (lf 1138821) (lf 1138821)) (node (lf 1053944578930204834) (lf 113254932742208) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 974919) (lf 1062963873886077008) (lf 974919) (lf 974919)) (lf 3227943)) (node (node (lf 2885787659) (lf 837769590141796380) (lf 2885787659) (lf 2885787659)) (node (lf 99517749035156) (lf 1062952875280138248) (lf 99517749035156) (lf 99517749035156)) (lf 7315693637) (lf 3309923)) (node (node (lf 14026940559) (lf 86867056263198) (lf 14026940559) (lf 14026940559)) (node (lf 69823216672799) (lf 87970862792724) (lf 69823216672799) (lf 69823216672799)) (lf 132507192058063) (lf 837756396002107422)) (node (node (lf 87971601793166) (lf 13825065024) (lf 87971601793166) (lf 87971601793166)) (node (lf 114912724033677) (lf 10738368568) (lf 114912724033677) (lf 114912724033677)) (lf 14093884496544902529118) (lf 13087014996))) (node (node (node (lf 4630585349) (lf 1135006070465789976) (lf 4630585349) (lf 4630585349)) (node (lf 11611185293) (lf 1135019264605683788) (lf 11611185293) (lf 11611185293)) (lf 1663131) (lf 3178809)) (node (node (lf 15944059559941) (lf 112156629106716) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339772813337) (lf 103364831576076) (lf 31339772813337) (lf 31339772813337)) (lf 62129454227529) (lf 3506545)) (node (node (lf 46731190509587) (lf 9371720700947792756776) (lf 46731190509587) (lf 46731190509587)) (node (lf 1614019) (lf 855787293226024980) (lf 1614019) (lf 1614019)) (lf 1657386792527921232) (lf 13087719478)) (node (node (lf 1368227) (lf 786516) (lf 1368227) (lf 1368227)) (node (lf 61028197556239) (lf 129753110446188) (lf 61028197556239) (lf 61028197556239)) (lf 3227907) (lf 6346391609265000529936))) (node (node (node (lf 13221798021) (lf 1135019264605519896) (lf 13221798021) (lf 13221798021)) (node (lf 16107503760) (lf 720657313366704136) (lf 16107503760) (lf 16107503760)) (lf 794719) (lf 3195205)) (node (node (lf 918828891648401546) (lf 6715389548831227346974) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 94905178124557991190806554) (lf 1062926485121597452) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 15906726091) (lf 3408255)) (node (node (lf 1677910023) (lf 1144008871808499756) (lf 1677910023) (lf 1677910023)) (node (lf 44535120437257) (lf 1071946882005975076) (lf 44535120437257) (lf 44535120437257)) (lf 13724936101521842143284) (lf 16912449571)) (node (node (lf 10847144912192706764834) (lf 1080962874132299828) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 53331750412365) (lf 882808892198256678) (lf 53331750412365) (lf 53331750412365)) (lf 3162383) (lf 927820693310537744))) (node (node (node (lf 40134926082057) (lf 12080021532) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339638579237) (lf 7674584199774221926408) (lf 31339638579237) (lf 31339638579237)) (lf 1876163) (lf 3424597)) (node (node (lf 927828394321764490) (lf 810734800788160542) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 103916332548268) (lf 936836692953399310) (lf 103916332548268) (lf 103916332548268)) (lf 139104396091597) (lf 107212987154460)) (node (node (lf 10671579275) (lf 12214501430) (lf 10671579275) (lf 10671579275)) (node (lf 59928820162629) (lf 936842191719497770) (lf 59928820162629) (lf 59928820162629)) (lf 16846250171) (lf 1135014320964337722)) (node (node (lf 31338833158153) (lf 918836583665762362) (lf 31338833158153) (lf 31338833158153)) (node (lf 62127843385361) (lf 1062952878098710578) (lf 62127843385361) (lf 62127843385361)) (lf 3473693) (lf 10603446296)))) (node (node (node (node (lf 1138823) (lf 13825064984) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 139646433034304) (lf 1417261) (lf 1417261)) (node (lf 761931) (lf 1071986466303623276) (lf 761931) (lf 761931)) (lf 3162411)) (node (node (lf 10403029131) (lf 102258876825628) (lf 10403029131) (lf 10403029131)) (node (lf 34638441930803) (lf 882780301540491272) (lf 34638441930803) (lf 34638441930803)) (lf 6778560549) (lf 3260777)) (node (node (lf 10805715081) (lf 1080950779504394270) (lf 10805715081) (lf 10805715081)) (node (lf 140200551866527) (lf 936836693356052500) (lf 140200551866527) (lf 140200551866527)) (lf 1080995317913796814) (lf 918841536971112478)) (node (node (lf 104464276209806) (lf 16912449600) (lf 104464276209806) (lf 104464276209806)) (node (lf 130306960629957) (lf 12617777256) (lf 130306960629957) (lf 130306960629957)) (lf 17114816751) (lf 139651063988320))) (node (node (node (lf 2483200005) (lf 1135007169977434136) (lf 2483200005) (lf 2483200005)) (node (lf 15906218125) (lf 1144046255204073556) (lf 15906218125) (lf 15906218125)) (lf 6510321749) (lf 3391803)) (node (node (lf 42334217805837) (lf 138546787287068) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737953542185) (lf 1062937482385784844) (lf 35737953542185) (lf 35737953542185)) (lf 108807456308923179341512744) (lf 3309941)) (node (node (lf 46732801155093) (lf 92365419708456) (lf 46732801155093) (lf 46732801155093)) (node (lf 55530505183301) (lf 7674728321559367811092) (lf 55530505183301) (lf 55530505183301)) (lf 16175177937) (lf 1597512)) (node (node (lf 88253503491431971867082756) (lf 16107044960) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100949364644900102929465358) (lf 846770199440212004) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3318163) (lf 711647910256951312))) (node (node (node (lf 1543577607) (lf 139646433132568) (lf 1543577607) (lf 1543577607)) (node (lf 92484965266054652776169490) (lf 765699906710355976) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 1585320401457348688) (lf 3342661)) (node (node (lf 43432789811215) (lf 102265185058846) (lf 43432789811215) (lf 43432789811215)) (node (lf 103916399648939) (lf 1062952875548573708) (lf 103916399648939) (lf 103916399648939)) (lf 16040943787) (lf 13087408144)) (node (node (lf 1261021641035644936) (lf 112162266251316) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12101424440460528091144) (lf 91270202982438) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 2056315) (lf 1135006070465789987)) (node (node (lf 127005875314855) (lf 9372080995515052818484) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535523123217) (lf 103365501976618) (lf 44535523123217) (lf 44535523123217)) (lf 3457297) (lf 86863432089624))) (node (node (node (lf 79791760605869319544422404) (lf 589852) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 64324987412501) (lf 747672311913824264) (lf 64324987412501) (lf 64324987412501)) (lf 1892547) (lf 3391835)) (node (node (lf 44531361898509) (lf 819742000042917918) (lf 44531361898509) (lf 44531361898509)) (node (lf 1135011022429913260) (lf 765690005736996878) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 9298240007368016167116) (lf 107214597963804)) (node (node (lf 1279038238836817932) (lf 139650191573046) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 100344827939109294114947140) (lf 97867272749106) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 1711436586065756252) (lf 139651063988288)) (node (node (lf 11342766245) (lf 102261024423994) (lf 11342766245) (lf 11342766245)) (node (lf 114912858316945) (lf 12617318456) (lf 114912858316945) (lf 114912858316945)) (lf 3408159) (lf 86865713807384)))) (node (node (node (node (lf 1597579) (lf 16912449560) (lf 1597579) (lf 1597579)) (node (lf 59926403915789) (lf 1080977167783411776) (lf 59926403915789) (lf 59926403915789)) (lf 1007691) (lf 3309867)) (node (node (lf 11476787339) (lf 112155286831132) (lf 11476787339) (lf 11476787339)) (node (lf 93696104730989123407855638) (lf 936823497069035528) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1892455) (lf 3244397)) (node (node (lf 1204243) (lf 1134993975838244894) (lf 1204243) (lf 1204243)) (node (lf 139650796044446) (lf 87970863284244) (lf 139650796044446) (lf 139650796044446)) (lf 62129856946281) (lf 1080971123556745246)) (node (node (lf 10805821584) (lf 786504) (lf 10805821584) (lf 10805821584)) (node (lf 8707854109071898132676) (lf 936856485370658884) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2089213) (lf 9663873040))) (node (node (node (lf 10000343173) (lf 102260219002904) (lf 10000343173) (lf 10000343173)) (node (lf 11611218065) (lf 90170691674148) (lf 11611218065) (lf 11611218065)) (lf 6241820749) (lf 3350935)) (node (node (lf 81000834017453136196747268) (lf 6641584558137745408030) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11511025036863824265240) (lf 7231862344203410636812) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1925227) (lf 3219847)) (node (node (lf 83418980840614172431630340) (lf 1144006672785342504) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 125358017388738) (lf 801730904363253796) (lf 125358017388738) (lf 125358017388738)) (lf 68727329415253) (lf 688195)) (node (node (lf 88255274414894044026257412) (lf 139654889193596) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 131405532717199) (lf 936852087592583204) (lf 131405532717199) (lf 131405532717199)) (lf 3211529) (lf 7600815242275805528080))) (node (node (node (lf 9597689991) (lf 1144052852273938456) (lf 9597689991) (lf 9597689991)) (node (lf 102816619602099) (lf 882793497022201864) (lf 102816619602099) (lf 102816619602099)) (lf 843877) (lf 3457357)) (node (node (lf 9961593089371192508422) (lf 10603888670) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 105015911276715) (lf 8707800028486463782924) (lf 105015911276715) (lf 105015911276715)) (lf 68727060930637) (lf 286744)) (node (node (lf 1269787) (lf 131953475846196) (lf 1269787) (lf 1269787)) (node (lf 99740291179273090748661770) (lf 91270203375654) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8523833459) (lf 107214598209590)) (node (node (lf 1035927981061849222) (lf 1135007169977516086) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750395977) (lf 882808892466692138) (lf 53331750395977) (lf 53331750395977)) (lf 3293461) (lf 98959536390168))) (node (node (node (lf 756683911430455428) (lf 786460) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 64324987297813) (lf 7674647250169005228040) (lf 64324987297813) (lf 64324987297813)) (lf 1990851) (lf 3440993)) (node (node (lf 1225023080250851336) (lf 837756396941819934) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 35738356244511) (lf 103363623321614) (lf 35738356244511) (lf 35738356244511)) (lf 9298240007367613317292) (lf 10939432988)) (node (node (lf 1279072873654419468) (lf 113262180548666) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 100344827939109294114897932) (lf 97867273142322) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16980598973) (lf 138551552344136)) (node (node (lf 92919873962120) (lf 1080966172667183162) (lf 92919873962120) (lf 92919873962120)) (node (lf 131955422773392) (lf 129749620686904) (lf 131955422773392) (lf 131955422773392)) (lf 3178789) (lf 1144001175226662936))))) (node (node (node (node (node (lf 90119) (lf 11543085080) (lf 90119) (lf 90119)) (node (lf 10994736881380117200906) (lf 9298239979323086733370) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 12544200348022960848916) (lf 107764756840516) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3326245)) (node (node (lf 92368641532036) (lf 837768490630152220) (lf 92368641532036) (lf 92368641532036)) (node (lf 846776247694688404) (lf 882808890184990728) (lf 846776247694688404) (lf 846776247694688404)) (lf 7047258181) (lf 3162467)) (node (node (lf 9731956873) (lf 9297996769550045495326) (lf 9731956873) (lf 9731956873)) (node (lf 34638576148511) (lf 747685509006147604) (lf 34638576148511) (lf 34638576148511)) (lf 69826438291535) (lf 139651063988252)) (node (node (lf 10551960982613777367054) (lf 139650460008506) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 130305886871693) (lf 10738270264) (lf 130305886871693) (lf 130305886871693)) (lf 139104127525053) (lf 1144026468625399884))) (node (node (node (lf 872488965) (lf 98961684070424) (lf 872488965) (lf 872488965)) (node (lf 15906218155) (lf 1144052852273938496) (lf 15906218155) (lf 15906218155)) (lf 2056413) (lf 3277107)) (node (node (lf 1155085) (lf 113254932742172) (lf 1155085) (lf 1155085)) (node (lf 12282380454) (lf 765699906978791436) (lf 12282380454) (lf 12282380454)) (lf 7449927719) (lf 3408241)) (node (node (lf 97866870849683) (lf 6715389554328785485864) (lf 97866870849683) (lf 97866870849683)) (node (lf 1597507) (lf 936830091722686484) (lf 1597507) (lf 1597507)) (lf 1657386792662171752) (lf 1144021519011135528)) (node (node (lf 352291) (lf 131955220676686) (lf 352291) (lf 352291)) (node (lf 8707854109071898083468) (lf 114359947657296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3162371) (lf 9663905808))) (node (node (node (lf 13221601413) (lf 139646432968728) (lf 13221601413) (lf 13221601413)) (node (lf 16107536552) (lf 7674476113383164837896) (lf 16107536552) (lf 16107536552)) (lf 8389369885) (lf 3522881)) (node (node (lf 774698310208405636) (lf 9297915704756752678942) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11585104751532957909018) (lf 103363488710668) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 7181262891) (lf 3539325)) (node (node (lf 12080816260) (lf 11543511084) (lf 12080816260) (lf 12080816260)) (node (lf 5302198343) (lf 936838893184614436) (lf 5302198343) (lf 5302198343)) (lf 13724936101522781798452) (lf 16107044899)) (node (node (lf 8412526040113757855906) (lf 98961684168756) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130855776895118) (lf 765703199876530214) (lf 130855776895118) (lf 130855776895118)) (lf 3195149) (lf 9371756716550672252944))) (node (node (node (lf 13745036271623) (lf 92363272028188) (lf 13745036271623) (lf 13745036271623)) (node (lf 8929061900174174208146) (lf 738665109437841416) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1892581) (lf 3293521)) (node (node (lf 711647915559436422) (lf 6715425577628246376478) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916399665325) (lf 765699907113009166) (lf 103916399665325) (lf 103916399665325)) (lf 110016382146554406048989228) (lf 13086818328)) (node (node (lf 2080595987) (lf 12214403126) (lf 2080595987) (lf 2080595987)) (node (lf 8634004080183119200394) (lf 103365502828586) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16980598971) (lf 918841538850160698)) (node (node (lf 31338833174537) (lf 1135007169977778230) (lf 31338833174537) (lf 31338833174537)) (node (lf 62127843418129) (lf 103366038847538) (lf 62127843418129) (lf 62127843418129)) (lf 3375389) (lf 131948911755288)))) (node (node (node (node (lf 1204357) (lf 12482723864) (lf 1204357) (lf 1204357)) (node (lf 1053936882281627786) (lf 6443040832) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 581655) (lf 1071971073140834384) (lf 581655) (lf 581655)) (lf 3260711)) (node (node (lf 5033271307) (lf 100059853537308) (lf 5033271307) (lf 5033271307)) (node (lf 846776247694688404) (lf 1071960074534895624) (lf 846776247694688404) (lf 846776247694688404)) (lf 7315693605) (lf 3178857)) (node (node (lf 9731940489) (lf 86867861635102) (lf 9731940489) (lf 9731940489)) (node (lf 11732696719070832541726) (lf 103364831641620) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 140203907735759) (lf 837756396606275614)) (node (node (lf 104464343359642) (lf 688192) (lf 104464343359642) (lf 104464343359642)) (node (lf 130306960662733) (lf 104466222415934) (lf 130306960662733) (lf 130306960662733)) (lf 14093884496544902398014) (lf 138551552344148))) (node (node (node (lf 1409392645) (lf 1144013269854748696) (lf 1409392645) (lf 1409392645)) (node (lf 15906218149) (lf 131948912312404) (lf 15906218149) (lf 15906218149)) (lf 2056347) (lf 3227961)) (node (node (lf 24740957921293) (lf 113255335444508) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737953558569) (lf 882793497290637324) (lf 35737953558569) (lf 35737953558569)) (lf 62129453998121) (lf 3178869)) (node (node (lf 15944596496389) (lf 11274813480) (lf 15944596496389) (lf 15944596496389)) (node (lf 1663171) (lf 936852086518841364) (lf 1663171) (lf 1663171)) (lf 16175194349) (lf 13087752250)) (node (node (lf 1400995) (lf 16107044948) (lf 1400995) (lf 1400995)) (node (lf 61028197523471) (lf 747687701855387684) (lf 61028197523471) (lf 61028197523471)) (lf 3252619) (lf 6641539514444890226704))) (node (node (node (lf 7231862348606289805445) (lf 6443139096) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131952939434128) (lf 7674512142180183867400) (lf 131952939434128) (lf 131952939434128)) (lf 778319) (lf 3227973)) (node (node (lf 918828891447050372) (lf 774706003769131038) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105016045559987) (lf 882808890453426188) (lf 105016045559987) (lf 105016045559987)) (lf 15906726059) (lf 3506559)) (node (node (lf 3691192343) (lf 100067638165556) (lf 3691192343) (lf 3691192343)) (node (lf 57729259970569) (lf 90170691846180) (lf 57729259970569) (lf 57729259970569)) (lf 8523800691) (lf 16912769148)) (node (node (lf 10847144904496058220550) (lf 1135006070466052148) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523155985) (lf 936852087726800934) (lf 44535523155985) (lf 44535523155985)) (lf 3293455) (lf 1134986279256588304))) (node (node (node (lf 79790579942186610048679940) (lf 12214255644) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339638579221) (lf 738665112659066888) (lf 31339638579221) (lf 31339638579221)) (lf 1876131) (lf 3490133)) (node (node (lf 927828394321764486) (lf 9371756724247253647390) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1135011022429913260) (lf 87970460631054) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 132507057627309) (lf 1335324)) (node (node (lf 12550660251) (lf 12214599734) (lf 12550660251) (lf 12550660251)) (node (lf 44535388872717) (lf 93469226631210) (lf 44535388872717) (lf 44535388872717)) (lf 2072701) (lf 13086818368)) (node (node (lf 57728185999397) (lf 927843783054721082) (lf 57728185999397) (lf 57728185999397)) (node (lf 62128917192721) (lf 1062947376379822130) (lf 62128917192721) (lf 62128917192721)) (lf 3490077) (lf 810734797835190296)))) (node (node (node (node (lf 1204359) (lf 688152) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 112156629106752) (lf 24741897609229) (lf 24741897609229)) (node (lf 1007709) (lf 129754989494380) (lf 1007709) (lf 1007709)) (lf 3195179)) (node (node (lf 11476770955) (lf 102259413696540) (lf 11476770955) (lf 11476770955)) (node (lf 31339772796967) (lf 936823496263729160) (lf 31339772796967) (lf 31339772796967)) (lf 15906676933) (lf 3309929)) (node (node (lf 14026940553) (lf 1134993975838146590) (lf 14026940553) (lf 14026940553)) (node (lf 140200551833759) (lf 87970863185940) (lf 140200551833759) (lf 140200551833759)) (lf 1144046262788374734) (lf 86867056025630)) (node (node (lf 10805821584) (lf 17046683712) (lf 10805821584) (lf 10805821584)) (node (lf 121509793800333) (lf 129754989854828) (lf 121509793800333) (lf 121509793800333)) (lf 17114816703) (lf 1135039060579942512))) (node (node (node (lf 4630683653) (lf 1144014369366392856) (lf 4630683653) (lf 4630683653)) (node (lf 103915460010125) (lf 1144052852273938516) (lf 103915460010125) (lf 103915460010125)) (lf 6510321741) (lf 3506491)) (node (node (lf 80999653353768227677749252) (lf 138546787385372) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737953542169) (lf 87970326413324) (lf 35737953542169) (lf 35737953542169)) (lf 13282128667113555558440) (lf 3252619)) (node (node (lf 46731190509573) (lf 1134999473396121640) (lf 46731190509573) (lf 46731190509573)) (node (lf 97926681079912863791333380) (lf 1062930883705405460) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1974481) (lf 13691805772)) (node (node (lf 88255274414894044227608610) (lf 16912449632) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 100949364644900102929432590) (lf 103365099323428) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3326211) (lf 711647912404434960))) (node (node (node (lf 2617319431) (lf 138546787385368) (lf 2617319431) (lf 2617319431)) (node (lf 92487031319406406334308386) (lf 801728703729385480) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 1585320401457348688) (lf 3424585)) (node (node (lf 43432789794827) (lf 10603724830) (lf 43432789794827) (lf 43432789794827)) (node (lf 103916399648923) (lf 1071960074803331084) (lf 103916399648923) (lf 103916399648923)) (lf 16846250155) (lf 86863767650328)) (node (node (lf 1261038683667218452) (lf 113261777895476) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12101532530700077023240) (lf 103365234393126) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 8523849851) (lf 1135006070465912884)) (node (node (lf 819747502366670982) (lf 837769592691966006) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 62128917192783) (lf 882798990016839722) (lf 62128917192783) (lf 62128917192783)) (lf 3522833) (lf 92361661317144))) (node (node (node (lf 79791760605869320014209030) (lf 13690830876) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31339638464533) (lf 765686707202113544) (lf 31339638464533) (lf 31339638464533)) (lf 1990891) (lf 3318163)) (node (node (lf 44531361898505) (lf 9297978755151535980574) (lf 44531361898505) (lf 44531361898505)) (node (lf 138551150149804) (lf 846770197963816974) (lf 138551150149804) (lf 138551150149804)) (lf 9298240007368016167084) (lf 107214866432028)) (node (node (lf 10478164980977407000588) (lf 12482773050) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100344237589254090412032012) (lf 103366039699506) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1711436586065690716) (lf 112163272884296)) (node (node (lf 92919941079177) (lf 1135009369000837178) (lf 92919941079177) (lf 92919941079177)) (node (lf 132505178595473) (lf 129754989428792) (lf 132505178595473) (lf 132505178595473)) (lf 3473695) (lf 86867055984664)))) (node (node (node (node (lf 1335443) (lf 17046683672) (lf 1335443) (lf 1335443)) (node (lf 1351139264859242508) (lf 131948912214080) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 614427) (lf 3391789)) (node (node (lf 13624270987) (lf 5637668892) (lf 13624270987) (lf 13624270987)) (node (lf 93696104730989123407757334) (lf 846754804666581004) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7449944167) (lf 3309933)) (node (node (lf 3422724115) (lf 1144001175227203614) (lf 3422724115) (lf 3422724115)) (node (lf 175926223028280) (lf 846766899831537684) (lf 175926223028280) (lf 175926223028280)) (lf 62129856946257) (lf 1135014319085289502)) (node (node (lf 10805821584) (lf 13690896460) (lf 10805821584) (lf 10805821584)) (node (lf 8117504253868195217548) (lf 107762877792324) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 17114833137) (lf 819734300642705424))) (node (node (node (lf 11074084997) (lf 102261024309272) (lf 11074084997) (lf 11074084997)) (node (lf 16174653609) (lf 720652915320127496) (lf 16174653609) (lf 16174653609)) (lf 8389369941) (lf 3375425)) (node (node (lf 112709673787531) (lf 6715371534432717832222) (lf 112709673787531) (lf 112709673787531)) (node (lf 11511056563710483300376) (lf 747674507715854348) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 7449976939) (lf 3391869)) (node (node (lf 98966046916740) (lf 98967589650476) (lf 98966046916740) (lf 98966046916740)) (node (lf 112163408068740) (lf 90170691354660) (lf 112163408068740) (lf 112163408068740)) (lf 64329148440629) (lf 1597524)) (node (node (lf 99517413531813) (lf 7527091336166825705524) (lf 99517413531813) (lf 99517413531813)) (node (lf 130855844045002) (lf 103365099716644) (lf 130855844045002) (lf 130855844045002)) (lf 3227913) (lf 100065222246416))) (node (node (node (lf 11208302727) (lf 10603446300) (lf 11208302727) (lf 11208302727)) (node (lf 133602945179827) (lf 936836692550746120) (lf 133602945179827) (lf 133602945179827)) (lf 876645) (lf 3490125)) (node (node (lf 113809185431691) (lf 10603986974) (lf 113809185431691) (lf 113809185431691)) (node (lf 9224227824150620029082) (lf 8781587004781436207116) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 68727060930605) (lf 548888)) (node (node (lf 2080612379) (lf 138550545711156) (lf 2080612379) (lf 2080612379)) (node (lf 13893214411) (lf 1062940782262845478) (lf 13893214411) (lf 13893214411)) (lf 8523833451) (lf 1135014320695902262)) (node (node (lf 1384489) (lf 1144014369366474806) (lf 1384489) (lf 1384489)) (node (lf 62127843418185) (lf 936852087995236394) (lf 62127843418185) (lf 62127843418185)) (lf 3375385) (lf 100059182235672))) (node (node (node (lf 79174032212100) (lf 16107044892) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915996995749) (lf 103363220275208) (lf 103915996995749) (lf 103915996995749)) (lf 8929278100447367282850) (lf 3473761)) (node (node (lf 1225023080250834952) (lf 7527109338470707314718) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 69823350956091) (lf 1062952875682791438) (lf 69823350956091) (lf 69823350956091)) (lf 1957999) (lf 13086916636)) (node (node (lf 1302559) (lf 12482936890) (lf 1302559) (lf 1302559)) (node (lf 114912724082885) (lf 1062947379332612146) (lf 114912724082885) (lf 114912724082885)) (lf 139105067180221) (lf 139651063988296)) (node (node (lf 10994520700901422022666) (lf 1135009369000935482) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 131955422757008) (lf 129750157590584) (lf 131955422757008) (lf 131955422757008)) (lf 3195173) (lf 774711497837576216))))))
set_option maxRecDepth 524288 in
private def p18829 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86410e8a7b08e6291a642ca8118eb070c30b8a6c85eb2a040e18a6d034608545448223046608c453d8a99148e123c2618031011a2a5c0f782f50371185e13c8a9c88c31314641445d80b6068c30b81cf08ba11840db8c751905185e0d186090c161aec35e85fd0c2e06dc22f8c838122080a640c53104990bd617a85fc98ff068c0f081cc98fb02741074c7b86520dcc19d4c7986d202ea631cc6301cd31de2188099070a033a54aca95152531d631185fc98e719dc32944cd838629b410b84cc8997119c2654c7181e202da637c62d0bf90e6e1c3839b086131b60918c6b808604fa239c09704150ce61948405067109a60d8801500360774239826883ff1854304820103fe118400381ce8d271adc3494c67899213da632c0510045171e35e85c68b4f169c0044c638316297a2c3c4d7086115fe2c3857f0131317e35886bd0d2118861948491080a0cea1cac1ab00920a140e54383872a0e0c21845e58d7618822dcc5b90bc931762cc831a8d6b10ac1d145b58b6a1ad21a2c32d0689316e3288c4f8d461aca34dc5390b6319442d886b30a9108de0d58045046e07122d4c06103b50bd62d482f48c5b1aec304460d8d36139a2d7c5af0c1913366288a7a8997166428943a78996133421842618d1e12ca0e1ca81074e293c62781c284ab182c0ebc6bd0c2d070e1d38a4f18b606ac13081f518b22a4c63581c3152209540e4800b03ae0a4c1508a9714fa121c08f8a9d080a14e431682588387098463581f50386319c6314255874e293c54e8c5b04c207d462c8c5f0902119c4a48a7b18d6070c5498037065206ac0ec81db00a20184525809104aa317454882a114fa047c29c80090a9231942d3425585260e9c5278a9d04c207d462f848118d6070c6318a91054209524a4c1f5035631a40e4846708d22522635c1f50386316c0d581a7035229ec53e8c690392119c23481d904ba0832634c00b001a076c238820e98cf07d40e18c5b03560b0462e8a7b041a082c234800d039131761618c5c8387316c62c8a930356071c0e181c498cb1aec3574c639502318c14a8c5d98ba29f2631c3a718b609840fa8c59152631745278a9d080a124412aca7d0a720954316c6210b521abc2a44627899e083a130c2611539095608f825489a716c431344258c421aec316426194e6316c540842514fa134c149829b152209845444c618c461712130c1ab04fe09821a0c32d009a126c1a04c5f880a2a4c2eec32d009a126c1a145ab81e2092a269ca73084a29f41d38a4f18b606ac26984050b55134e5398c5b084a29f40d584d30b572a4c026849b18ba072a269c4d3152e129462d848503be109453e85dd0a3612cc34885ab0d6215342b78a8904fe0bda2eec3a7149e00dc2698a97094a316c0ef81a50bba16a430481cc8bbb0ca4242864b0d1e1abc19d84b30a9a0da426e856f0bb9134e1d38a4f18b62a0462c8a930652124401b8405152e12940f48c5f0a9a15bc26986090b52192c347833b09660da428d84dd0bbb13ec54c44d3950207a40d284d300b6292c52f8109048916d62da85dc98bf07a425286b10b561a44259851b048d317613f8a888c471aec30a4425834a0e9c5278c5b1502047c29c829704b218842d486af084a31645498491080a1522212cc5b15020a5c0d28539074e293c08f82590c4616ac30586210b521a3c0ef8a97090a129426984b300b6297c28d8a4b0212092a1d3cc5b035601241d38a99093210940e54c4b8d7a188a1d3c425074e291c0248c5b189531360918144989726fc0638abd8222297a4dfc01b02890e9e26d804918b606ac05383a714f610940e581c5189a11ac24d81f515260e84544837318962a045398a7d052e0a9c4df494983b6005410743a784360e9c212c28515110e9e05384db0092316c54081ab03960714235849b03ea2a4c54e837315120e844a4827114fa048c55e8267059e0aa21d0c3a7084a0e8262dc22b1511193e1b083a28b9719dc2e544e98b921adc32742f58c2a080a0e1c049149e01145238025001a0ca40d58469090212640e18a99153a0dcc202833b0c96193c2d485af0c2a1a741078a7b034e130c046821b040a13a4160856f05ea2a2262cc1ab009a126c0e44c578d3a315635b8600837b123c01a81bc98a713640518210989b31345278c4f1501314616a8a88989f09ec54e4c4d8092072c2358a81153a09c45448a7d18970b540918266989313541074c4789ce13f630a86bb0d350986167826104c6003c23581ca89f713ec23484fc988b069c02d81ce81df1b2c2f940ed81da00540774c4380ae12940e74a95865200e419d8337152a0d2c2028a4e952b2a741a58a94988311fc28684f8987f14dc1264c3d812e08940634c3b89aa145261cc4d7041d134e25281d089a3134c2688430986f19ec25dc6c10cd512e625d845d097102960b680a4986b19b435c85ea986710ec0bb8457186317a4617c6c10cf50dde1ac837688171044205858e8a330d7c1ce45178a3211c428b4c2d8be61b2c2ef4c2b8bf21a0c3674c2982ca0b1a613c4d90861199632686bd0cc913ae27584f108fd308e229815f184530960b7818e98470c0460e4c218a42147c6084c1f889a10d422c4c1d82a2060a60dc44d07de116a04cc095013210c255ec12304c929ae0d181b8948b29ac018802b148929ae55e802714d5) (ReplayFast.packedGroup 6 0x178e2f186b90c860c7a2f8c6490be11b2636584510d92163a312c6b70c490c262b084510612154c2c74cb9887615840b2830b127d03060608022996f10042034cb5816205ea265c133099532ce16b864099630d1c1ab4caf83560a221cdc139073532b60248140995704e40bc4ca58512329414545b3801219dc2d94ca98876057c2fdc4530bf531260d78c48994f052c0ab4c1d88a60c3460e4ca580920722337c6830cdd175e32485d68cc31b2c3304a4b8ace0ba45254627835e189a651c421082e05e2650cc2f0c851aa635586a8993f053c62846818d021a0c3228324993b04cc0bc4c9b888e04c463a8a9302ad194e2288652993305bc0ca4c9782ca31d264ac1290515324e1af8430992310b41d24925889a10e42ab892481db0eec076426984d20c82646c429031d19c618988ca8c6b1b0431a462b8d9618aa209c6cb0ce2104a336c4210cd9191e32486468cc71aac3314c8b80d60562644c13302ad30ae229830d185524962c7892508b1321e17d831e990b0c546124c8387d2115263fc3f7078931d609881788d1718c423286a30d1531c603581549857155c6158c1c98c70fac22b4c5d88761162629c6450d061a0422c45fb88b2052c34281830c9217ea628c43b08b2055c61bc67d185f1ae42f1445d8d961172615cc2b0cd91afe36086bf0aed17ce31f86450d961a0c2f986810306106422c4a9b8606185c3ff426984d21b224a0c45108762a6a493c9410be517e62fc8927064130b62b583150b352af61fa835f073d2a763418680953724ac22c4a9782ca05e254ac17915270b5c2f0420182be052c10081828c0730b40ab40878296180a042c0850016021a548c2b1063d2a06099839b88020e6a53dc55b0ae929ce1298bea9497097416f493f88a224fa4a0c6cb0cf11176228845c927f116433c86cb08bb17cc364845c8c2b114430a4473888e11ca265c401099524b660f892b863e24a634089278d061912492c67912471b2c36448cb84ba0a923ffc4510aa60c0c2c746b38cf2307a336c4510aa60c342c7466b86223092239c30508e5194e2c786178d921b2c31f831e8c2b10e410586bf0d8219ec22c46098d821afa301c45305fa05a40c146018d8615fc20445f58cf6307a2f4c66f0d061b142ba45ab8aea0bd460f457f8d7219b2266c401081230dc60f44cb8812055c33586c10bc111ce228855704161afc36085f50d9a11760c184110b1d0e6e204866d0d7217ac0bc42f5985e1afa177c6830bf10b76618817885af1b042f442cf8602308c18f85f304d31b2c31f420b8aae15d2100c1790be61b2c2f3416d82da063a0dcc039037107fe03986090d7616ea0dec043019d06d608180c681a30a6c2538c7e816f32140e18a6d01a2291c0188929016e0bd40d181bd05820b742668a7b036a02342fe86010d761adc30a85c9040a12f426184c515322a6c29781ff06d216ac05d41ff899613e20deca8905ea32240e18a6d01a2291c17a81b10346293c0ff8a99043a06f42fe85ff0d761af430a869104020bcc52f857d0b0a09a453d8c5304160286050843084d3034452381c314da087417a84c3190508064948a95152d07fe17a8c8a81a324a417a81b1038629b40688c8508e629ec0ff821915122a641768c8d05022a743028a4f0cee00d43298a5f022203341b483990c422a4a0ffc1b105ea02dc068847314f6321449481c314da080454d81ff0126292c22e8a73054209a2100c1b105ea03442398a7b190a24a40e18a6d040229cc22e8a4b020607f41224201816e03441508c5c83ff06c417a80d108e629ec5448c851252070c53681a303fe292c2308619127e1adc3008c8c83ff0bd408181ff0016031a0ffc0b70206318a068c0b7059e2a2205bc0b703fe133452382f5038629b454482d505b20b5c53d821915320e6c55e80cd819a003406841ff85ea07fc1008a81125224ac49382b10ffd08060ff80b705ea2a040e18a6d04ba3214491892483ff02dc1608a81038629b40d181df05de29ec1008a7303fe1aec2fe8617038629b40d181b709262a72100c1df038629b454b848905de29ec05b82f51502080412e8c75127d08061608a810362070c53681a30afe07742558a9b098a08044a189410c320aac35b8601036d15fe5488061128625041808a8911960b5c0ca42ef98a202de544857f03be321417a82ef127e2a5c54e8281149e32140e18a6d091224b430186a30d66180435b85c90bfe1af434882f518e22a540e18a6d149e00d417a824b016e2af45234c71838629b424482f30ade15340998806952b070c53684890a3614c4259849f153502de17a8a9514f602342d580b6952b0bd40d8820b0496022463842ef990a15fc0ef81c314da2a5c244892d0c0a19dc32982f50362321c54c8c8f14f6085c52385330b060bbc27d828106d20e6454a4c8f899e0832496c1c314da068c64681bb004a00d46268a4e8aff15fc494ca81038629b4491c1ef152d0bbe2c182ee8aff2a4417a81c314da248c53d8a891252086410b8a99148e297c088824f05e613b42bf80cc92530bd4494892b05fe24b42ce82f292470bd40d881c314da248c105820d012e133c523821d153132360e18a6d03460a0454e8a4f092600d40dd492385ea248a645c58305e5322614082ec990f070c6438a6c9907070c53681a3049604246418a4a990f)) (q (ReplayFast.packedGroup 6 0x95a6adc05b1ab3129c0e7417782be10ec0bb4d57896a337e33b861298af12ac0d64bc584ee2f12274c033066e13a405c4227899e089c2d44bc9891e2ec462b84e6976300c45354a8380e60ed632a85c281cb0f5c1da40a581ca029253ac3d108ad026e090809b004529be0308d3885bf0b9c16f492b87ae140c495858d081a115c66883b09257337c36741e7887624ac22c41e383c62ee45d881e714dd078e0f181e103da29d20f1ca8303c62f226aac6a90cfd354e5308b5d03c62d22041c03d010535460a78d08976b2ef410b8ad0958b35445da8ac504322aea5dac21b1769354656a8bc1042e2f8a6a7c21b1819353608181130781005e00580170281352e24c81c89a93175c3424bb5843a2ed263ec2d718f9351e10c8b18992f33f464b417d83f607120bac175083205f26a2c41508ad350e21b84569a8310dc1f184569a7f011c04980c89a7b034c0c64d3b88ea11e428a4d3983ba12ac2cd4d378872115a69ac41d076134ce491858c9a2b011468a4d31812603aa697c4b519e319dc303430d82a2057c1868cf1030506460b7819094fb33c453e4d2d81c20f02695c0d3032534a62a989249a4f150c266412782d6049a692c4b500e6348e2e086969a43053c6854d1f879a0d641da46038266057c30144cb8882053c2654d1d82be30d268dc4dd0ab615da23bc47709f1180e0a8860314f917a62f484089a33138c2bb4d178296180c61a46378c6e115a68ac4990472072a689c14f02ad34461998cb6845308a43134d0f82ca111c0bd4d0d87de115a670c43b19c117ce18081510be60c7a685c1310d7513f627384fd040533ee0988cfa8c6f1b2433c45ef8bde18da2fac2d70be9051e22484ed0739050e0a3800f0285342609986ba8ce7141c3394d078846179a004c6550011341604e80229a07155c3004d01826633ae2208cea85bb0b7462e4cff996233f66188c5c99f70ab40ab4cf9812e083a67bc3f3078532f602f8cbc99eb1a142eb80fc99e710d422b450f8a1e0efa678c927183d32b626c80a3041d292e0b78a4a86170974525828b05120484656416982d20c2c2b0893e99df01140e542df84ba15ac16f4ccd81aa33341da418181aa0602676c099018d33ae6708ce998621162576c0d515d9339e04980c699cb15ac2cd4ce3883a0dea670c15f02f1337e54e8456867f011c19f4cdd885a0e8a619c3471865336e21a83dd0666320a66cc0e10045335e1a18497074533561d2858899a7159c17485888a330fcc28c460d88ca1832260c4c108453346331867e999f0f346194ccd883e0602665c317031d33260238344885719241aa43a588560e9260ec3170b3514ee020803b0741097e12f853a8cdb03bc491866d1839331e01e807e89a315ac21843bd813a31221b3c4d1077a0d9a662c3470765196625986590d2133060a5815f0301323e21d845902be19e40778180990732dc25d8c7d8cf6115a18dc193031a05bc18d4c7b8d8615d259ac333166931d61af83be98d30d641d94c63883e0eca629c48914d531462d986729887013424d81ca988319e422d4c3386b20ec2540c25d05451b2e1af83c08d83113c66046bd899231022d5c4390b551aee2268c508be711342f9420188a6080235bc44115011ac62268c528d3709c434d46ab889a30ca266c43509991a962238c748d47113463141b9892a06e2350c44704151a660d78c8e8d1b123463d468983d6310a341c1af18d10616229818488b7113422d42598352096212bc1a904ad096e0d4825a839f06940e741cd834a0732101c1a7040508160d38204840f069c103433786520cda19dc329067506de0d181b68767113c1d94409880210222c7c4510b1d06062298180830f114c0c3459188a216422c6c4510b190ee622783b8876f113c1db43b1889e0ec21dac44f076906ee0d181ba8bdf1a0c2f745ad8d6e16b22dfc6b70b7d18be35b862e8cb31af432c46878d7a1ac2326c6bd0c99176635e85d88bff1af42ff465d8d5619722eac6ab0ba916de36085b68cb71b0432d461f8d82187a211c6cb084518ce36586328c7b18f435246778c7a1a6232ac63d0ca9199e33b86668b9f19dc2e745c18cee1702318c6a30c61176e35185da88cb1aec23245a78d76169a33ac6bb0d4118e635d86388b9b1aec2e644658d0e1192339c68d08c919663448464884719cc21145b78cea108a1aec65906b900262db80088b5b16b400441d1834a074261cc44d190529f60a8818388a6060a22bc44d08ad164e22885928c4300dc3104461834e11822d4c1af18f906b60d685a894db06bc61c41cb8356072a19ec32d06790d0e1968342838f06ac0e341c9835607220e2c1ab038907760d681dc83b706b40ed41d9835a07621b3c32f06cd0cfe196833e842706bc109420d835e0832108c1af0421083e0d7820e8387070c53640b7816e29f2133c1b104cd09960d8826484c706c41314cc3862232624a4c221129133060c0841f076511562268159186e115265fc35f074532f601d807c991b0c5c6464cbb84f609f45db46018a86180264fc44d0566327a658c447152d0e6e2a1839a9857057c615465f8d8a1a0c32f46018802111c2ba81390c0131762268c5c8737111c1cd4459889a116261ac4530296060a35cc44102662a5a32bc3d11961192635c8656880f10040998a97186a101a321cc3702b5) (q (ReplayFast.packedGroup 6 0xb3e15582ce995711046554ddd889213cc6694425857a10946b74ddb99d212da6a1c22b02f92ec6247821d176133de2238cf685eb0bd46a14c29826233fa16ec13105b91abe2ad8c288a930adc3578548851b04a4128828c9bb3155c6ea4dd78aa60c0c3294c8788721ac46434dd585622a6a215c34708551536248854c98b70db41a683368a9b101419c8c5b0a9916c620285b10671374e28f83ab07e1374608980cc9b9f13bc1d04d659aca06ea6e6c015001a02026b7c53904b118760168d6f00e5073e048846101ba173c30e4007839e001c101459b8b3610bc0ca4c878562321a689c305040116d61588d1282d705ac0c6454b823e101429c813d0b6a152a2edc13d0bb60cea02cc05900e90d8e1b183c6915710d421b843b115535be6b781a2945b11142238a2c9af7057c6bd4c7d9b8a352407d43b5876a0cda221c443016231f46874dcb80a6009c079807294df120c25283510a4612d21dec487034a0cdc326860a86af103c1ab42e182de15ac61683bd05c1135e53781948423135c10846c98aae0c140af818306421044364443f887e33aa6e4cc49002a076a14fc553053d371e26b820c9b8b10dc1f284568a1f0fac2874dc398ba1a143238c4185fe0c82331c3d90cc631026dfc02709060dcc6cbc34f066d09a6181826914951a063408d0c9a2f04cc68b4ceb826608020c2c305124603bc0c246638cc203bc331466d9b7e19e433644d988723512051c4d901450ec621c83b08f0310e46dd46c1860a140c2c946a386020c144f2466d87b2116a2fbc0d507b21a8c22b82f90cf2166c077866109fe17da22ecd970d09102e3368cea830f0c1422e4185830a061c210840a8d470f6422b8dbf0cf10ece1ec80d50d460d1c33c83b30cc21b02364c6c90c7d164e07789230b22164c21087809b83155c1558a9a99d719e422b4927924e115a61ac5570aed28763578546881b164c2068cea8be70ac42f94a118bbe30bc077867d186928365068a1d142128361f48a0c85df2a741778c3588b2106461a4dbf8cc203bc06a8187030a318e2078c62986f035c2838c50850f06fc14341b1836230da1e1c35f078536f627985889b770bd42bb45db8bb619426aac2fd1aa935162ad8cf789be15da666c35f19ed17de2fb8ccc99d319343484ccd87b23332331c0d5199a17de20783b68a1f01ac07e43b38bee03bc33186791a8a0eca1fbc3f70a1d10ae1e8842b14e928761f48a1c82ef10ec6748176941b0f5c5064409826610226dcc13319c10c2e174830a94170fa41f18a0a943b0f4450e4db784322d9a6d3c02b091e06ea329c6531b4e0c7a6dac67901de308c4064db387d231026d8c3e908b536be31e8612999f0d1c22d86790cc2333a6d6c25f09d616226d5c1510602061a494c929183d36a660f887a9b4f19046d2c2d71945368e4938c229aab0c044b1452b9aaa14aa268c36102e613426d0c0430281367e23884f68bd310fc2f446fd88721bf2688c321196605ea4fcc02b037527de4fb8d1113f1335e66b839e8d5f11943574d9d888a02d40bd4d9b84a20b1a6ccc3f90741365e32383209943328419246f5815e05ea2fcc06101cd060e2fc81828cbb137422380b107ce05ec2f685f10cba1b1c37a4c3385be083c17243cb879630ca53dc43f14f5365617e8950885710ac33e4d93887211626c8c36b0aed10762218577083a0dd2634c3cd18d1171e1ac85c69b1f0c4c6724d8d892e0cf268cc4431a31202641e8d351011361e182881e86ef0f3c1bb4d3584ba15e268dc4ff19c9171e1e783b28b7b171c2de4d11866627fa35fc4e106f517a609a85e883ff069402b81fe89f3190421086be88f70c144dc407b80f6008a0e9c30112dd01ee0e9807b01c2018a23bc47508f20cbc6c342cd80ba039a0d4c1a703520b32237c1bf0521099e0918266882b11bc23d84f88147028c109437d88d611da1bcc379082a0df2671c2510595336606f8cd880fb07e403e4c3783560a1a37fc5fb0b1d1bf66538c3708b11bd62bb841719c515ce26e8572858730045f182c317d91bce2708528887b100421e85b680f31bf437f802280ef1bd43798022800301dc000807899f710f46884bc9843a2f2265ec4431a3532d62228cb4978b053c67d45ab8a8616aa1aec27b17890b7e18982de86570cac1ae447382be11ca525c5570ffd0d960fc8cbc814b0d94052417d807e05f20dcc3111495068e0d181b88d1b00cc3464c83886a320a675c5031a6a1642300c13919d50ec62ab8305127d0d9e1e883470761027e218809f06cd0e6e1cd84210c01362e0b78567089210c26c4cbf7182e09e45e045e98a8617a26c3c513078d36160fd81c89b071d2c6c0c5030ea52ed65da8bde8f0310440c1414787e6051a3bcc3c9028e1dde3bb83cd07ba1de23bbc78107a21dda0a3c32d065e051a6bfc32f0a1d15e617381bf051115ce2b984170af135f626f85289af7115c49381848bf7105c21085fa8e9f1d3c3a8847e8d1306c40d782e28453025c11441a5834a1a2265ec10f197901f602f807c99e333c42594d4b808a352a6bcc045039135de3408c1e9aeb14e412d4d73802a083a6b8c03f039135be2e086049adb11c427c4d6b8986080a6b4c50310f1359e02f81da9acb31bc6ad431d863a0a926b1c6b10641358602b8d589abf07e402f8d5d8956076a12bc2c3052a) (ReplayFast.packedGroup 6 0x9401a801b04362a8c0878b3f04362a8c01d84a5042a07a45248c4519ce2b8a012c4a5006a006c10d8aa3091a0854012802d14a2043c6738ae31bea07a402a4001891a006c10d8035042a077c0008025005a294c2528059154629440878ce700aa2b8a02cca53094a077c246821b03f6194402acded1889000600084a508c6006c10d803514a601540fa8b55154a01145b0817d04d609ec1388b07189a2d4a02ac0350036086c0008055094a294c029809108c6077c24681a7042a2a8c6fa8059066e316c1b48dd1168d0166194864b0caa169c2e1811d00ea054c5828043027e09ac0be8b4e80ab127c25281df091a294c02a8aa315c62ce45a6810300c234c41dd8b470a4633a462d4055894a08540fa8aa50b622b92000ca551046077c246801b0436085400081f5154a2b9425b80450126040c34880cb0c9a01ba000c03514aa208c52981df091a006c10d84c3034e08545518ae31672040c0308df51a62000419b8c730d2e12d428d824a80030ea45518ae3012628ec51e848d065208541b4836d09c206f45a384b5160a0eec347869702a62d3433a84650b82000402c850900ea03ec2a780550826174a52ac1df1492123400d821b006a08546228a550d221a5c32685c1066e0da4529805300e603c455381f5019a2a8a553c0cd154929560ef848d096d294e52a8a5303ea294252ac1f903f62ce2524c48d0c1637cc309482383be153400d821b006a085432881fb15462b8c346c03b021e339a328c21514a228fc52485b1808a06d20e4c035168207240ef81fb03ea296c5ca8b570a9b12941a7802d091a0ef40d284e11aad120633b84b48393136c01a8b411bd6011400d8215038a2e540e48b0f173609ac10a8481096300dc24681450a9a16c463984df08c60ce634b84b083932e6c10a80450392119c5ca81c504d60a0c5c08b77067212061a7831914b50ce629c821502fa296c08783390902146c1274481897207a46b38b56867314e424683290986069c3478465093e32045cc417d891a00b40f9817d066e138c270854718be12e20bec65118e6313c34b854709be12e20a2c0370671006e01a8b3b003617745b5401b806a2cec3468b6f03ea2d44252817d0906077c5b38a55069e00b41988215028a2dcc4118049090212dc55386910c9a006a0a2c28516122dcc0a283388d1b2dbc01a8b3b042a1a3402481c5050a2d9a346c17d14aa00d459d821518b22dac1a7802d091a136c584868d1bd62a9c6df814510462dca573c057094a07ac0e84823961229545b2815304f6208a0a2cb73080a0512346cc5916d6123402281c516e6101419c8b67028b09fc5b1869b16c9006e0168d9706d2051400d81bc82fb00d459d821516de120c01f84db02fa36140fd849b16e62dac18c8deb154e09fc142868c8633043c18c4a83852e109201ac219006a295410e8aa7042a043c01d848f80fe005406343199b9a031a037c369066d00d610c821d154e123c26d81b3042a00ac0378df71bea07b454180351612010c5738b6d069a0c644df4ae78086044c4dfc9bf018d2a0e0d98df503da136c0378df70056086410e8aa7091e09ac6d3860518e6316c5b681131506365c5b74a83842a18861b480cc863303c4081811315ce2db40298a8318b501be26d82191bde01bc18c8d4702a62d9219fc11f1ae90c6610a84db1b6e086410e8aa71bde011c015848f036637c40dd85fd1bea2dcc2f2814305022d8c29c81410036047409080c71ade096c0c68293052a0b0418c8b6880df086410e8aa7008e00ac24784db042a18846f881bb0c0a170419f806e9be337c413c8b649bdf07b45b2462181e2011c0668ce7071a2b9c07b8b6c867f014c57381b5812606d201ac1b31bea07b413b8da70c0a17046398153006a086410e8aa7091e136c10a8df10c4237bc023833f00ea000402980f119ce2b9a19fc219043a2a9c26d8215091e00d413b81ed1b4e18146398df10c4237bc19f838d16da0d445b7433f8432087419f8aa68c43316c3108b6d06d237426fbcdef168937d659f821916c937ce3268677066e138425a4deb9bd62ab26f8cb7304322eb26f7cba104322daa6a3cd47161136de6db8b968d1b2c245b18b65080a1a6c3464d85807e36125afcb67042e2d02240c215072a0a14240849916bd37b666f84b696bf08540138049038a077c0fa8def04362ea45d08ded16be129402b84b70d221a5c32685c1066e02cc0394def96e22dbc5b58b511b7e0d3c2528dda9bdb2ea41a78ba09bd72e5c10d8b6699d333a425c4de9842a03326f3c2b71a15379621d8d62983b172c05d4593860a164a301cccb085e30722b2c3010562180a100c44102660bf410043b7868e0f541db425f8aca097a6f1c133196d37861828ca89bbf014c0a681548cbf197c2bb4d199b3a108468c44098882102263dc57f084231ea1bbc44501620dda683c451088210040b286b90ac2341a1d8c15f0761335622484f319a934fe1c68d3e9b2f121c6cb4007894e13140034a45805a2912212c2710849190e32184589a7334e40fe4d9f8986023405e8c61040535561ba851d06a532ee6aa88d305f62352274c34f09d127e62338d9e8927124c4fc430792ee235c1838964982714dc12543118622232a5fccbf91842302c28e8c0c97f3303c609852318290636088810303192c965928cbb17f1)))) (q (q (ReplayFast.packedGroup 6 0x2ec6308d6a86770b5c3208320867329d4373431985f60c82162c43b086a0b1215fc2bf0dc10b4e39c83d10ef21df215fc2bf05a50b961a383d10cae05641aa84870576196216cc2b703910b4e39f86f10d720b5c320867b18ba31043ca42cd8a062c6a162c0130042007400c8078857f1cfc16282bf0d720b5c33d8c1f0b3a1e4a162c73f0de21ae416b867b1b261d1215fc59d0e090a5e15d8324852b2a546534285985a168469d42818c1229ea13fc3031a5109866db8b4084af2ae456182191599093e2d6863a80df12fc037424980920a140e2424584f2124a0a2c485069e051211bc18b059907460988b0c839b32bc65241cb8892324a0e4c4091bc6070e2488a1c837b10b41ce411f823e37120d3c0b11b8a30c40ba41a58b261aca0bec9230cc2140c1ed840c826b0adc09a8ca682e3110464e413d8562132a09dc15f0d6d047e6188cb4823b309c17240fb8562053c06dc6b915263222042c02d1b2d01d6036815880b3057c68b4035888233aa014c3711791009617d8a728037057c0a58c9a80130b5c35c400580b6311406d85cf0c21000610a803500b22d0400282f7000a00d400d821b00b22a8c0008b451bea2d0410a8047098606d400482ed01e2043c089856714a22d1c03a80250b0a011c63b402595c60b04029809102e2081c30c85bf010a01cc014813f1609001601a801b043601645518001168a011c6fa8b410986085407f8b47004a03c4087810314a22b8c00282c105e615bc03a8b490906148c1a8858501f6033c1b484e50d3a1a4c25c40fb8afa0262002c09100a6130c5a780fb00ea00142dd8623040d0016002808500e50016135800500522c141408d75167903ee04884c309a6186c103408586a22d2203ac1f31691009601a801b043601645518001168a011c6fa8b410986085406680c7072e022404c802504d60b0416c82d3167a2d0c10386190c4a095c29c8b4e80b3000400d821b042a01d402c8aaf17062e8c0428b9d022603ec589811d04fe2de408f813b0a6e093c0ef81fb084a054c52e413b852e2d640fa8244823b2e0c10a80451746044c07d8b1304f6350c52e81530a6e20ac27084df104a20b41c8857d19d903ee0228285137d021610a821b155e2e7c0228ba30916148c07d8285036a08dc6a18aeb03ea29745ac8351010903ee10a821b155e2e7c2918ba31706122c589827b01f608dc13f8b790a72047c08e8a5d06ca2d6425281e9027504760f9811c81f72e7c0ef81fb03ea297407d8b5880b301d400d803500b104ee14b84b304b2312c348411d8a720d4425c868f0d221794343833f0a8e0b042b782f280b3013410a849b039609fc62c81df072a086c6c281f500b204ec07f8a3f15562adc5508aa9023a2a9209dcb8516f62e9c0e18b15023a2d6a02cc21518b207d424d8d85009a072c13f81df072a016458b8bab16fa29845c38b5d023b054c08f8a8280b3085462c81f50936361402681cb04fe09ac0ef83950436148c02c8a53160e2d845a98b5506a212e40a98029023e1a3c3488695084a17942ec8631052a0cfc09e813b057e0b142018d1080b3148c24181df094a03ec52c8a5700b2098207dc0fb14dd01d600084db042a37ac5c88b81093631646c28cef03be07d452d8b9516ae129402b80ff17260d44537868f0d2e18b42e081d1052e2ddc1418b0f02a600a403a40ff82260e3406640fb8d1e18b40d24085894a07ac25a8cdf188901be28f84a707560374285863d0ba1002602380cd05da0bdc06383970ace0262000c001006a00245a44037842a092a012c57d05e500260048001039200941428142804b2eac5c3802d162e054c13d8405004a2df413f8826804b1014246811f0a96138c2ed40098002072400d821b001229845598b871a86043c5d5828504fe2c5c0128b7c801300d45a480018392006c10d8035042a00041a7834b006e01bc5518a510012010c247406f850a01246a18a3f001226fa01bc001069e006c10d8035006e2c145268aa103f6043c04240598c5a077c52984a5052e073201bc035003600dc000834b069e086c5518b47042a0024609403780020d2c1a781c90036086c01b8059080a01646a18a3f14b2297c004827b0a6e1f144e589cd01fe352460d40599a86298a01bc001069e006c10d8215006e298c02c8ab6806f00041a7801b0436085401b8a59155601660fd803f063100de0e4827f00020d2c1a7801b043600dc51f8ab103f6045c04240378012009452b81fb010900962028037091a085434d862106750026087811314bd000600081c90036009410d8215001201640e28d43038e002c51f846703b60154552405984d60a1455084b1156d00262468329034e08dc135828504fe032c087810302260164037809114b22e145868b75005a014c00440cb842a0912004cc5b023e0022037c06f163a298c0a981f3100501be2588a4d161614e40be405995de12c457040258002006c10d8035042a2a8c0128b3900b2032c0ed84ab00dd032e00580150196044c5a3836d133101be07d8b4d00de0db45a381130a6e0922037c48d00de0cda07dc02d14a2043c066406f893e1474639833880b30da400d8035042a000410d8aa300b22b8c03780f1021e294401680531b2e19542e1807303e62cfa037c2150002091202cc1030489009601a802514a201560f5854c804b) (ReplayFast.packedGroup 6 0x1d14034832f0e6a0fa400c873707ea00741e086f10e5e034c17e80d6803311b423c874b0e8a1d4400987330e6a0fa469b867f0d5219ec304867901de01a41978369197a137427a872f003200841e384ff0a51008603480d3077636ac6c7872c803301a4196832f07820efc5d28c1909fe0414292834f1531004e39f87350daa004c01080190de21b8403f814103310076034832f0782038c385847508da11e43a283bf0a26034c196875107b61bc4214873f0736323c3948151003a1cb2177c069065e0fdc1fa874b09ba1cda172c67f0d5214a2170ccbb060d0b4e18a82e0859b00b41de42bf87ca110a14cc447186908de04e8236848b07b4122428580ca291211cc43b1459064623b8068830f08e46a541819afe01a20a3c14700d105f60d684710b51059e2248dac82b30f9463e413f82be1bd2074c82f0266222a06ccbb903d62eba06bc43b1af5032609984cc80f306840c8401d862615ac12e8479003a30ca03bc2b1194216d2034c74500d201dc16982850ea501de169807700f201a439b87390192154c06b83cd086e113c370814f08ae18dc33c841b08260d1c39a40c9879a032439640d7879a032439683030e6503261968013004219ac1888cc302161ca409f86e10de21cfc39a8131166901a603b8737057e1cbc03480c90e7234ec67282f9079a10dc22b86850c8e0c8439940c98e961ce438583cd086e115c33c87330d821d4a034c70b0e7201dc3bb80c90b42146c19386e102961ccc06b81df0ea6141c28283050bf6116c1778a110cf219ec33e86cf030a061c32d86490dfe03641d783ad0832059c2a787350da61cdc17282cd00d20d4c19a8c3681af052c06b87870efe1c9c21b806d0576115206bc14b064e141c28283050bf6116c1778a110cf219ec33e86cf030a061c32d86490dfe036406b83af075a10640b3854f01d21c9439186d1059a0b940348c51066a0d4a074c2bb02b201b439a40d582be1a92064c735199e1cda03cc0770e721b54064807901aa16843a940d587b21c2c33683050e6501e639c86d500f2035438a871d0e360d64389407980f20fec00c801d01d21ce436a83d908f211d40c0859d0a222c0c281872102fa1e1a0c0c71d0f0605f60ce83ce80f30fec00c801d01d21ce436a83d9057e11e423684f502fa16942b580791602060438e8783086e17da0c0c3d9030219b433182f91a35060638a84dd0e3d05f6236847909ea1d9c3b687110ed6035426e8b0081931ccc03b829905a61ce436a83d9002611e400e84751156032405b818107f6144419c84570cf20cfc3c1875b060605f219fc3d90de202c46c18ade8673004c00e80c907b21e1c3cc87070162360456f41818b4601dc0c08402859b1964243848306e90b16243865885330b4c0c087390b42167461687970f0a13fc1ca877c83030b4c2b78181050a16920c0c7330ade1ce415f86d5030210e41ec85a108ae10d433e8c2f06720a643b0814f0562322c3bf429987b210e422b86791246292c396418188721d9c19f867b05ae196c30486f701620ddc65a8175084215d42028768816f06843354077859a01dc36a407981aa1c2a03bc6e1059a00641698181003a109439c83d9058a115c33e8c2f0cf2004c0108141059a006403f844f00f2146c1fe8077029e1cfc20083b30df60d1c0358c8b08260a6405b43b3829e19f46178133076501de0098021003a00643ac80770eba01ac0998a4e80f3004c0108141003201fc00e80790eb201dc3ae819980d604cc0d08a4c80f30f6416284570cfa30bc33c844f0026008400e8019029e066403c86fb0e0610041a385a10826154c3834199829e0f44099877b0332322a1e8c14f076731c42da876e83330ac43b84181859a1ce416283d908ae19e40778013004205040cc801900fe0f440a581810766057c37d43d18e261bb438d806b07a10cfe1ec833e87a304cc526433f99e61da2166c2cd05a70afc39742cd859a1bc462e867b05ae057c39f840d0dc10b36169833f0e72004c01086ed08ca1b6c38d814102660b341fc871307a22c52166c7210e7211e423a8511059a1c72232c2d303350cfe169870b0b420b1439c8d3b1b1e1ccc378872d0e96308c1eb892685a71ce416982850e6619ac396832f1b16100c19f8dd90ea50cfe1978d8b0cd60b1419c42d388f211d4169833f0a2a30b2231c2b11a110d5609985b4867f0b4c1978d8b0b490b4e2d0832d058a0cbc6c582d30eea1be437287730aae317433d82d70c1215dc26d8d99014e05d4099877085a716841fc832d06da0b141978d8b0e72118c6cc84db067e317433d867d05ae182461782d3186a15dc375835519450b4e009802102821ba4169878f02662cbc2da82f706221d7a19fc2c50e0a0cfc3838d370aae36ea231c5a1058a0cbc6c580130042007400c80a70202330c19c84630e0a01dc6ec870686731ba419c86e30dd619e44918a4a88c7317433d82d702ea04cc1aa878f1bb21d7221ac01d003210960758cc2881b10ec64e440388f211f423a846d0e9d0f6e1ce839f018613da1e7c3cf15d90f2e67e86b8872b350466883ca86b30f5c679867d0c9219ec32d8435068e0d641998d55199d0a06140867a86db0fe40618dce86cb0c5c2cd42bf857e1cca1aac1330f210cfe1e886fa858b0b1438084410f1900be2ad84471a1e32c42bb802f011a)) (q (ReplayFast.packedGroup 6 0x238423c88e288ef0da4153867b0c12196c16b8db9103611dc40e441d883a15ca23cc13309ba328c00e447789ba15cc670841d880a107223ac80f1b722352146c6af051a32c2238c16502f501e618a807888db32cc0ba446598ba19e43308d1f1345100e223840288ab27846ec8a32850f0b9c14343dd87c60f74514442592261094518444f8d9e2a746e2415981a60562221c60905ae346205ac0b50d7d10d60b28d9c884b27846158a32883716645cc441788ba34321f8c2fd1bc90b3e17f820c8547307431442639b360a2a008c01104c60b3c1f8881718ba19e4077898f135e021c46e83170b3a26c4152855b18ba19ec304843b1a8a0b5c0b28a970d0a191c33c863304a20b2c017832501e2054c0d08d2b05450fc662e86850c8e263c62089b2859f00442d088170b46263c39d873d136626c417f83f084c700444b6881704c6263a12fc5070779093e4b68dc1136107464f283b113c507364b882cf1399059e4d983b113610046008887a82af159c224825d05d2334c6ee816709e20732008c97f102e105c0088311131e3174342864712b2035615b83248023105c40b8011083619c44d9401b8b4226ca008c19b082e205c00882930286106c00d831318ba19ec16b80d512b2317433e8c2f0cf60b5c21d8131056e2c440ba81570c86329c0bc830f004e05240a687190e2e058c12740d59442271c06a890c8037288c48c89d1146e0adc00d4011933e00443358cc303720684071810b0286168c4ac898f135e268c09882b707ae2c9a008c44903a2097412f82e90022334c1df830b09e20be40e68ca90e3613aa0e8c19b0b3a050c20d8a2303a2274220dc98f1bc2237220bc81712da105c43d40c1817e030220bcc5d0d0a191c1fb898e88071bd42108cf686470c0c158832287ef0ac419243e7902e25b462e867d185e2f144ac40e58a060392191c3e70646105c35843f18aae10e430a8d93124a19e433d86850a9e154449186090c8e164461a831f091612fc2a443e78ffe0ac430b43e598222efc10e8ad287b707c453f41e583ca29c21cac50d18fd0b8e10d8a84854f22ac22c4257872a2f6c12b8217177500560058015019d075602b84a51a4906c62b382e282830d3c0ff401f8ace371a008c011003e05040d841cd839a075415343d184f62d3a1bcc3df06660de2177c08d05de2ec21e7cba917420d2c5d242a387de33d460d41d983b20a8a1e6ca811b1e09740ecc4ab03b10f1e154860318ae064a1dfc567089236f20ecc2a503b10ef6245860c876725cc2ce8974866b0f9c26e8334875f328c2bb43ad8ab213042bb43a38cf63712106c3210c8a2a746c94021828600841444173841e32b4106817308610e5612b821b043a2eca19bc48d00660cda1bdc48903e229aa1bbc4671ad907fe0f581fe86eb28ac1998a2e86cb0dbc4cc435d88920e8a0ffc02703fd0d6609a895a86a7000455a8b71042e2d2a0e8c2b703a10ce6224839e866b107c210865f06f50bd61f182f519790cbe26c8327997a00ba012c33506720cbc1938025132230a4408433f8bea103219cc02512a50cd6012856b12ed0cbe0128872864f158c012899484cf10ec64b426385620bec0f340258ac600944af8263004a253c01282670562202a133c56b004a099c19387dd03ce20a2193c56b004a099c1938c8712b50c9e4438821138a0ac40f3426785f62542131c263004a15ac1338d9511a1099e17c842f065e332a131c5630ad60bc42cb8b8f0b2a066c0d0810906c900962b1856b05e200942b4826304ce165c1938b2d04f6300a131c5630ad60bc40128597064e2fac1388c0284a732c42f786ae804b094c2b1856b05e210bc012826319960cfc094833506a60ce43f68c2911bd0ce619c87f286a715ac17e880f088e04a40af81790bd630bc15b8ca6866b0cd415b885f05fa1bf444c433f885e00941318ccb0ac615ac1788b0f067e04c42b587ed05fa203a19fc42f004a098c66585630ad60bc419a8339856e2e0219ac7e105fa1f52131c19b05f210bc19740258ac615ac178856904c60be419a802512da0cd42aa82530ac615ac178856904c60be401285ab12dd0cd6129856b0aaa0cd42d58980866b15ac4bf425384a615ac2b182f10ac6238c2b5898505fa165c5f882b710390c9e2cb8bf084a710bc1938253062e0cbe0ca832d82120682129c56b0ac60cb4155856904c60bc44c2825317cd0cb62b18972864f10bc2cb818e860f0c0c4dd42ef8bfa188c6b542cd869e0b3212ac52f09921452101c3370cca0fc20ccc4a71ab636bc28541918756062e6ad86110b9e03720c2c18b021206720c0c49f005607c41a88d2f14d5051e29b83fe81af0274073407f964a0d7458f8279166501a62628d6104aa080a010c123028100763c0845a8033004c29b8745002611e423e847508da007439a83eb07ba1b5439b8019028e1d3a00ec01308fa11b423c8475003a168c3a7401d802606043a987450e6601a419783bf09fe155c69b86791246292c2c8872d05f20bfc39788cb0dc21ca42f4873e803301a419783c101c61c2c00981810ea60efc27f80d30e8a155c3788c5d191e19e42088d3280271d2c034874500261ccc00c81910ea6034c071870b0e6a06146d940198b3a1d44009874b0e8a01a419780190e16038c1e383c109fe0f2417782e51a6d006639980130e96) (q (ReplayFast.packedGroup 6 0x1fc2151c2a3105e20b413f882885470ac41548d090606274a143c441050e0a9c362842105450aa60998374854f110435b8287106a20dc362820a805f155c42c802f0ae204f2151c57513ce032441a4287953a19bc60f8409106504d609a8a93195500262d0800885030e041c8843082db05b4419425984b21fe43fd87f30502364a12cc6b70812059425d8905120e074e33d8d92813f027c42b416d855e201209bc4790ff503ae0af84a28177234404788e281530bf42ad8165064218fc320863305ae18241648d45064d023e09c8d268013002404780a9094220642ce844108b219ec16b879d0fda057c37a881d100e0e6c6f283f119c2202c17c880f0252097414383cc8153023c00481a1103202ec1498317199619ac0c9816d0b3a057407583a9078e077c22084590d0a191c33d860905ae19e42268401064a32ac0bd82bd0c5e203c40e879d0ab60afc1d680a90656108a05dc8190342110422c86850c8e04dc0b7856b062a135c22084590d0a191c4068321064a0a6c1558b570176202a047c009011d04ee09982a2811f023c09d89b51a02238209dc1d30b3a023c09d8c5d0cf60b5c35c84751b1e0c4c62e867b0c120b5c6808133034211040bc8ca302ba096434082b711960aa40a188e900d6357c52642598f720e6c67b87af05be1eb209dc13b11be08044c0413b91be0c4c09d88cb0919074e2ce808f02660684220825903a63174680867b0cfa1a1416b8609185e191c2da88f70f620e6c20183210d02239c46682f9057622fc15386b911e10a9e0df856b05ce2c3c00b8cc71a71074e0e988de854b10fc4f342a398ba340433d867d05ae30bc35c85b511e10966249856512e1023e09981a1088204b40478317191a180c665819302da13fc0ae842d01d60eec0bc825905ae19ec62e89b484b304cc22081790bd617b416b857f0d5219ec6f18c5d0662267467d89a1073a136c294834b0a4d03ae07580610551023e099808e825b068464240bb85ce092a03bca0308c62762004c2a7001201dc05d812d00ee206a096c44108b21a14323812d026f203418c880e825b110422c867f0d521a14323859d103a203461684ff025a0c94157823d100104b64038d7d07d2204a05dc2a7103201de004813300ee023e0478c5d0cf619f416b8c2f0d7216d44b1409f940603ec4f3408f92de053c15880db130101de09980090b1601dc62e867d185e16d44b883b30882317433d84bb1bc604cc33e8c2f0b6a1a14323860905ae0b040bf80f10b16328c206817519ee15dc0b1803309ba02ec2e28639061e0c8203bc00912de04cc03b402f826611042da85e105ae18241d7400981e2110418b859d00120d64203841d013e116433c867b0c660b5c304808f10b621040b284710ab615dc15282510596086c017408f8b3a207422084590cf6182416b86790c66113414980f108020e6c21e812d026e203c0b2847114f6156c26c853d065e108c165808f0546096221ec44108b219ec30484bb05ae0c5c0bc8cb7194605d40ae8331096215da0cac19509b6122a20ec4411092213441d884b08b2156c0b286790cf618cc16b8609065e338c152440786b200242ce8441013e113422c867b05ae1824203885b1082156c68781651b2210f2203c44108b219ec2ce83e3080e107440e44078882116433d84bb05ae2a5c65b84771085027e40c80098b3a027c1ac844b080e26d462e84b30cf600245034407889616742038c5d0cf60b5c35c89850967110462e867b0976378c198860905ae04cc18b8ca3081a05d42bb815d0963029c26d8ccb032a122e08583a0880f0c5c2ce844113021ae420385f106621b1c4db855b1a8a15dc4a384db01860e8411e8119078d112e4d08c5d0cf60b5c35c897a86b30c5c64c81091849027e099859d08820da4225809f06b226d462e867b05ae12ec35c8de3140e11dc1b7817486b30da4099859d06b231741f1867b19060b5c35c847713ed0d662ce89810d7217c43638cbd136d027e1b4831702de15ac64c809f18590a9e2ce82a706b2122c250c4a10fd9128e1808a7c894312846da8c5c8943057c419830108a5122e15383590fda206c2458819091f1804405448b8ce2206440e8c5d0cf6182416b86790c66057c078880f05fa156c19782c886b30d64245848e8927246c4b88463829e118a247c13311be317433e8c2f0b6a234a245c19b06b204cc078858b08820a4c2458143091e317433d82d709761ae46f18b0f09260bc42e283130c720c3c5884493961e05e40ba82f702c600cc10a80ba891f24741cd88ec89170d6446f8c5d0cf60b5c35c867108e90d6668083590916074e2b289e703a610fa1acc15f026611040bc85eb185e0d62246c95b0a8626da245c2010ce2260223cc90701f623da153c59d054d114e4068a7d10310dd615885e30b690a9e15388df08f20a9c40c89b7029604cc0af845301e21104200843f027605e417c85410bce17ac2f68ce501de30bc2bf86a909fe330465381551bc633ec6ef82bb005a01cc2e1867709160dd426e8526891712dc25084a3082511e615384790fda11f42f886c711c6235465e88e088fb1ae446a44799032057c2208133040205e42f5857f19f627d223bcca302ea0dcc00e441d8c12196c26e841c854f0da4153867b05ae11dc1f188e11b72206a23bc369054e19ec16b84770fda) (ReplayFast.packedGroup 6 0x86c1b581c8813f0024009802f00ee02b404f8441183e19ec25d8de306620b5c35c81330c120a64206817509b60dcc0ae80a71ac60be40c7897b1b320682056c009005e01dc40c8359015a260206dc2ff04a5035618489d6815b0cec35c4077865e207c4dc8d930cf60b5c35c898680cf0a4c033807706060a4c22085571bb2292c54d86cd0d9e0b5c31a8a9d183e20fc0b680d5051a06fc17940678882036c422885905f6358a017c01300120394017810100ce20740998441136e307c06486790cf6248c16b84bb1bc60ca42488973198619ac0d080e312be0adc685853f1956328c0ba8411029a05240b180330e9a26a409a858c80cf019c40c808f1015019e0808557088204cc05685e90a8212346c986790cf61a1433082d7097618240bc81751bc60a6420f80a706520cc41b984db027206843358066827336644aa4101937a0404085c82f011e2162080c0e908820e6c4e989c11b26330c335867b03420b5c25d86090202042c65181751bc615dc19884db06e60e844e4402f81ca0024017831902721d5c3aa813d105904e601783190606154c6ec8925105100be017885d1472275415b8d20805f00bc04782a3029e20ba017c9d310b200bc2f440e580260024072831112e60c444ba8157050e20342a08311088204cc09c8d930cf219ec342866105ae12ec304840d02ea378c14c841f06520cc41b9806789b6029c28d872b0f7e25a403380af07421a7c1f984e712d6259c282836682af0c44406831112e604cc18884410272364c33d82d7097618240ba8de30532029c1b9833109b636644b44139862225ba072c0090722039440e8a4b0d9e2a7460f881881cb053c6ec82b11a1226da009c013001211044dd89b5183e19e433d866105ae12ec072895d02720c642668cb7152e18040bc817512e2151429f898311c2107c0b18161006619ac66180d3136a1d1c3a4881b03420adc0718d0b134e103c0a683b9026b16cc282867281cb307c342864701ca2384680881a81cb0b2c00489bb01ca25c40dc8c4113050396183832081ab05942b082ff04c62a5a009c0e50026035440c848f0fd9035600980e5026a307c34286471a020354468413592b604d446f401382ae0b2c07280130012207c1e382e904d615bc22087ed0dba1b7c0af8d87127e0694229855f0aba140412e8c950385055e40c801381ca004c0ab8c1f1a0219ec16b847c82af0024072801307660c32009c2cb01ca15bc004824b075e110400982a9183e340433d870911a612ec0ab8de311b60ccc46c42a98266110468988de849726e468088e481cb039412582a91032307c33d82d70882203c1aa880a8553002412580e506560b2c2b782a9183e19ec16b86b90882254415b83bd0d021f02072c24b00120dd41c08819183e19ec16b86790cc20efc406880b198619ac65580d30342107c07280e310290efe18c880a87030024125837502860b2c2b78133075e0e041df8cc30cd606840718c1f0d0a191c33d82d702661104651840d083e24ac06a8956877f307c33d82d7026611044a782b71956328c4a08681083e0be43df892b1932038c4b5438192de256c661866b056e06840718517134a140c5954375903e0e044dc8975198619ac06981a101c6307c33d82d70cf219844b089ab056e32ac1eb8c631a15092e004824b06560f1c1df83b30882307c33d82d70d72068409983750f810ece1d983c79032307c34286471882203a1dfc0090596092c19583b3077b110460f867b0976378c19882d70d7204cc651817902ea107c053892b12fa25e41638cdb12f50ece165856f055326043a1874105510dd6686867b05ae105c1ba817884970b2c0dc83b3077a203416582e9026625bc3df824b034e0efc4b443bd859606e41d9880d00120b2c0dc83b3077a04cc220896f183e19ec16b84bb194605e40ba8de3083e029c198892b12d6259c1638cdb12d10ef60dc897487670b2c2b7800908820e441d783031ac620621d7c1330562053c35d87430e8204f21c8c81f070304cc158814f0d7626e21aac139152d098e0948262861b0c3460f867b05ae0d5435c8d0112110c3616c885881d70c34075437585f205740c74355888221143fe82fd1ac50b6648f820114090b1e2248abc8553059435c8d0705fe158435b85e70bd60b5c31989230afe190416482d9058d036e0a782b10552036c684830314090a7e1aa87a3053e1e921aac3550f6234043e44355829e15941588d090f6d03ae42c87fd01d620da186c30d13d2340447c430d8aca0ac448f8d5111f10a7e3cf830d0f3507262a883bc815b1104056413d88a210040a7855306aa177c2098303056218ac14f84a9027a0a7429c85e10976248c220831903921ffa056c6b718f61022033c5b90be205e40ba816302c202b42d9814d00ce05521acc2ff1301070e60f867b097613340e18cb681d304e4074430f86060c3c0af856514fa215a13fcdd9185609fa16cc4c70a7211042c7831f0aa20b62184c6b905fe0cea04fcc1f0cf60b5c35c898480ef027c60f86790cf6248c16b8077106a0c2442140778d7201da197ca0914720f2c42e432b9372207c1e58986864f057c01a8cab105904d60af8134863304e4153430f86060aa43fd42df91ce37643f742cb80121692157c7fb0576231a0e4c55f03910a9e1558dd684ff1fe43fe87fb04fe))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c654885510a220c41f1840a8037004c004801b010601e404f88dc80f3244c51885a100f1020e009801b0012020c047809f82be00be01787c4811f238c21d87c5002202ac48a4035889e292a017c11f0021006e0098009013e006a00ec855015a274200dc009005e004c0418011003600d4047814b1952379c17e89c28037004421d801b003a02c41f184570cf602a416b8853139e04c467040a9816202a40b340b1939a2144056c14b1bcd02a66c784ff002210ec1f184dd05ca115a00ec011122e245447587f707c6137462e8131003a369433d401b8152006c0e640a980362452017c013001200bc04fc5a1013e059c46e409f922628c403cc6c9146500be0048013005e01e40088035013e023a01ac035122d027e62e867901de021c4bf4079801200bc00980f1122628c44fd8a2f088e02a2017c5a50012004c01789ad04ba363c18981d91362004462e867b088615e44a24035922a0bd4481402f805e1684212803503a223ca01ac0350be621541d88852806b1fdc1918918805f26bc00dc02f136226b44b688dd07c6368c69b4013802600d4004801a80b30aec0f3401b8f8a26b4008811f02ca25fa009c013006a002400d81a10cd625b200dc3030f8a26b4008845d1b89004e01a8009003601643e2859d002628cc5008165023d016600d803500121f1402c8013146628dc15f8a0080b3002401a87c50106168400880b10876371433d82d708e205ec4ff833513f9006e01a8009003616744d9401b803601642d080b713c901663e280b712e2278c4f084470156004200dc01b0f8a016411c899f0162027c0558a371462056403c409f813e2142055c0b1066a197204fc01b03420ac43e28059047232145198681146900d601a8009135a027c6e1897e813f205c055809f00b203544cf40ab902e027c1588303128202b204fc09f015606e44b640ab902e027c02c899f05620c0c4a087890f161e340a785530ace05bc174868904d611141608dd5063e194c210855d0c7e1904094812f025618ac16b829d1b3a05ec128825b129602ac1478127036218a40e0820918ca16ca04fc059133e027c05d881701ab25b466180d301c626b462e86790cc225644d18de7081e31a205dc09f052602ec06a824f139d03566e0882681770c0c1588dd9128228c204fc31112da02ec42983030b1634a404f40bb9bb226c2056c9cb02620a9a04fc31108aa213a01ac035001226ca01ac59d0b4200d2035c66b0212330a01ac035001201ac4cf808318ba19ec30489b112fe32f44d7408f90a2214c17a883c810700244d6406b933e30b427f89ad00d6330c06980e308c901ae4d683e70ce226b440b896d18ba1a1432383f680cf0e9c27b405986d200ba01ac369001200be00889ac8027004451940098026168c0178009006a070c3648856806b11040998d12801300bc01a8009103e08044c3402f806a00bc004805900ce01ac3f982ff011e1fcc17f87fb041a020a047c02f0ff6340c14981df03521fe2035c02f006a01ac09984410106307c33d82d70d7223f4460806d0576190a035c1330012004c017803500b2019c28d844103be096418e8251011e307c33c867b0cfa198416b84bb0c12192435c8cb70e1e1c3448388fd066214f461a8cdb02f205d426d88ff083e029c1d08d9907e61ecc480806b06ce12fc085408f923a036c4824067921224843fe86b905ae19ec6c982d880b300d40178009026e016468182df011e019c3f8408f806a00bc09b800900b204ec6ec80d480b324243fe80fb11f100d600985a3005e002401a809f00b202b409c87ed183e19f46178133011e0abc48888c700da056a047c08f01760be410640bb8336039415d80ba81cb04cc58688cb028502ee46588bc815b307c3428647029207243f88297117d0166004802f006a027c0418305103210fc02c82bb1275020e0cd87f9118a04cc15d8b0d002e243c041806d14b1027e075809f015a340440f40ad92421ff4464808f057623bc0b181e6813f110449e891f10b20aec0af8133052900d6017800901ca027c0748035015a02ec09cc3b11bc22072056c0e5001200bc04f80e9015a00d60a68161006a34d42464035806a1fe44678133015e11b419040e9801200bc072809f01d205240e488d281d3002401780e5027a027e0788197027205b40a180e9013e2c3415b8d0111dd039601780130012055c0728c1f0cf60b5c0d2820b01760ec419340bb805e02ea105c305017507261d88de1106906960ab80ad0349070e1d8881c8353307c33d86090cf2248c22087fb0db21b5c49689250aae082c61a853d0a820af42a88591097e1a2a0d2c009002600bc121829e81cb05b412180e482db03ac056c0ad02c70be44654157801200bc0ab813882c305843fc847310ad058620486690afe03bc3618d1d0d4224720abc14d11be00d601a8818829b0c1446f413d805e04f40a488f5054a20ca0a4c00904fe0c3a09ec303060a23d209cc91f08f6247c51c843f10b104d610e8aac8217195c28382c5085504061ea8347198a0edc2e3835b04bd03963e9808f0f8d008e00c8022815b11046b1402f8026168c017409f8216217203bc0a71b3100be0048013005e01dc228851b088210040568c1f0cf219ec31982d70c12027c40e820b0aae0a6429e880f02ca0bfc16481a91a1e16dc1d689250dbe) (ReplayFast.packedGroup 6 0x19f4617867b097619e4226800912ca263c0a7855300f226220b8c0870b4a004418a82d31931021e004894301560024043897681ab146c06a40b981e602e20b2c00904d90556008846e82a30044145412780220a4208ec0110511042e00882f68203004417640ef80220bc2069c399024d03260088d42815f07ac0ea402f8ada0472008c17b005e1674008402f802200bc00482e902160c843228a9d1b51021e62e8c31086a0a9a03cc401026601e4209834902a900be00882e9053a25da008c011049e2654008c17b010e00bc0088250805f021c0088996803b250c004886a802300bc0088253060a0832008c87301a60b9c4a18165005e10e400e8c5d0cf60b5c22180ef0f6a02bc0ba8133002100763d087f5003a0b5c0e9402f810e00bc128802f02a101de099843918ba19ec16b84bb0c12110c6518a1900ee15da017c0c904b600bc12f80c880ef136c03b40d3805e25da064c165005e034c0d080c9062204044478d2905f23092080c2e7128604043e282950021040617389430872307c33d8609186a00041688c248193068421c851b10721d943b189f1112a0bcc3e580c90266317410a853d034e19e433d89ed0cc20b5c25d860909de05c40ba8079186a0574053833107420fcc4f789eb1a7a04020b2c87301a600bc0b282e7128605e4008828d18b905e61738943183e19ec221898b0872307c33d8609186a136c25d82d7102201de099807902ea0cc403b4165887220e44f882f30266317433d82d7097618240ba8079186a0dcc198836d13d900be0b2802f010e09420b2c2cf005f08e4408887302ca05e4017423984720904069423985820bca0c1c429192102ee05d888082f304cc67f4151810e265a077c15f08b219ec16b81710021034e2d28087810e05e415140878b420a8c00488810546021c17980d30ce2002407787e712e217cc43140ef858200240c180090faa0a640a887de810f0a8c00480d311020b9c0048871047200246c9867901de021c42f40d38546034c1798671051e00243f4889305620c943228a9d183e22d2147c0090fb600240c1cd930d0a191c1fb886e81a70a8c004821505ce0a5c0d082ab0306226c14c843908b21a142eb82af062e064c069828e855f11643428647055d0aae1518297001222040d0800905560c5c0c980d31b261a142eb87db037a143c43a42af8012047c548888c852f0a8c11e80090fb6219443d8929052d0aae0048239190e21ba14ec29d10210aa6510844300210a9e1538010853b0a7443942a385462642153c16508190a8e4ca82a310210a962d080b685470a8c4a185a10872364c33d82d70c1202dc26f85770842263c2068872854721cc173829f92ee204414ec16518ba19ec16b8171131d0a663ec82e70fc10a5622183a2851f143c44b428d888619ea143c00912c909fe49b82b313b909b613687dd05561f7a136c2b1056e2212134c0311ac9098e4ed82b31265097e004887084bb09444cb41838f9600243d440d581aa265a0a8c30102a2137c1908183083213e212dc311001209a44374259801221da129c00910bd094600488828497092c520424f80122202125c2e314ed08e600487da846f00244324219801221d2066c3930199059e0b38218846b2bdc10b8af0841f083c521421998162a241a78c04841f29e410b8a688413133c10486988417002450d42098ace05ca100cbbf15a6085c5f041e796be2ab20dcc1b914b507862558dc883b3119c2348d7303b507460cd8b96839b085410741c997be353c56841c382122e5a0e0c111172d06f63e180090f4d06e655680f315d102de05b887e818f085406341b1885206f20a4c057029106a621386b4834b109c1d24199885233720bdc99102f3002443e416f83c22fda0b6c11104c105a65e1821917c904de005813682cf059c6038351150d059e1a5834d1515056e0ad8c1082c729a4546821914f1052e0a58c0c82c305845df8a6903e62eda0b0c16103da07bc545416187b62fd20adcbbf04322f820accaf104322bda0abc48903e233c4048414d981a2ef410e8ad082972f7c10c8bbc8257022c079812a8293009c03940078c46001a041cc0101062e5a09fc49f094e2f4209ecd5b18de068a073c0f101cd04ee26a8139844a33e205cc0270116372c2de80b8819b044c11a80cc826f119c0ed41359b96348c25a412f893208bc6c2412b89060dcc2744127892e332208fc87310e20bec437410b90e20bfc44141059ad2220a051c0a30b0d03ee5508aaf080a2ada076c14f18e22852075c001172d03a65cb8135168103965e0826d17d9038e5e18ad7042e2f9206dc009131903564c98503131902ee0048994816f00244c940b18012254a056c009132102ae0048810815300341b08cd6802702fc009409f84320bba048c02b06f5023e1b983368107041411b40798882378a037c10d01d9016602d806e800b0244002401d888e04fa00dc3ab0331004e1fc864e8013006c2d1801b0026002402c89ad11ba167404f801c80b3023c4d680790b3a0164041809f9bc2205a041c85519520be417e830b140101662ce891911861fdc0418058811f26b403c859d087600441ee84570d0a191c33d82d70cf203bc047815f1b3a027c0b48de11011027e42a894d010e34d4500408f92320c84041c2f905fe0c2c4814079935a1674008843b11ba)) (q (ReplayFast.packedGroup 6 0x8ac11182310466000408c811715562e1c5b28b3f14b207c404f8b888003000405682230462003c06180ef03360b045558b8716ca2e14241808d0a460dc407640c38466066c5c440b3815a088c1188233001e146c29885370482067c5558b8b170e2e245b28b85097e120c1b8808d09f902b6000810a80e3121c059400f8002003c07780ad00e204b443982a90556053a056c0ef025a228411c80718cd60cb4661404983c607bc038400f8b42003c00085a501de0c5464c402f95ba2b6c28e8ade801f00042d280ef065a3212000c00f10e605ec000802f0022050c6bb8009045605cc15b82b5038a08f43eb402f801205cc01782b70fc900be00082310b06161400483250c8a2a7422c845b086e0f244cf8cbf115e0f641eb87c50482030a007c12d0012000413681730b3a02b4007802f107232e43fa400f82e604b4133800e805f211c4f982671145003e0af88fa800300042c180110202012401781c7001e082c0848cc302c9082e2d18036838f04440d0404983360006024857d0b0a071c000402f820215f42c2802e809301242c1817300222eb45a5827d04e62c645bf820b18da0d4a105c2d5020101262c18b89175a00440b9827b04e22c645bf8049189907ce4c8806b10e507a611b81728243048463541c7805e04020e2c1730342021a0b4c56b0b4902ce1a780b2805f0b4416a802e82a3159c10841458a6e14cc0a6413783d62ce2098c169182904ae0d080e881930abc49a407183d207cc532400f84ae0ab4007807104960324563821b17a901c6007814504ae00b41a78151026e086c0478bc70caa2f540fa85c3002205cc12481c71642119c0d68af501e6014c095813100e104de55f81f5158e00440e38137038905460078055028b095c0a2821b17ae05445ea414584ae2b245618151057d003e12b8acd17ee03241258bff17ee05445fd848702e600441698249038e0714594820b08ce002c0a2800f0c960a4c3168ae703b62f2a169c34f03be07d45e580b3894a12dc1a786910d2e19342e08085016605220cbc19701d50b3660882cd1811008e02e80228597044401b415180220a541154125824a04840a842c9824e0b1603f80b0857f2fdc10d8ac6857726d427089a082b3056457f42b398222a3411ac1f317ed026e11a8a9e80cf15ec033400f838a071c007809a80eb0aec03a424f805a093a082c105016d0ac629981a6855f01ac4334165825a0592017c2db005d057e0af843b05ba05ca11cc173116e22e46e08890829f05cc0a78dc10fd5080e1a58033090e0dbc10141b1847200240d842ad97b22ff410d8aca82e70044058416582ca1f8c44482ad111d00be0178172836306c445883d3115106c61f483d7114d063612083f9048609e4157818d030e06c2157c24304f214cc6cc42ab91060c8c43742a99176224c19187e8803306ac0118019009a0e7a127c487069e02ba10ac215049d007e10a801e854f085463342a3842a27e20f0c21503c1076610a81d8841308541044155842a35c200ec1550039019e10a8066853f08543134015842a005214ec21506ed05ce10a817285330854346417d842a05f2124c215049106d610a81b4852f08546c240ff842a03fa14ac21518850a4666a801c851f08546094211842a0842146c21519590a2e10a8698851308541be4287842a105213fc2150b5109e610a8c5884a708541294275842a1a0a137c21514d908be117801c845708ac00e426d85d60072116c22d003908c6118801c818b031400e422184420072112c2250039088e111801c837f06fc00e41c7842a071a0e2c2150389091e10a82468483090400e423f847e0072132c21509f5033e10a80ce821708540854101842a040211ec23d0039098e279801c818722cc0048a1e8183030c00e40078c5a001a00cc0190181096e00c8cd880f7006403d425380321af2128c01908fd08ce2c18232849f31240d3423b921600244304239941a283c50d83d3144908de0ce8087810e08dc13b83d0846f2e3413e8b3e810f021c58e42338466042a109c22d18b1083611681f51af1082e105820d17d209d45ff420d841609ec1378bee84172cdc5918271165108160008ba483ab1cc400486ee83a714d40d341af803206bc68240b1816221b20d3c23b158a00720cac5570b55063e10588b082f3285c00488ac817f02fc1b0835c82eb08dc49741718232051a043c0871619057600083ce829f1f7c03588328147028c1094133824e048c08e412d80d602b204dc46b04c9021e13c8b0480f330e41f484af0a5501de00c809a80d7002403b80ab18ba021c03581a10cd601e2076c4c3188e0812035c06b001201dc0558c5d010f19f4617808680d701ac03cc0ab001201e403bc0770161021e5e2896480f3099c4bb407780ee16740ae407781da0574096807701da02ac0ae80090ce20c541438087131e053c0998c9f047a04cc684800900f2098c66d893080f3030c03c415d82ea03b6004829e810f00244ee814f18ba19f46178a210266342413f8a1318e208f43e7407998ba19ec30484bb05ae10ec099833f196e328c0ae83310aee06540c7407780ee16840b8407782e2168c62e867b0012250c1548009128602ac62e867d185e021c1888171026601e44ef8a2700ee03b43e84079862201e20b8c08702e216740bac311015600244cb807998ba) (q (ReplayFast.packedGroup 6 0x5401c4027800200146068007002a00f456a803f006203e454681fb004d00c6000800700622a34011801503f61eea018c00100822f4c0008007044200c45f140418046001c00a81f50f7500fe000803d15aa00146068023000e13fc00a8aff01160eac07a805b17a600fc5468053039e08845f1403f83ee017a01ec22d000d00e60fd80ca800b001c0028041044100160008023000e02e40fd81f5151a30445e9813f1ac2184c33b800500723024243834f096d00e61a08006800b00040038be3017207ec54681f517a6008c6b0860b03ae00c409f80c9098a00541b482cd052a0e3456a808d040e00e40c28aff01e600140bf81968073000413580231ac2183c3188bf7000e3004161829b05062cc40a982bc806300040118007045a01a40468ad48047000400381df007a00e456a803115fe01c407a8023181900f6000800703be00c457f803d151a037456a403d802a00f2018c00100620aca01ec0cb045900e6059822c8063001c0ef8015004f017401f8080800f00c4003802383be02e2003c0310046010400340238002127c60840078002304400080270046069c04e8007151a00c45e08015091202442fe86070c5a19dc0ab84b70a360d3c604814707120dfc01c803d0862028c6c58168807b00040c48b968073000404e801501ae17e40288d5917a5008e0008007151a00c40138bc1008200e430386771822122424f84b7000200541a78d3f1811001e01885370002304400a803700022f04244802717ee008c00a81b70bfa18b412681f917a6001c068808317c500c60008bc117ee00c40f78c108077049c058403180023044000802700762a345fb8023181a2f04244849f0a4233c40008bc1036e06ec018829915a9008e000805d1782039413b81d5166200f409181af0046069a01dc001178200ec0008c0d09fe30445fc8489030100ee00a80428073000407740278002009c57f8bc1002a0214546803b007208945f184610c3216bc030807d17a50186000816f1ab500e600084ff010a2a340138aff016600e40ef81f9181a2fe45e9801b097a1314030403980020214546802715fe2f0407f80b31812077c0fc8bf7007212545e98d6504d609dc0728c6d16610216000802715fe2f0400a8101019637a40ef8369020a03fc6088c090912127c1a78ddb010904160008aff09fe005460683c301ee0eac3e680090f550406000822517c6118430c8c5501df02446084041802a0a3a013c00115fe2f04020802681bb03cc038c0150379010600a804103be30fa020c00100823024608849f1782122456a801500e22a340798053069e372c30e85c30cee12d428d803680e3005403881f9187d02e600a8c3e80e300045e08c1115aa00c400a8bd31ab6182c2ff828f18a501060008bc11822122456a803117ee07bc0208a8d182e00040798bf70062022c00a82450c0a172c5cb8171051e31e2020c00117820054020807d17a636246b2402780022bfc56a808b09fe005460680f50756009c5468c1117ee07bc0768bd303f2017e1e287bc804f000457f8c0d15aa3044244849f0a4207c41a88134802b000405c8c11004e2bfc0808a8d00a603c40648119181a017c56a83511b9616ec2e6808b01ba00040808a8d004e2bfc02f8ad5017230440648119181a0d446e585c30cee01c45e08489002a069c1d483ab182a30ec24e84b681d70d341b783b51b95016e02d818a80e30004075807117a503ae05c81f502e901c6075800100be2b540808a8d0172304403885dd181103b602d819081d708f40ba80b9800203b40008c11000208d202fc0010381009e00081c2802b000405c805f151a00546048537181a0d34013810306ca2b52015c0091149009e00080eb048600ac6ae8c1503b6005402f8537151a3024606834d15fe0e54013406182722f8a015c5370002017c5468015181230341a680eb00c22bfc2988c1518fe009e1d5899a802b000402f8a8d01d6090c05c851b01e2009c60882410426040c0898bc115fe303401581f10912014c1a880730b8619dc25a849d002a076a013c0010a6e304400080eb0486009c57f824104f205f40d340278002017c5468c0d06a22b5401380eb0486146c0788053048209e45e081a703e212240f08073182a170c24f848080bf000407582430172146c078805f021e09040838d5f022e076c56a8aff182a3044606846707560a5c0d3827504060d1460440eb80022f4c07580ed81de2a32075c001048603b40758c1106a214dc60640ed800200b4015802718122f041098ad481d7000428d80f1182202bc2428c16819300045cb40b981d600040768bc102022a34015824107f230341b4851b01e2041456a81a7048630441a881f1091202bc0648bd3001205f405c8afe820b00040808a8d01da2f041fc8c0d0a62090c0818c15199a2bfc60883ab03e224e4035886882030004077c115172d03b60c680eb80020742031c103021e018a074c0011729038e0008a5a81b3000407540d5800203a2021c00101aa0b2402181a1187a030a06ac0010255030e0008260812700046f540498092078c04981e514cd024e0f880d8804700ec04980228167043c06540ad816e027e28b80e301aa002408240118b020822007c127058a0006056822b001e000411e8011028607a2000c00102e605d415a82b910210006059824d015a) (ReplayFast.packedGroup 6 0x41202bc02f019611246f4834103f60a3c56c8a47026e2b6a017c02f00ab04440898040805f0044224802f0576010e021858102322b72017c02f016d010e2c08ab4805f01fc004802f089221da017c43308ae19fc35486f309fe160408c802e804f04640404011848214cc29b80110086009c00081150125009e29985370a62090412180f1004e25240038005022a041c0aa8469039a0224051804100e2016401e4027848200442998026808709042998011048609e4013c043000d00461218026800f0044003814f000100b606d88788023001c0008057005a004402a809100c2017c07980730379015e03b801180ae03e40038011000101de07c813100aa0244030802d013603cc0de8217000e035c24a828501d603d4039c11901ed018602b822700aa03e40168037021203da02ac0f900aa0176078803680ab06f402a80d280af001c000802d01f204b401b4055823201fa016c00700aa025c003803700020f240d9805509b6018410f861f0d4e024404f80ef00ae001c072802d01e2043402e80ed01860d3c0f580730b7618b46ad852880c3024404f808f000e000401b80f1021a0374030814100ed023e048809f000e03cc0de80010232023c03880f303fe03a2047c1bd000e03fc00040558122027c0038005000203e402a80ff006d015602a80e50172032401b80f103fd015601b80f1021a015404786550b8604ec030807703d6052209dc08f0caa170c6e5813183be091a02ac0ed00aa03ba07fc119019d03e600385370001027e0fa89490196027c06980d982320362069c0070001027e0fa8007048e025e29a800080230a7c145801104ca16941c784d08123001c0008537006e001c000811901c5001e09880ff0196077c0de80d3000a04ec28d80970a6e14c409a8091043a054c0034091813e03e4048409783be07d404b41538a6e03b40408351028d04ee07f8036826303fc0988013006d04c66f480ff81fe090c0ba80ff048609e408540ff81fe044408980d3016e00c409d80d881ff034c05b85dd025a0014082852301fd04b608c80d48037006c07a40d381a6125c2ee8343067a00341c5829f028e03d409683510261019e217806682a311240a880b2829f044c14741458226025c01b822c819f038c074834f01a1030e072824f01d9025e0a285370002030c0658013068207f2013c111021e044c0718175004e053c05b824101b2000404b80470026033a0a7c111021e038c0ba8027000a044c020852301d1009e0c3802903da009a0a6c04101a20d2c0744137869e051a095c2a10325031e12c898a818708fc0ba40959aa607c409b4013802604ac0238095018e030c13c40c7802604ac04a8047018e04ac0878243021605d2095c533002606641fc828e8187090c06340138a6617740a6801307f2032a009c01304f2032c299812b02ea030c1a181d900860122061c1750a7609d40244043822a0352009c3970732053c021801302a609e4088826f0185054e12180438bba0e64021414f870a0e5c218414d8486010a09cc13901e9000600081468297097c4bb4147843226220a2c24302e904fe0888040824f0084093401b8232006a015ca0b07c60fa401540018002059a09cc00103a5026e000809a826b00040a2413380020722098c001040104b6000820e82570004158412380020a4208fc0010429042e0008160820b00040a641038002106a080c001037103fe00083e48043000401040f780022d7a07ac001176903be0008ac081db000456940e580022b3a06ec00115f1035e0008bdc81a300045c840c98002301a05cc001179902ce0008588815f000457d40ad8002303a051c0011731027e0008aba813b00040d34091800229a2042c001171d020e0008bce81030004568407f80022ab203ec001177901de0008af280e300045ab406980022fca030c00115f9017e0008af080bb000454f405b80022d9a01fc00117c100f60008ae88047137c002400f804604cc000800f00b6000c2ce80b7007a00fc163809e807b003c00180370046049c025803d0716075402e825b0d950176000800f00b6000c2ce80ac80b7008c6d0812680a700046054051836202da022c19b003500f60008003034e003c16580010079000e000800f09da146c1b4856f0a6e14c40a5813102b6000c24184bf09ca1a7c33380430002069c078810f0206058c0ac83511ba5008e000803f001e008c05b84ed02da0ac2011c001007e003c0118045176a04640f340458002008c0d3857b007e02c40ea83c900fe01141af8d2d058e072c025807707810116000800f0046146c2ce809e80470004022800f007e044c0a5802302b501161c3803f022235341c9851b036201060008b92807f082c007403d84c2003a00dc00103cd003e00d800e806300045fc402980022d02013c0011701008e29180048037000413181a7018a008200ac12d023d001e0008a8f1512290c25f8028800700040018531182900160008b97002a0682001c015000e009c00181f50195000e0008bd3000200f40188a8d000a30340118c1118420d4401f8aff003603b422f8003015d00fe0008005181a00c45468c1106a200f401f81ff15a900fe0008027000e00f40188a8d000a30346108c11049e302402681b4807b00040188a8d004e0014606800701f203dc56a8aff008a06d2018c027000e)))) (q (q (ReplayFast.packedGroup 5 0x11c1178101000a01bc28e80a2805714dc05b4009801200aa052c00901790286004886e813f00243ed409b801221ea04cc0230175003e001800e812f002443940958b4602da007c225045a003a004c009015501ae00880b6801305ec62e867b05ae01ac00488d71b72263a03ac3eb02f501b60368db107d212bc33e8649185e0d5c03a4093862e180c1dd8192810b040c0424091847e02da047c0f107fd01ee07883fc80ef03c40ce407381e20932033c0f10341018e08d81bc80c303040de405f87f206f202cc1190379015e08481bc80ab04540de4051822e06f2027c10f0379011e11e81bc808b03840de404381be06f201bc1070379004600881bc805f019404a402b8436367a00ac01505c1009e0018122803f000c153401b8006099200cc0030545004e00182628017021c05840038016000c00880190195000e00580110026000c09a800b051a00440138229187a37a402385370739000e0018de90271002e01b800b003e004c00d80430265006e005801f01b1002e00f800b0036003a005c00b003704bc003400b803e002c009802b0036033409f401b8026002c00f801b005737a41fd80f4803f004c01b8055004e007c015828d01420a7a015c247006e004c003811703f60412005c0370016045c003400b806e002c0158107000d00ae14683c08017002c01b81130222004c020400b806e091c01583f5021a045c08c802f013a0a74143859d008a02940278d8d0015013e0b5807b0635002e005804f028607f408e812b03b900be01b802b023204341fa809303560a2414e849904a60d8c128402b848e004c07a801983f6001a009c02b028e00640de83d507da0fac01389b509da004c28c818e8057051c00c802f0379006601583c9003202fc0a883c90032051c0078051022217740ae4051804e06a4059401989e20044013806700320144003402d87a600b2028c011021e01441c182c68033015c00c829f001d006602b842d09e20f2401380591a2a083409280630031016621683c90bba0ce202bc0270792026405440278892009c0158449004e06f401cc147005f0fac1f081788057004405b814700560f7c0bc4027804e029c0178581007204b41474039805e001c08b8038805f160401380a7020a001c0fd80cb0022091a013c449004e00bc6f4404382220812017c10f000d009e013802f033a0a3c558402f805e07ca013c02f0892004405b8027113e22744508cf309c219ec32d8379028d009e0218011016e112415d84e1133e004405b84490866015c2c08129004e03ec1a080d480af01ac67981770d5619ec11d841f0cb602d2017c581089200bc6f48057051e) (ReplayFast.packedGroup 4 0x14dc03d8000801b0074006801d002606940c181cb0002167c03d400d8a6e009c2d2400980ce0002002c0010a6e0172000c00100220014000817500a2042a002c00100be02dc0a383c906d200640ba84af001a018400e80ed019208bc1108033000a002401f4019800200460288042801b000c05d84df0a5a1ab454e80079a6e05ea000c0970002004405b8147005a00340008011016e051c01d801f03be011c00c800704aa00dc0fc81fb015a014c0348081015e020c04f807d095a0adc134401f816e05d42578052801b051c0088001001a02dc0ba84af005a014a006c011016e011c001809880030034000800d028e01540a6400d86be003401b83c0801b003401884970bba0d7c010801118ea007c02381751aba00ba021c007008d00c601d800d00c6010c00880b7008a0d0c0268031007632fc2198011016e051c27f811f008e05d403c817a808b00ec031846708d2126c04e827f008e05d40d6802e801b015c006849b000e0f0c1af80210089003601d804900ae0f0c1af802106860034026811f0089012602b83c306be00840088497003e1774022c04702ea3574024403b80c2013c0034021808a0f0200ec02100b2019c010400b803a002a010c0210bba021c01d402f805e038a025c537011d00862ee804b004101be07481df028a)) (q (ReplayFast.packedGroup 3 0x1c007800502420a040128010800b001c00281bf018a049a005c00100ce001c002822d0015005e0028090801f003c00340158a36006a009c3110295004628d85a4801b14dc0398000800f0024002801107e601fc006808b011a00f402d8221000a002400383f30002004c0738073002e002a009c01101120fcc006c001000e0024002801d06d2034403f8033014a172462a801d01a202dc03981df034600a40fa81fb00dd001e003814700120074067400780220fcc00685a500220fcc004800d000201cc0fc81fb00ca077c002801d0792024c6428015000e175407e80d1005201c409e8084800f02ec33f80068023) (q (ReplayFast.packedGroup 2 0x4025400580da0012004c3ef0009001e0008005002a008a002c09702f600040028095017601ac15280c7006a0972002c0a1012a02ec00280070162065404d4007800a001c04a82cf0175001e000806b002601dc015803900810016152825c800300140008075028d0016002800900810016006800b002e) (ReplayFast.packedGroup 1 0x9f02f6051c0028175000600040234005800a025a000c06702f6002400080408007000c00380ba8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18829 : (runProg 6 (evenMask 217) (s18829,get4 s18829 0) p18829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  intro h16 h23 h30 h64 h78 h87 h88 h92 h96 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2278 107) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have good : Claims4 f s18829 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4938 u23 23) u76 76) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1064 u23 23),(R Z5742 u106 106),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7772 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3491⟩,⟨⟨(R Z190 u100 100),(R (R (R Z5113 u23 23) u78 78) u87 87),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1339,(R Z6842 u92 92),Z1339,Z1339⟩,Z2522,Z3762⟩,⟨⟨Z381,Z5261,Z381,Z381⟩,⟨Z1578,Z7159,Z1578,Z1578⟩,Z2792,(R (R Z4172 u78 78) u112 112)⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5537 u23 23) u87 87) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1973,(R (R (R Z7353 u16 16) u30 30) u92 92),Z1973,Z1973⟩,(R u128 Z3198 128),Z4624⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4980 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1122 88),(R (R Z5777 u96 96) u106 106),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u45 Z2311 45),Z3553⟩,⟨⟨(R u65 Z237 65),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1397,(R Z6901 u16 16),Z1397,Z1397⟩,(R u49 Z2577 49),Z3818⟩,⟨⟨(R u65 Z437 65),Z5312,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z7217 u92 92),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,Z2846,Z4252⟩,⟨⟨(R (R (R (R Z829 u76 76) u78 78) u96 96) u112 112),(R (R (R Z5561 u23 23) u87 87) u112 112),(R (R (R (R Z829 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z829 u76 76) u78 78) u96 96) u112 112)⟩,⟨Z1992,(R Z7379 u16 16),Z1992,Z1992⟩,(R u128 (R u124 Z3295 124) 128),(R (R Z4741 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5008 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1243 88),(R Z6721 u92 92),(R u88 Z1243 88),(R u88 Z1243 88)⟩,(R u45 Z2336 45),Z3615⟩,⟨⟨Z286,Z5197,Z286,Z286⟩,⟨Z1466,(R Z6950 u30 30),Z1466,Z1466⟩,(R u49 Z2687 49),Z3875⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R (R Z5419 u23 23) u87 87),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R Z1780 u100 100),(R (R Z7298 u16 16) u30 30),(R Z1780 u100 100),(R Z1780 u100 100)⟩,Z2963,(R (R (R Z4401 u23 23) u87 87) u112 112)⟩,⟨⟨Z926,Z5597,Z926,Z926⟩,⟨(R (R Z2044 u99 99) u111 111),(R Z7457 u30 30),(R (R Z2044 u99 99) u111 111),(R (R Z2044 u99 99) u111 111)⟩,Z3357,(R (R Z4815 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5065 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1301,(R (R Z6774 u16 16) u116 116),Z1301,Z1301⟩,(R u49 Z2495 49),Z3680⟩,⟨⟨Z333,(R (R Z5231 u23 23) u87 87),Z333,Z333⟩,⟨Z1516,(R Z7037 u16 16),Z1516,Z1516⟩,Z2750,(R (R (R Z4068 u23 23) u76 76) u87 87)⟩,⟨⟨(R u45 Z625 45),(R (R Z5520 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u109 Z1925 109),(R (R Z7318 u16 16) u122 122),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u45 Z3121 45),Z4512⟩,⟨⟨Z991,(R (R Z5693 u106 106) u112 112),Z991,Z991⟩,⟨Z2062,(R (R Z7600 u30 30) u116 116),Z2062,Z2062⟩,Z3433,(R (R Z4910 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4960 u76 76) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,Z5752,Z1076,Z1076⟩,⟨(R Z2178 u44 44),(R Z7778 u30 30),(R Z2178 u44 44),(R Z2178 u44 44)⟩,Z3498⟩,⟨⟨Z194,(R (R Z5117 u78 78) u96 96),Z194,Z194⟩,⟨(R (R Z1355 u92 92) u122 122),(R Z6850 u30 30),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,(R u49 Z2526 49),Z3767⟩,⟨⟨(R u88 Z387 88),Z5267,(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1585,(R Z7175 u16 16),Z1585,Z1585⟩,Z2808,(R (R Z4198 u23 23) u87 87)⟩,⟨⟨Z752,(R (R (R (R Z5542 u23 23) u87 87) u96 96) u100 100),Z752,Z752⟩,⟨Z1980,(R (R Z7358 u16 16) u92 92),Z1980,Z1980⟩,(R Z3209 u122 122),(R (R Z4673 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4986 u76 76) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1131,(R (R Z5803 u100 100) u106 106),Z1131,Z1131⟩,(R u109 Z2317 109),Z3560⟩,⟨⟨Z249,(R (R (R Z5160 u78 78) u100 100) u112 112),Z249,Z249⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),(R Z6921 u16 16),(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,(R u49 Z2591 49),Z3829⟩,⟨⟨Z459,Z5316,Z459,Z459⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7253 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R Z2864 u24 24) u64 64),(R (R Z4372 u23 23) u87 87)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5570 u23 23) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1996,(R (R Z7388 u16 16) u116 116),Z1996,Z1996⟩,Z3318,(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5031 u76 76) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u88 (R Z1250 u87 87) 88),(R Z6732 u16 16),(R u88 (R Z1250 u87 87) 88),(R u88 (R Z1250 u87 87) 88)⟩,(R u109 Z2363 109),Z3620⟩,⟨⟨(R Z295 u78 78),Z5207,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1490 u30 30),(R Z6994 u92 92),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2708 113),Z3880⟩,⟨⟨(R u43 Z516 43),Z5435,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1841,(R (R Z7302 u16 16) u116 116),Z1841,Z1841⟩,(R Z2970 u60 60),(R (R Z4407 u23 23) u87 87)⟩,⟨⟨Z932,Z5631,Z932,Z932⟩,⟨Z2049,(R (R Z7526 u92 92) u116 116),Z2049,Z2049⟩,Z3375,(R Z4844 u112 112)⟩⟩,⟨⟨⟨Z156,(R Z5081 u78 78),Z156,Z156⟩,⟨Z1306,(R Z6784 u30 30),Z1306,Z1306⟩,(R u113 Z2507 113),Z3707⟩,⟨⟨Z348,(R Z5238 u100 100),Z348,Z348⟩,⟨Z1552,(R (R Z7059 u16 16) u30 30),Z1552,Z1552⟩,Z2759,(R Z4116 u76 76)⟩,⟨⟨(R u45 Z634 45),(R (R Z5524 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1943,(R Z7324 u16 16),Z1943,Z1943⟩,(R u109 Z3143 109),(R Z4532 u106 106)⟩,⟨⟨Z998,(R Z5701 u112 112),Z998,Z998⟩,⟨Z2066,(R Z7693 u92 92),Z2066,Z2066⟩,Z3452,(R (R Z4919 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4969 u23 23) u76 76) u87 87) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,(R (R Z5757 u96 96) u100 100),Z1093,Z1093⟩,⟨(R u43 Z2224 43),(R (R Z7787 u30 30) u116 116),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3505⟩,⟨⟨(R u1 Z206 1),(R (R Z5133 u78 78) u112 112),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1359 u92 92) u122 122),Z6857,(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,(R u49 Z2530 49),Z3794⟩,⟨⟨(R u88 Z393 88),(R Z5283 u100 100),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1610,(R Z7180 u16 16),Z1610,Z1610⟩,Z2834,Z4212⟩,⟨⟨(R Z774 u111 111),(R (R (R (R Z5546 u23 23) u87 87) u96 96) u112 112),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1984,(R (R Z7363 u16 16) u30 30),Z1984,Z1984⟩,(R Z3235 u64 64),(R Z4692 u106 106)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4996 u76 76) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u88 Z1135 88),(R (R Z5855 u106 106) u112 112),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3585⟩,⟨⟨Z262,(R (R Z5173 u78 78) u112 112),Z262,Z262⟩,⟨Z1419,(R Z6926 u16 16),Z1419,Z1419⟩,(R Z2649 u60 60),Z3843⟩,⟨⟨Z471,(R (R Z5373 u96 96) u100 100),Z471,Z471⟩,⟨Z1731,(R Z7261 u30 30),Z1731,Z1731⟩,(R u128 (R u88 Z2875 88) 128),(R (R (R Z4382 u23 23) u87 87) u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5575 u23 23) u87 87) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2017,(R Z7406 u116 116),Z2017,Z2017⟩,Z3324,Z4772⟩⟩,⟨⟨⟨Z88,(R (R Z5043 u76 76) u106 106),Z88,Z88⟩,⟨Z1254,(R Z6764 u16 16),Z1254,Z1254⟩,(R u45 (R u43 Z2394 43) 45),Z3637⟩,⟨⟨(R Z299 u78 78),(R (R Z5222 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1494,(R Z7003 u30 30),Z1494,Z1494⟩,(R u113 Z2718 113),Z3910⟩,⟨⟨(R u43 Z531 43),(R (R Z5510 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1856,(R Z7307 u16 16),Z1856,Z1856⟩,(R u43 Z3016 43),(R (R Z4416 u23 23) u87 87)⟩,⟨⟨Z960,(R Z5642 u106 106),Z960,Z960⟩,⟨Z2054,(R (R Z7534 u30 30) u116 116),Z2054,Z2054⟩,Z3390,(R Z4867 u96 96)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5104 u23 23) u78 78) u87 87),Z163,Z163⟩,⟨Z1311,(R Z6796 u92 92),Z1311,Z1311⟩,(R u113 Z2511 113),Z3716⟩,⟨⟨Z353,Z5247,Z353,Z353⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z7073 u30 30),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,Z2777,(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨(R u109 Z663 109),(R (R Z5528 u23 23) u87 87),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1959,(R Z7328 u16 16),Z1959,Z1959⟩,Z3163,(R (R Z4568 u96 96) u106 106)⟩,⟨⟨Z1005,(R (R Z5711 u96 96) u106 106),Z1005,Z1005⟩,⟨Z2072,(R (R Z7733 u30 30) u92 92),Z2072,Z2072⟩,Z3458,(R Z4925 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4974 u23 23) u76 76) u87 87) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1102,(R Z5767 u96 96),Z1102,Z1102⟩,⟨(R u45 Z2301 45),Z7819,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3521⟩,⟨⟨(R u65 Z227 65),(R (R Z5143 u78 78) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1364,Z6870,Z1364,Z1364⟩,(R u113 Z2555 113),Z3800⟩,⟨⟨(R u88 Z399 88),(R Z5302 u106 106),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z7184 u16 16),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,(R Z2838 u87 87),(R Z4231 u106 106)⟩,⟨⟨(R (R (R Z825 u76 76) u78 78) u112 112),(R (R (R Z5551 u23 23) u87 87) u100 100),(R (R (R Z825 u76 76) u78 78) u112 112),(R (R (R Z825 u76 76) u78 78) u112 112)⟩,⟨Z1988,(R (R Z7367 u16 16) u30 30),Z1988,Z1988⟩,(R u128 Z3246 128),Z4720⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5002 u76 76) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,(R Z5868 u112 112),Z1140,Z1140⟩,(R u45 Z2332 45),Z3606⟩,⟨⟨Z269,(R (R Z5186 u78 78) u112 112),Z269,Z269⟩,⟨Z1427,(R Z6936 u92 92),Z1427,Z1427⟩,(R Z2653 u60 60),Z3861⟩,⟨⟨Z478,(R Z5398 u112 112),Z478,Z478⟩,⟨Z1755,(R Z7293 u16 16),Z1755,Z1755⟩,(R u49 Z2902 49),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨Z906,(R (R (R Z5580 u23 23) u87 87) u112 112),Z906,Z906⟩,⟨Z2022,(R (R Z7448 u92 92) u116 116),Z2022,Z2022⟩,Z3339,Z4782⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5050 u76 76) u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1278,(R (R Z6769 u16 16) u92 92),Z1278,Z1278⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3665⟩,⟨⟨Z318,(R (R (R Z5226 u23 23) u87 87) u100 100),Z318,Z318⟩,⟨Z1499,Z7016,Z1499,Z1499⟩,(R u113 Z2726 113),(R Z4055 u76 76)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R (R Z5515 u23 23) u87 87) u106 106),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u45 Z1892 45),(R Z7313 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u45 Z3113 45),(R Z4480 u100 100)⟩,⟨⟨(R Z984 u87 87),Z5661,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2058,(R (R Z7592 u92 92) u116 116),Z2058,Z2058⟩,Z3413,(R (R Z4906 u76 76) u78 78)⟩⟩,⟨⟨⟨Z167,(R (R (R Z5108 u23 23) u78 78) u87 87),Z167,Z167⟩,⟨Z1322,(R Z6809 u30 30),Z1322,Z1322⟩,(R u113 Z2516 113),Z3758⟩,⟨⟨Z366,Z5257,Z366,Z366⟩,⟨Z1572,(R Z7138 u30 30),Z1572,Z1572⟩,Z2783,(R (R Z4152 u78 78) u96 96)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z5533 u23 23) u87 87) u100 100),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1966,(R Z7346 u16 16),Z1966,Z1966⟩,(R (R Z3184 u30 30) u64 64),(R Z4596 u100 100)⟩,⟨⟨(R u88 Z1021 88),Z5730,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2091,(R (R (R Z7739 u30 30) u92 92) u122 122),Z2091,Z2091⟩,Z3465,(R (R Z4932 u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4943 u76 76) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1065 u23 23),(R Z5745 u112 112),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2174,(R (R Z7774 u30 30) u122 122),Z2174,Z2174⟩,Z3493⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z5114 u23 23) u78 78) u87 87),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1341,(R (R Z6843 u92 92) u116 116),Z1341,Z1341⟩,(R u49 Z2523 49),Z3763⟩,⟨⟨(R u88 Z382 88),(R Z5262 u106 106),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1579,Z7160,Z1579,Z1579⟩,Z2795,(R Z4176 u78 78)⟩,⟨⟨(R Z747 u16 16),(R (R Z5538 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1975,(R (R Z7355 u16 16) u92 92),Z1975,Z1975⟩,(R u128 Z3199 128),Z4636⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4982 u76 76) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1123 88),(R (R Z5778 u96 96) u106 106),(R u88 Z1123 88),(R u88 Z1123 88)⟩,(R u45 Z2312 45),Z3555⟩,⟨⟨(R u65 Z239 65),(R (R Z5156 u78 78) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z6917 u16 16),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,(R u49 Z2578 49),Z3823⟩,⟨⟨(R u65 Z440 65),(R (R Z5313 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z7244,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,Z2852,(R Z4280 u100 100)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5566 u23 23) u87 87) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1993,(R (R Z7381 u16 16) u122 122),Z1993,Z1993⟩,(R u128 (R u124 Z3301 124) 128),(R (R Z4746 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5010 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 Z1246 88),(R Z6722 u30 30),(R u88 Z1246 88),(R u88 Z1246 88)⟩,(R u45 Z2337 45),Z3616⟩,⟨⟨Z289,(R Z5202 u106 106),Z289,Z289⟩,⟨Z1477,(R Z6961 u92 92),Z1477,Z1477⟩,(R u49 Z2688 49),Z3876⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z5421 u23 23) u87 87) u96 96),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R (R Z1781 u100 100) u106 106),(R Z7299 u16 16),(R (R Z1781 u100 100) u106 106),(R (R Z1781 u100 100) u106 106)⟩,Z2965,(R (R (R Z4403 u23 23) u87 87) u112 112)⟩,⟨⟨Z929,(R Z5602 u106 106),Z929,Z929⟩,⟨(R Z2046 u111 111),(R Z7458 u30 30),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z3359,(R (R (R Z4816 u23 23) u87 87) u96 96)⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R Z5069 u78 78),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨Z1302,(R (R Z6777 u16 16) u122 122),Z1302,Z1302⟩,(R u49 Z2496 49),Z3684⟩,⟨⟨Z335,(R (R Z5233 u23 23) u87 87),Z335,Z335⟩,⟨Z1517,(R Z7053 u16 16),Z1517,Z1517⟩,Z2754,(R Z4076 u76 76)⟩,⟨⟨(R u45 Z627 45),(R (R Z5521 u23 23) u87 87),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u109 Z1930 109),(R Z7321 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u109 Z3134 109),(R Z4513 u96 96)⟩,⟨⟨Z992,(R Z5696 u106 106),Z992,Z992⟩,⟨Z2063,(R Z7601 u30 30),Z2063,Z2063⟩,Z3434,(R (R (R Z4911 u76 76) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4966 u23 23) u76 76) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1089 u87 87),(R (R Z5753 u96 96) u100 100),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u43 Z2221 43),(R (R Z7782 u30 30) u116 116),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z3500⟩,⟨⟨(R u1 Z195 1),(R Z5126 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1356 u92 92) u122 122),(R (R Z6851 u30 30) u116 116),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,(R u49 Z2527 49),Z3771⟩,⟨⟨Z388,(R Z5269 u96 96),Z388,Z388⟩,⟨Z1588,(R Z7177 u16 16),Z1588,Z1588⟩,(R Z2810 u23 23),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨Z758,(R (R (R Z5543 u23 23) u87 87) u96 96),Z758,Z758⟩,⟨Z1981,(R (R Z7359 u16 16) u92 92),Z1981,Z1981⟩,Z3211,(R (R Z4675 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4987 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u88 Z1132 88),(R (R Z5807 u100 100) u112 112),(R u88 Z1132 88),(R u88 Z1132 88)⟩,(R u109 Z2325 109),Z3572⟩,⟨⟨Z256,(R (R Z5166 u78 78) u106 106),Z256,Z256⟩,⟨Z1414,(R (R Z6922 u16 16) u92 92),Z1414,Z1414⟩,(R u113 Z2614 113),Z3830⟩,⟨⟨Z460,(R Z5317 u96 96),Z460,Z460⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7254 u92 92),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R (R Z2865 u24 24) u64 64),(R (R Z4373 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5571 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z2006,(R (R (R Z7390 u16 16) u116 116) u122 122),Z2006,Z2006⟩,Z3320,(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5032 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u88 (R Z1251 u87 87) 88) u96 96),Z6742,(R (R u88 (R Z1251 u87 87) 88) u96 96),(R (R u88 (R Z1251 u87 87) 88) u96 96)⟩,(R (R (R Z2381 u78 78) u106 106) u112 112),Z3632⟩,⟨⟨Z296,(R (R Z5208 u23 23) u87 87),Z296,Z296⟩,⟨(R Z1491 u30 30),(R (R Z6996 u92 92) u116 116),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u113 Z2712 113),Z3881⟩,⟨⟨(R u43 Z519 43),(R (R Z5494 u106 106) u112 112),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1849,(R Z7303 u16 16),Z1849,Z1849⟩,Z2971,(R (R Z4408 u23 23) u87 87)⟩,⟨⟨Z934,(R (R Z5638 u106 106) u112 112),Z934,Z934⟩,⟨Z2050,(R Z7527 u92 92),Z2050,Z2050⟩,Z3378,(R Z4849 u96 96)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5088 u23 23) u78 78) u87 87),Z159,Z159⟩,⟨Z1307,Z6786,Z1307,Z1307⟩,(R u113 Z2508 113),Z3708⟩,⟨⟨(R Z349 u87 87),(R Z5241 u106 106),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1554,(R Z7061 u16 16),Z1554,Z1554⟩,Z2768,(R Z4120 u76 76)⟩,⟨⟨(R u109 Z657 109),(R (R Z5525 u23 23) u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1953,(R Z7325 u16 16),Z1953,Z1953⟩,(R u109 Z3147 109),Z4540⟩,⟨⟨Z999,(R (R Z5708 u96 96) u100 100),Z999,Z999⟩,⟨Z2067,(R Z7697 u30 30),Z2067,Z2067⟩,Z3454,(R (R Z4920 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4970 u23 23) u76 76) u87 87) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1094 u87 87),(R (R Z5759 u96 96) u100 100),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R (R u43 Z2225 43) u44 44),(R (R Z7788 u30 30) u116 116),(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,Z3506⟩,⟨⟨(R u65 Z221 65),(R Z5136 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1360,Z6863,Z1360,Z1360⟩,(R u49 Z2531 49),Z3795⟩,⟨⟨(R u88 Z395 88),(R (R Z5298 u106 106) u112 112),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1611,(R Z7181 u16 16),Z1611,Z1611⟩,(R Z2835 u87 87),(R Z4220 u100 100)⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R (R (R Z5547 u23 23) u87 87) u96 96),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨Z1985,(R (R Z7364 u16 16) u30 30),Z1985,Z1985⟩,(R Z3236 u64 64),(R Z4704 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4997 u76 76) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1136 88),(R (R Z5856 u106 106) u112 112),(R u88 Z1136 88),(R u88 Z1136 88)⟩,Z2329,Z3589⟩,⟨⟨Z263,(R (R Z5179 u78 78) u106 106),Z263,Z263⟩,⟨Z1421,(R (R Z6927 u16 16) u116 116),Z1421,Z1421⟩,(R Z2650 u60 60),Z3847⟩,⟨⟨Z472,(R Z5374 u96 96),Z472,Z472⟩,⟨Z1742,(R (R Z7263 u30 30) u122 122),Z1742,Z1742⟩,(R u128 (R u88 Z2881 88) 128),(R (R (R Z4384 u23 23) u87 87) u96 96)⟩,⟨⟨Z883,(R (R (R Z5576 u23 23) u87 87) u106 106),Z883,Z883⟩,⟨Z2018,(R Z7413 u92 92),Z2018,Z2018⟩,Z3325,Z4773⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5045 u76 76) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1255,(R Z6765 u16 16),Z1255,Z1255⟩,(R u45 (R u43 Z2395 43) 45),Z3639⟩,⟨⟨Z300,(R (R Z5223 u23 23) u87 87),Z300,Z300⟩,⟨Z1496,(R (R Z7004 u30 30) u116 116),Z1496,Z1496⟩,(R u113 Z2719 113),(R (R Z3918 u23 23) u87 87)⟩,⟨⟨Z579,(R (R (R Z5511 u23 23) u87 87) u96 96),Z579,Z579⟩,⟨(R Z1858 u44 44),(R Z7309 u16 16),(R Z1858 u44 44),(R Z1858 u44 44)⟩,(R u43 Z3018 43),(R (R Z4420 u23 23) u87 87)⟩,⟨⟨Z970,(R Z5646 u112 112),Z970,Z970⟩,⟨Z2055,(R Z7535 u30 30),Z2055,Z2055⟩,Z3392,Z4903⟩⟩,⟨⟨⟨Z164,(R (R (R (R Z5105 u23 23) u78 78) u87 87) u96 96),Z164,Z164⟩,⟨Z1316,Z6800,Z1316,Z1316⟩,(R u113 Z2512 113),Z3733⟩,⟨⟨Z354,(R Z5252 u106 106),Z354,Z354⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z7086 u30 30),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,Z2780,(R Z4142 u78 78)⟩,⟨⟨(R u109 Z664 109),(R (R Z5530 u23 23) u87 87),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1962,(R (R Z7330 u16 16) u122 122),Z1962,Z1962⟩,(R (R Z3180 u30 30) u64 64),(R Z4584 u96 96)⟩,⟨⟨Z1009,(R Z5716 u96 96),Z1009,Z1009⟩,⟨Z2078,(R (R Z7735 u30 30) u92 92),Z2078,Z2078⟩,Z3460,(R Z4926 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4975 u23 23) u76 76) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1105,(R (R Z5769 u96 96) u112 112),Z1105,Z1105⟩,(R u45 Z2307 45),Z3522⟩,⟨⟨(R u65 Z231 65),(R Z5146 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1365,Z6871,Z1365,Z1365⟩,(R u113 Z2558 113),Z3810⟩,⟨⟨Z401,(R Z5303 u112 112),Z401,Z401⟩,⟨(R (R Z1620 u87 87) u96 96),(R Z7185 u16 16),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,Z2840,(R Z4232 u106 106)⟩,⟨⟨(R (R (R (R Z826 u76 76) u78 78) u96 96) u112 112),(R (R (R Z5552 u23 23) u87 87) u100 100),(R (R (R (R Z826 u76 76) u78 78) u96 96) u112 112),(R (R (R (R Z826 u76 76) u78 78) u96 96) u112 112)⟩,⟨Z1989,(R (R (R Z7368 u16 16) u30 30) u122 122),Z1989,Z1989⟩,(R (R Z3263 u111 111) u123 123),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5004 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1146,(R Z6233 u16 16),Z1146,Z1146⟩,(R u45 Z2333 45),Z3609⟩,⟨⟨Z270,(R Z5192 u78 78),Z270,Z270⟩,⟨Z1430,(R Z6937 u30 30),Z1430,Z1430⟩,(R Z2654 u60 60),Z3866⟩,⟨⟨Z480,(R Z5410 u112 112),Z480,Z480⟩,⟨Z1756,(R Z7294 u16 16),Z1756,Z1756⟩,(R (R (R Z2942 u105 105) u122 122) u123 123),(R (R (R Z4397 u23 23) u87 87) u106 106)⟩,⟨⟨Z907,(R (R Z5583 u23 23) u87 87),Z907,Z907⟩,⟨Z2032,(R Z7449 u92 92),Z2032,Z2032⟩,Z3351,(R (R Z4785 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5052 u76 76),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1279,(R (R Z6770 u16 16) u30 30),Z1279,Z1279⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3672⟩,⟨⟨(R Z321 u23 23),(R (R Z5227 u23 23) u87 87),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1500,(R Z7022 u116 116),Z1500,Z1500⟩,Z2734,(R Z4056 u76 76)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R (R Z5516 u23 23) u87 87) u112 112),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u45 Z1904 45),(R Z7314 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u45 Z3115 45),Z4484⟩,⟨⟨(R Z985 u87 87),(R Z5664 u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2059,(R Z7593 u92 92),Z2059,Z2059⟩,Z3417,(R (R (R (R Z4907 u23 23) u76 76) u78 78) u87 87)⟩⟩,⟨⟨⟨Z173,(R (R (R (R Z5109 u23 23) u78 78) u87 87) u106 106),Z173,Z173⟩,⟨Z1323,Z6812,Z1323,Z1323⟩,(R u113 Z2517 113),Z3759⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R Z5258 u96 96),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1573,(R Z7139 u30 30),Z1573,Z1573⟩,Z2784,(R (R Z4156 u78 78) u100 100)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5534 u23 23) u87 87),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1967,(R Z7347 u16 16),Z1967,Z1967⟩,(R u128 Z3186 128),(R (R Z4600 u100 100) u106 106)⟩,⟨⟨(R u88 Z1027 88),(R (R Z5738 u106 106) u112 112),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z2099 u112 112),(R Z7750 u92 92),(R Z2099 u112 112),(R Z2099 u112 112)⟩,Z3467,(R Z4935 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4947 u76 76) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1067,(R Z5746 u112 112),Z1067,Z1067⟩,⟨Z2175,(R Z7776 u30 30),Z2175,Z2175⟩,Z3495⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z5115 u78 78),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨Z1350,(R Z6844 u92 92),Z1350,Z1350⟩,(R u49 Z2524 49),Z3764⟩,⟨⟨Z384,(R Z5263 u112 112),Z384,Z384⟩,⟨Z1582,(R Z7173 u16 16),Z1582,Z1582⟩,Z2801,(R Z4184 u78 78)⟩,⟨⟨(R Z748 u16 16),(R (R Z5540 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1976,(R (R Z7356 u16 16) u92 92),Z1976,Z1976⟩,(R u128 Z3200 128),Z4644⟩⟩,⟨⟨⟨Z35,(R Z4983 u76 76),Z35,Z35⟩,⟨(R u88 Z1124 88),(R (R Z5779 u96 96) u112 112),(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u109 Z2315 109),Z3557⟩,⟨⟨Z244,(R (R Z5157 u78 78) u100 100),Z244,Z244⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),(R Z6918 u16 16),(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,(R u49 Z2579 49),Z3825⟩,⟨⟨(R u65 Z449 65),Z5314,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R Z7248 u30 30) u92 92),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,(R Z2861 u64 64),Z4284⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5567 u23 23) u87 87) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1994,(R Z7384 u16 16),Z1994,Z1994⟩,(R u128 (R (R Z3314 u96 96) u112 112) 128),(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5011 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R u88 (R Z1248 u87 87) 88) u96 96),Z6724,(R (R u88 (R Z1248 u87 87) 88) u96 96),(R (R u88 (R Z1248 u87 87) 88) u96 96)⟩,(R u45 Z2338 45),Z3618⟩,⟨⟨Z292,(R Z5203 u112 112),Z292,Z292⟩,⟨Z1483,(R Z6962 u30 30),Z1483,Z1483⟩,(R u49 Z2694 49),Z3878⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R (R (R Z5425 u23 23) u87 87) u106 106),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R Z1782 u106 106),(R Z7300 u16 16),(R Z1782 u106 106),(R Z1782 u106 106)⟩,Z2966,(R (R (R Z4404 u23 23) u87 87) u112 112)⟩,⟨⟨Z930,(R Z5603 u112 112),Z930,Z930⟩,⟨(R (R Z2047 u99 99) u111 111),(R (R Z7459 u30 30) u122 122),(R (R Z2047 u99 99) u111 111),(R (R Z2047 u99 99) u111 111)⟩,Z3372,(R (R (R Z4820 u23 23) u87 87) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5074 u23 23) u78 78) u87 87),Z141,Z141⟩,⟨Z1304,Z6779,Z1304,Z1304⟩,(R u49 Z2505 49),Z3690⟩,⟨⟨Z341,(R (R Z5234 u23 23) u87 87),Z341,Z341⟩,⟨Z1518,(R Z7054 u16 16),Z1518,Z1518⟩,Z2755,(R (R Z4084 u76 76) u96 96)⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5522 u23 23) u87 87) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u109 Z1931 109),(R (R Z7322 u16 16) u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u109 Z3137 109),(R Z4515 u96 96)⟩,⟨⟨Z993,(R Z5697 u106 106),Z993,Z993⟩,⟨Z2064,(R Z7602 u30 30),Z2064,Z2064⟩,Z3439,(R (R (R Z4915 u76 76) u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4967 u23 23) u76 76) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1090 u87 87),(R (R Z5754 u96 96) u100 100),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u43 Z2222 43),(R Z7783 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3501⟩,⟨⟨(R u1 Z200 1),(R Z5127 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1357 u92 92) u122 122),(R Z6852 u30 30),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,(R u49 Z2528 49),Z3773⟩,⟨⟨(R u88 Z389 88),(R (R Z5271 u96 96) u106 106),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1591,(R (R Z7178 u16 16) u92 92),Z1591,Z1591⟩,Z2819,Z4209⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R (R (R Z5544 u23 23) u87 87) u96 96),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨Z1982,(R (R (R Z7360 u16 16) u92 92) u122 122),Z1982,Z1982⟩,(R Z3232 u64 64),(R (R Z4676 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4989 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1133 88),(R Z5830 u112 112),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u109 Z2326 109),Z3581⟩,⟨⟨Z258,(R (R Z5167 u78 78) u112 112),Z258,Z258⟩,⟨Z1416,(R (R Z6923 u16 16) u30 30),Z1416,Z1416⟩,Z2640,Z3831⟩,⟨⟨Z466,Z5326,Z466,Z466⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7257 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R Z2866 u24 24) u64 64),(R (R Z4376 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R (R Z5572 u23 23) u87 87) u106 106) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z2012,(R (R Z7393 u16 16) u122 122),Z2012,Z2012⟩,Z3321,Z4769⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5034 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u88 (R Z1252 u87 87) 88) u96 96),(R Z6748 u16 16),(R (R u88 (R Z1252 u87 87) 88) u96 96),(R (R u88 (R Z1252 u87 87) 88) u96 96)⟩,(R u45 (R u43 Z2383 43) 45),Z3633⟩,⟨⟨(R Z297 u78 78),Z5210,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1492,(R Z6997 u92 92),Z1492,Z1492⟩,(R u113 Z2713 113),Z3882⟩,⟨⟨(R u43 Z521 43),(R Z5498 u106 106),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1850,(R Z7304 u16 16),Z1850,Z1850⟩,(R Z2972 u60 60),(R (R Z4413 u23 23) u87 87)⟩,⟨⟨(R Z958 u23 23),(R Z5639 u106 106),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z2051,(R Z7532 u30 30),Z2051,Z2051⟩,Z3382,(R Z4861 u96 96)⟩⟩,⟨⟨⟨Z161,(R (R (R Z5102 u23 23) u78 78) u87 87),Z161,Z161⟩,⟨Z1309,Z6787,Z1309,Z1309⟩,(R u113 Z2509 113),Z3710⟩,⟨⟨(R Z350 u87 87),(R Z5242 u112 112),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z7062 u16 16),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,Z2774,(R Z4124 u78 78)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5526 u23 23) u87 87) u106 106),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1955,(R Z7326 u16 16),Z1955,Z1955⟩,(R u109 Z3151 109),Z4548⟩,⟨⟨Z1003,(R Z5709 u96 96),Z1003,Z1003⟩,⟨Z2068,(R Z7701 u30 30),Z2068,Z2068⟩,Z3455,(R (R (R Z4923 u23 23) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4972 u23 23) u76 76) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1095,(R (R Z5760 u96 96) u100 100),Z1095,Z1095⟩,⟨(R u45 Z2299 45),(R Z7791 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3517⟩,⟨⟨(R u65 Z225 65),(R (R Z5138 u78 78) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1361,(R Z6867 u122 122),Z1361,Z1361⟩,(R u49 Z2532 49),Z3797⟩,⟨⟨(R u88 Z396 88),(R Z5299 u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1614,(R Z7182 u16 16),Z1614,Z1614⟩,(R Z2836 u87 87),Z4224⟩,⟨⟨(R (R Z776 u75 75) u111 111),(R (R (R Z5549 u23 23) u87 87) u96 96),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨Z1986,(R (R (R Z7365 u16 16) u30 30) u116 116),Z1986,Z1986⟩,(R u128 Z3239 128),(R Z4708 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5000 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1137 88),(R Z5859 u106 106),(R u88 Z1137 88),(R u88 Z1137 88)⟩,(R u45 Z2330 45),Z3591⟩,⟨⟨Z267,(R (R Z5181 u78 78) u106 106),Z267,Z267⟩,⟨Z1424,(R Z6928 u16 16),Z1424,Z1424⟩,Z2651,Z3848⟩,⟨⟨Z475,(R (R Z5377 u96 96) u112 112),Z475,Z475⟩,⟨Z1743,Z7272,Z1743,Z1743⟩,(R u88 Z2882 88),(R (R (R Z4388 u23 23) u87 87) u100 100)⟩,⟨⟨Z904,(R (R (R Z5577 u23 23) u87 87) u112 112),Z904,Z904⟩,⟨Z2020,(R Z7414 u30 30),Z2020,Z2020⟩,Z3326,(R Z4774 u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5046 u76 76) u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1275,(R Z6766 u16 16),Z1275,Z1275⟩,(R (R Z2456 u44 44) u64 64),Z3641⟩,⟨⟨Z309,(R (R Z5224 u23 23) u87 87),Z309,Z309⟩,⟨Z1497,(R Z7005 u30 30),Z1497,Z1497⟩,(R u113 Z2720 113),(R (R Z3996 u23 23) u87 87)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5513 u23 23) u87 87),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1859 u44 44),(R (R Z7310 u16 16) u92 92),(R Z1859 u44 44),(R Z1859 u44 44)⟩,Z3105,Z4461⟩,⟨⟨Z971,Z5652,Z971,Z971⟩,⟨Z2056,(R (R Z7588 u30 30) u92 92),Z2056,Z2056⟩,Z3395,(R (R Z4904 u76 76) u78 78)⟩⟩,⟨⟨⟨Z165,(R (R (R (R Z5106 u23 23) u78 78) u87 87) u100 100),Z165,Z165⟩,⟨Z1317,(R Z6801 u116 116),Z1317,Z1317⟩,(R u113 Z2513 113),Z3735⟩,⟨⟨Z357,(R Z5253 u112 112),Z357,Z357⟩,⟨(R Z1570 u78 78),(R Z7097 u92 92),(R Z1570 u78 78),(R Z1570 u78 78)⟩,Z2781,(R Z4144 u78 78)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5531 u23 23) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1964,(R (R Z7343 u16 16) u92 92),Z1964,Z1964⟩,(R (R Z3181 u30 30) u64 64),(R Z4588 u96 96)⟩,⟨⟨(R u88 Z1016 88),(R (R Z5720 u100 100) u112 112),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2079,(R (R (R Z7736 u30 30) u92 92) u116 116),Z2079,Z2079⟩,Z3462,(R (R Z4927 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z4977 u23 23) u76 76) u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1114,(R Z5770 u96 96),Z1114,Z1114⟩,(R u45 Z2309 45),Z3524⟩,⟨⟨(R u65 Z232 65),(R (R Z5149 u78 78) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1383,(R Z6872 u122 122),Z1383,Z1383⟩,Z2575,Z3813⟩,⟨⟨Z406,(R Z5305 u112 112),Z406,Z406⟩,⟨(R (R Z1622 u87 87) u96 96),(R (R Z7186 u16 16) u122 122),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,Z2841,Z4240⟩,⟨⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R (R Z5554 u23 23) u87 87) u100 100) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1990,(R Z7377 u16 16),Z1990,Z1990⟩,(R u128 (R u124 Z3291 124) 128),(R (R (R Z4737 u23 23) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5006 u76 76) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1239 88),(R Z6235 u16 16),(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u45 Z2334 45),Z3613⟩,⟨⟨Z272,Z5195,Z272,Z272⟩,⟨(R Z1437 u60 60),Z6939,(R Z1437 u60 60),(R Z1437 u60 60)⟩,Z2681,Z3868⟩,⟨⟨Z483,(R Z5411 u112 112),Z483,Z483⟩,⟨(R (R Z1778 u100 100) u106 106),(R Z7296 u16 16),(R (R Z1778 u100 100) u106 106),(R (R Z1778 u100 100) u106 106)⟩,Z2952,(R (R (R Z4399 u23 23) u87 87) u106 106)⟩,⟨⟨Z908,(R (R Z5586 u23 23) u87 87),Z908,Z908⟩,⟨Z2038,(R Z7455 u30 30),Z2038,Z2038⟩,Z3352,Z4792⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5056 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1281,(R Z6772 u16 16),Z1281,Z1281⟩,(R u49 Z2490 49),Z3675⟩,⟨⟨(R Z323 u23 23),(R (R (R Z5229 u23 23) u87 87) u106 106),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1503,Z7023,Z1503,Z1503⟩,Z2748,(R (R (R Z4065 u23 23) u76 76) u87 87)⟩,⟨⟨Z618,(R (R Z5517 u23 23) u87 87),Z618,Z618⟩,⟨Z1913,(R (R Z7315 u16 16) u116 116),Z1913,Z1913⟩,(R u45 Z3117 45),(R Z4492 u106 106)⟩,⟨⟨(R Z988 u87 87),(R Z5670 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2060,(R Z7598 u30 30),Z2060,Z2060⟩,Z3418,(R (R Z4908 u76 76) u78 78)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1327,Z6833,Z1327,Z1327⟩,(R u113 Z2518 113),Z3760⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z5259 u100 100),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1575,(R (R Z7140 u30 30) u116 116),Z1575,Z1575⟩,Z2786,(R (R Z4166 u78 78) u106 106)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5535 u23 23) u87 87),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1969,(R (R Z7348 u16 16) u116 116),Z1969,Z1969⟩,(R u128 Z3188 128),(R Z4616 u100 100)⟩,⟨⟨(R (R Z1039 u92 92) u116 116),(R Z5739 u106 106),(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨(R (R Z2100 u100 100) u112 112),(R (R Z7759 u92 92) u116 116),(R (R Z2100 u100 100) u112 112),(R (R Z2100 u100 100) u112 112)⟩,Z3488,(R Z4936 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4952 u23 23) u76 76) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1068 u23 23),Z5748,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2177 u44 44),(R (R Z7777 u30 30) u116 116),(R Z2177 u44 44),(R Z2177 u44 44)⟩,Z3496⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z5116 u78 78),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1354 u92 92),(R Z6849 u30 30),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u49 Z2525 49),Z3765⟩,⟨⟨(R u88 Z385 88),Z5266,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1584,(R Z7174 u16 16),Z1584,Z1584⟩,Z2804,(R Z4188 u78 78)⟩,⟨⟨(R Z749 u16 16),(R (R Z5541 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1979,(R (R (R Z7357 u16 16) u92 92) u116 116),Z1979,Z1979⟩,Z3204,Z4648⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4985 u76 76) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1125 88),(R Z5788 u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u109 Z2316 109),Z3559⟩,⟨⟨Z247,(R (R Z5158 u78 78) u100 100),Z247,Z247⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),(R Z6919 u16 16),(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z1410 u75 75) u92 92) u123 123)⟩,(R u49 Z2588 49),Z3827⟩,⟨⟨(R (R Z455 u75 75) u105 105),Z5315,(R (R Z455 u75 75) u105 105),(R (R Z455 u75 75) u105 105)⟩,⟨Z1678,(R Z7251 u92 92),Z1678,Z1678⟩,(R (R Z2862 u24 24) u64 64),Z4312⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5568 u23 23) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1995,(R (R Z7386 u16 16) u122 122),Z1995,Z1995⟩,Z3317,(R (R (R Z4754 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5020 u76 76) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u88 (R Z1249 u87 87) 88) u96 96),Z6725,(R (R u88 (R Z1249 u87 87) 88) u96 96),(R (R u88 (R Z1249 u87 87) 88) u96 96)⟩,(R u45 Z2339 45),Z3619⟩,⟨⟨(R Z294 u78 78),Z5206,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1489 u30 30),(R (R Z6992 u30 30) u92 92),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u49 Z2700 49),Z3879⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z5426 u23 23) u87 87) u112 112),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u43 Z1789 43),(R Z7301 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2968 u60 60),(R (R Z4405 u23 23) u87 87)⟩,⟨⟨Z931,(R (R Z5611 u96 96) u106 106),Z931,Z931⟩,⟨(R (R Z2048 u99 99) u111 111),(R Z7491 u92 92),(R (R Z2048 u99 99) u111 111),(R (R Z2048 u99 99) u111 111)⟩,Z3373,Z4837⟩⟩,⟨⟨⟨Z146,(R (R Z5078 u78 78) u96 96),Z146,Z146⟩,⟨Z1305,(R Z6783 u92 92),Z1305,Z1305⟩,(R u113 Z2506 113),Z3694⟩,⟨⟨(R Z347 u87 87),Z5235,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1550,(R Z7055 u16 16),Z1550,Z1550⟩,Z2757,(R (R Z4088 u76 76) u100 100)⟩,⟨⟨(R u45 Z631 45),(R (R (R Z5523 u23 23) u87 87) u100 100),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1939,(R (R Z7323 u16 16) u30 30),Z1939,Z1939⟩,(R u109 Z3141 109),Z4524⟩,⟨⟨Z997,(R Z5700 u112 112),Z997,Z997⟩,⟨Z2065,(R (R Z7688 u30 30) u92 92),Z2065,Z2065⟩,Z3451,(R (R Z4917 u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4968 u23 23) u76 76) u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1091 u87 87),(R (R (R Z5756 u96 96) u100 100) u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u43 Z2223 43),(R Z7784 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3503⟩,⟨⟨(R u1 Z201 1),(R (R Z5128 u78 78) u96 96),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1358 u122 122),(R Z6853 u30 30),(R Z1358 u122 122),(R Z1358 u122 122)⟩,(R u49 Z2529 49),Z3793⟩,⟨⟨(R u88 Z391 88),(R (R Z5280 u100 100) u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1598 u23 23),(R (R Z7179 u16 16) u30 30),(R Z1598 u23 23),(R Z1598 u23 23)⟩,Z2821,Z4211⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R (R (R (R Z5545 u23 23) u87 87) u96 96) u106 106),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨Z1983,(R (R Z7362 u16 16) u30 30),Z1983,Z1983⟩,(R Z3234 u64 64),(R Z4688 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4990 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 Z1134 88),(R (R Z5853 u106 106) u112 112),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u109 Z2327 109),Z3583⟩,⟨⟨Z261,(R (R Z5172 u78 78) u106 106),Z261,Z261⟩,⟨Z1418,(R Z6925 u16 16),Z1418,Z1418⟩,Z2647,Z3842⟩,⟨⟨Z470,(R (R (R Z5330 u23 23) u87 87) u96 96),Z470,Z470⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7259 u30 30),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u88 Z2870 88),(R (R Z4380 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5573 u23 23) u87 87) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2015,(R Z7401 u92 92),Z2015,Z2015⟩,Z3322,Z4771⟩⟩,⟨⟨⟨Z87,(R (R (R Z5042 u76 76) u106 106) u112 112),Z87,Z87⟩,⟨(R (R u88 Z1253 88) u96 96),Z6758,(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,(R u45 (R u43 Z2393 43) 45),Z3635⟩,⟨⟨(R Z298 u78 78),(R Z5217 u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1493,(R Z7002 u30 30),Z1493,Z1493⟩,(R u113 Z2714 113),Z3885⟩,⟨⟨(R u43 Z522 43),(R (R Z5509 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1853,(R (R Z7305 u16 16) u122 122),Z1853,Z1853⟩,(R u43 Z3011 43),(R (R Z4414 u23 23) u87 87)⟩,⟨⟨(R Z959 u23 23),(R Z5641 u106 106),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2053,(R Z7533 u30 30),Z2053,Z2053⟩,Z3388,(R Z4866 u96 96)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5103 u23 23) u78 78) u87 87),Z162,Z162⟩,⟨Z1310,(R Z6788 u116 116),Z1310,Z1310⟩,(R u113 Z2510 113),Z3713⟩,⟨⟨(R Z351 u87 87),Z5246,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1567 u96 96),(R (R Z7066 u16 16) u122 122),(R Z1567 u96 96),(R Z1567 u96 96)⟩,Z2776,(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨(R u109 Z660 109),(R (R (R Z5527 u23 23) u87 87) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1956,(R (R Z7327 u16 16) u116 116),Z1956,Z1956⟩,Z3158,(R (R Z4556 u96 96) u100 100)⟩,⟨⟨Z1004,(R Z5710 u96 96),Z1004,Z1004⟩,⟨Z2069,(R Z7728 u122 122),Z2069,Z2069⟩,Z3456,(R Z4924 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4973 u23 23) u76 76) u87 87) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,(R (R Z5763 u96 96) u112 112),Z1101,Z1101⟩,⟨(R u45 Z2300 45),(R (R Z7792 u30 30) u122 122),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3519⟩,⟨⟨(R u65 Z226 65),(R (R Z5139 u78 78) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1362,(R Z6869 u116 116),Z1362,Z1362⟩,(R u113 Z2554 113),Z3799⟩,⟨⟨(R u88 Z398 88),(R Z5301 u106 106),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1617,(R (R Z7183 u16 16) u116 116),Z1617,Z1617⟩,(R Z2837 u87 87),(R Z4229 u106 106)⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z5550 u23 23) u87 87) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96),(R (R (R Z824 u76 76) u78 78) u96 96)⟩,⟨Z1987,(R (R Z7366 u16 16) u30 30),Z1987,Z1987⟩,(R u128 Z3241 128),Z4716⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5001 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1138,(R Z5862 u106 106),Z1138,Z1138⟩,(R u45 Z2331 45),Z3595⟩,⟨⟨Z268,(R (R Z5185 u78 78) u112 112),Z268,Z268⟩,⟨Z1425,(R (R Z6930 u16 16) u122 122),Z1425,Z1425⟩,(R Z2652 u60 60),Z3854⟩,⟨⟨Z477,(R Z5380 u96 96),Z477,Z477⟩,⟨Z1754,(R Z7288 u122 122),Z1754,Z1754⟩,(R u128 (R u88 Z2886 88) 128),(R (R Z4392 u23 23) u87 87)⟩,⟨⟨Z905,(R (R (R Z5579 u23 23) u87 87) u112 112),Z905,Z905⟩,⟨Z2021,(R (R Z7444 u30 30) u92 92),Z2021,Z2021⟩,Z3327,(R Z4779 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5049 u76 76) u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1276,(R Z6768 u16 16),Z1276,Z1276⟩,(R (R Z2457 u16 16) u44 44),Z3654⟩,⟨⟨Z315,(R (R (R Z5225 u23 23) u87 87) u96 96),Z315,Z315⟩,⟨Z1498,(R Z7006 u30 30),Z1498,Z1498⟩,(R u113 Z2725 113),(R Z4053 u76 76)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5514 u23 23) u87 87),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1862 u44 44),(R (R Z7311 u16 16) u30 30),(R Z1862 u44 44),(R Z1862 u44 44)⟩,(R u45 Z3108 45),Z4463⟩,⟨⟨(R Z983 u87 87),(R Z5658 u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2057,(R Z7590 u92 92),Z2057,Z2057⟩,Z3399,(R (R Z4905 u76 76) u78 78)⟩⟩,⟨⟨⟨Z166,(R (R (R Z5107 u23 23) u78 78) u87 87),Z166,Z166⟩,⟨Z1321,(R Z6808 u92 92),Z1321,Z1321⟩,(R u113 Z2515 113),Z3756⟩,⟨⟨Z360,Z5256,Z360,Z360⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z7098 u30 30),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,Z2782,(R Z4148 u78 78)⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5532 u23 23) u87 87) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1965,(R (R Z7344 u16 16) u30 30),Z1965,Z1965⟩,(R (R Z3182 u30 30) u64 64),(R Z4592 u100 100)⟩,⟨⟨Z1018,(R Z5723 u100 100),Z1018,Z1018⟩,⟨Z2085,(R (R Z7737 u30 30) u92 92),Z2085,Z2085⟩,Z3464,(R (R Z4931 u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4978 u23 23) u76 76) u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R Z5775 u96 96) u106 106),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,(R u45 Z2310 45),Z3528⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5151 u78 78) u96 96) u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1385,(R Z6892 u30 30),Z1385,Z1385⟩,(R u49 Z2576 49),Z3816⟩,⟨⟨(R u1 Z414 1),(R Z5306 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7193 u30 30),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,Z2843,Z4248⟩,⟨⟨(R (R (R Z828 u76 76) u96 96) u112 112),(R (R (R Z5560 u23 23) u87 87) u106 106),(R (R (R Z828 u76 76) u96 96) u112 112),(R (R (R Z828 u76 76) u96 96) u112 112)⟩,⟨Z1991,(R (R Z7378 u16 16) u116 116),Z1991,Z1991⟩,(R u128 Z3292 128),(R Z4739 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5007 u76 76) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u88 Z1240 88),(R Z6715 u16 16),(R u88 Z1240 88),(R u88 Z1240 88)⟩,(R u45 Z2335 45),Z3614⟩,⟨⟨Z277,Z5196,Z277,Z277⟩,⟨(R Z1439 u60 60),(R Z6949 u92 92),(R Z1439 u60 60),(R Z1439 u60 60)⟩,(R u49 Z2682 49),Z3874⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z5418 u23 23) u87 87),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R (R Z1779 u100 100) u106 106),(R (R Z7297 u16 16) u92 92),(R (R Z1779 u100 100) u106 106),(R (R Z1779 u100 100) u106 106)⟩,Z2956,(R (R (R Z4400 u23 23) u87 87) u106 106)⟩,⟨⟨Z920,Z5590,Z920,Z920⟩,⟨(R (R Z2043 u99 99) u111 111),(R (R Z7456 u30 30) u116 116),(R (R Z2043 u99 99) u111 111),(R (R Z2043 u99 99) u111 111)⟩,Z3353,(R (R Z4814 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5059 u23 23) u78 78) u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1284,(R Z6773 u16 16),Z1284,Z1284⟩,(R u49 Z2491 49),Z3677⟩,⟨⟨Z330,(R (R (R Z5230 u23 23) u87 87) u112 112),Z330,Z330⟩,⟨Z1515,Z7024,Z1515,Z1515⟩,Z2749,(R (R (R Z4067 u23 23) u76 76) u87 87)⟩,⟨⟨(R u45 Z622 45),(R (R Z5519 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u109 Z1918 109),(R Z7316 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u45 Z3119 45),Z4508⟩,⟨⟨Z989,(R Z5671 u96 96),Z989,Z989⟩,⟨Z2061,(R Z7599 u30 30),Z2061,Z2061⟩,Z3432,(R (R Z4909 u76 76) u78 78)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z5111 u23 23) u78 78) u87 87),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1338,(R (R Z6839 u30 30) u92 92),Z1338,Z1338⟩,(R u113 Z2521 113),Z3761⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5260,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1576,(R Z7141 u30 30),Z1576,Z1576⟩,Z2787,(R (R Z4168 u78 78) u106 106)⟩,⟨⟨Z724,(R (R (R Z5536 u23 23) u87 87) u106 106),Z724,Z724⟩,⟨Z1970,(R Z7349 u16 16),Z1970,Z1970⟩,Z3193,(R Z4620 u100 100)⟩,⟨⟨(R Z1063 u23 23),(R Z5741 u106 106),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R (R Z2101 u100 100) u112 112),(R (R Z7764 u92 92) u122 122),(R (R Z2101 u100 100) u112 112),(R (R Z2101 u100 100) u112 112)⟩,Z3489,(R Z4937 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18829 ok18829)
