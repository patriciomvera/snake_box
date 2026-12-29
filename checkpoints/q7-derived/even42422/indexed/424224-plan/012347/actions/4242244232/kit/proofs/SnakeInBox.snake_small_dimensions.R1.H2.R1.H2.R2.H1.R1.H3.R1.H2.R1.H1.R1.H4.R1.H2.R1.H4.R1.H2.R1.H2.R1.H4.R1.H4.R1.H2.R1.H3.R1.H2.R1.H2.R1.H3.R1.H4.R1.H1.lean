import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s32100 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 15729994293) (lf 7331424369671176) (lf 3589)) (node (lf 10069194215795726) (lf 14044983498768) (lf 13080351243312) (lf 10069194215795726)) (node (lf 32930883221) (lf 15413589063704) (lf 32930883221) (lf 32930883221)) (node (lf 10891858449) (lf 8950596987555880) (lf 10891858449) (lf 10891858449))) (node (node (lf 9808654857) (lf 17556546632894) (lf 15961737449484) (lf 9808654857)) (node (lf 8104385361822854) (lf 14182426123294) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17205419660442) (lf 7261195211407384) (lf 17205419660442) (lf 17205419660442)) (node (lf 126615) (lf 7049679613228078) (lf 126615) (lf 126615))) (node (node (lf 27824824975) (lf 197927) (lf 8388194101403668) (lf 27824824975)) (node (lf 14641550885) (lf 15419383005238) (lf 14641550885) (lf 14641550885)) (node (lf 21998972991536) (lf 17478939338780) (lf 21998972991536) (lf 21998972991536)) (node (lf 30255981217) (lf 7050093540704314) (lf 30255981217) (lf 30255981217))) (node (node (lf 4974933052512019460) (lf 218447) (lf 13078728570916) (lf 4974933052512019460)) (node (lf 8386960790473870) (lf 6555170228419600) (lf 8386960790473870) (lf 8386960790473870)) (node (lf 8177095005538440) (lf 8949221255833630) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 61197001) (lf 14527773057072) (lf 61197001) (lf 61197001)))) (node (node (node (lf 99975) (lf 64334517) (lf 6695219986180108) (lf 99975)) (node (lf 25946308249) (lf 13216056901656) (lf 15969252575292) (lf 25946308249)) (node (lf 64843443) (lf 6415121007530008) (lf 64843443) (lf 64843443)) (node (lf 30253879953) (lf 7049267027929132) (lf 30253879953) (lf 30253879953))) (node (node (lf 71179) (lf 198921) (lf 11701385712654) (lf 71179)) (node (lf 23800925861) (lf 13424770706476) (lf 23800925861) (lf 23800925861)) (node (lf 8740697655) (lf 8952244107526168) (lf 8740697655) (lf 8740697655)) (node (lf 56988313) (lf 8952247060316206) (lf 56988313) (lf 56988313))) (node (node (lf 6581131785) (lf 220463) (lf 16377557605414) (lf 6581131785)) (node (lf 23264578189) (lf 14044585826368) (lf 23264578189) (lf 23264578189)) (node (lf 5840189336935760900) (lf 14594320924700) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 117443) (lf 8952248670928954) (lf 117443) (lf 117443))) (node (node (lf 41759383) (lf 211297) (lf 12116923801638) (lf 41759383)) (node (lf 17064465) (lf 7470925982226448) (lf 17064465) (lf 17064465)) (node (lf 14649952781) (lf 7050089782607902) (lf 14649952781) (lf 14649952781)) (node (lf 28613165) (lf 9776435043336) (lf 28613165) (lf 28613165)))) (node (node (node (lf 18098693) (lf 125673) (lf 7329638200133644) (lf 18098693)) (node (lf 22051) (lf 26217568284) (lf 22051) (lf 22051)) (node (lf 93849) (lf 6345164579691544) (lf 93849) (lf 93849)) (node (lf 6128138514200037396) (lf 7894104281216044) (lf 6128138514200037396) (lf 6128138514200037396))) (node (node (lf 6047408653) (lf 216337) (lf 13490531108884) (lf 6047408653)) (node (lf 46486153) (lf 13217511014446) (lf 46486153) (lf 46486153)) (node (lf 8470158879) (lf 12392068042780) (lf 8470158879) (lf 8470158879)) (node (lf 128735) (lf 8950048842350644) (lf 128735) (lf 128735))) (node (node (lf 21647137417) (lf 214327) (lf 25543343164) (lf 21647137417)) (node (lf 14914706987) (lf 17482178690124) (lf 14914706987) (lf 14914706987)) (node (lf 54366919) (lf 6133646834028574) (lf 54366919) (lf 54366919)) (node (lf 27576869) (lf 7262026287585352) (lf 27576869) (lf 27576869))) (node (node (lf 40185493) (lf 205173) (lf 8175853332626470) (lf 40185493)) (node (lf 13217941246096) (lf 7471613176998928) (lf 13217941246096) (lf 13217941246096)) (node (lf 106063) (lf 6345029288220712) (lf 106063) (lf 106063)) (node (lf 17486886587598) (lf 14315161690120) (lf 17486886587598) (lf 17486886587598)))) (node (node (node (lf 10231303) (lf 65661148) (lf 6908250365648908) (lf 10231303)) (node (lf 24338844293) (lf 30115938332) (lf 24338844293) (lf 24338844293)) (node (lf 16525325875) (lf 8949220450527256) (lf 16525325875) (lf 16525325875)) (node (lf 42567) (lf 8951422158153772) (lf 42567) (lf 42567))) (node (node (lf 14041896524426) (lf 215325) (lf 6697145205284884) (lf 14041896524426)) (node (lf 25144153739) (lf 14044992935988) (lf 25144153739) (lf 25144153739)) (node (lf 34275686063) (lf 14591636559900) (lf 34275686063) (lf 34275686063)) (node (lf 115421) (lf 8949636793922614) (lf 115421) (lf 115421))) (node (node (lf 4938833749578622995) (lf 206149) (lf 6204153822991396) (lf 4938833749578622995)) (node (lf 32128197295) (lf 8947295231422480) (lf 32128197295) (lf 32128197295)) (node (lf 28104298181) (lf 7893140329486366) (lf 28104298181) (lf 28104298181)) (node (lf 29150759) (lf 8952252160589908) (lf 29150759) (lf 29150759))) (node (node (lf 15481371) (lf 21915252752) (lf 16378081343530) (lf 15481371)) (node (lf 8201201189) (lf 7262018771392528) (lf 8201201189) (lf 8201201189)) (node (lf 7825252091006094) (lf 6767791512250408) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 55913) (lf 8385306272746504) (lf 55913) (lf 55913))))) (node (node (node (node (lf 5639) (lf 25579375077428) (lf 14311933124616) (lf 5639)) (node (lf 5155429569463331854) (lf 17480957361168) (lf 15966569287728) (lf 5155429569463331854)) (node (lf 32930876053) (lf 6414433812757528) (lf 32930876053) (lf 32930876053)) (node (lf 25469513) (lf 8952246255009832) (lf 25469513) (lf 25469513))) (node (node (lf 20573393543) (lf 33342017) (lf 6202639041701902) (lf 20573393543)) (node (lf 6587436581) (lf 17480961031198) (lf 6587436581) (lf 6587436581)) (node (lf 8740173341) (lf 7261744967225368) (lf 8740173341) (lf 8740173341)) (node (lf 23374361) (lf 8949635720180782) (lf 23374361) (lf 23374361))) (node (node (lf 7258857692533894) (lf 207143) (lf 12116681580580) (lf 7258857692533894)) (node (lf 8200149541) (lf 13426116558906) (lf 8200149541) (lf 8200149541)) (node (lf 50684577) (lf 15417615608860) (lf 50684577) (lf 50684577)) (node (lf 15491736379552) (lf 7894518477127738) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 28635902613) (lf 214357) (lf 16377276037156) (lf 28635902613)) (node (lf 12869161) (lf 8947707548285968) (lf 12869161) (lf 12869161)) (node (lf 20748875) (lf 7190140077239326) (lf 20748875) (lf 20748875)) (node (lf 120427) (lf 31197024316) (lf 120427) (lf 120427)))) (node (node (node (lf 83603) (lf 126707) (lf 10189301360652) (lf 83603)) (node (lf 30249665183) (lf 14044985595928) (lf 16383181627452) (lf 30249665183)) (node (lf 48058007) (lf 8948395816800280) (lf 48058007) (lf 48058007)) (node (lf 15421268398224) (lf 7893691964352556) (lf 15421268398224) (lf 15421268398224))) (node (node (lf 11279883) (lf 208137) (lf 8385994272825358) (lf 11279883)) (node (lf 46486183) (lf 14591657289772) (lf 46486183) (lf 46486183)) (node (lf 8740695599) (lf 12390725860380) (lf 8740695599) (lf 8740695599)) (node (lf 63069) (lf 7471618008837172) (lf 63069) (lf 63069))) (node (node (lf 9575653213215756) (lf 207153) (lf 13491876431914) (lf 9575653213215756)) (node (lf 23667758220) (lf 14594751899712) (lf 23667758220) (lf 23667758220)) (node (lf 30791801541) (lf 17481623703580) (lf 30791801541) (lf 30791801541)) (node (lf 118467) (lf 7895069038252096) (lf 118467) (lf 118467))) (node (node (lf 48049811) (lf 220075) (lf 8174891259944998) (lf 48049811)) (node (lf 23802501777) (lf 6556269740055568) (lf 23802501777) (lf 23802501777)) (node (lf 5984586550283113484) (lf 7894514719031326) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 33349223) (lf 6202638236395528) (lf 33349223) (lf 33349223)))) (node (node (node (lf 43324037) (lf 128635) (lf 6203875723856908) (lf 43324037)) (node (lf 87715) (lf 26220194844) (lf 87715) (lf 87715)) (node (lf 92825) (lf 7189589516114968) (lf 92825) (lf 92825)) (node (lf 29181184661) (lf 7261197895761964) (lf 29181184661) (lf 29181184661))) (node (node (lf 10346576397) (lf 198933) (lf 6203739358644244) (lf 10346576397)) (node (lf 8174891678910600) (lf 14594747181102) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 25954186935) (lf 13766462820380) (lf 25954186935) (lf 25954186935)) (node (lf 104091) (lf 7895342305548340) (lf 104091) (lf 104091))) (node (node (lf 28093784717) (lf 219451) (lf 32791128124) (lf 28093784717)) (node (lf 14910508559) (lf 15421668114516) (lf 14910508559) (lf 14910508559)) (node (lf 54365831) (lf 6766965536346142) (lf 54365831) (lf 54365831)) (node (lf 30722597) (lf 7895482428857416) (lf 30722597) (lf 30722597))) (node (node (lf 21649238665) (lf 199555) (lf 15965227110438) (lf 21649238665)) (node (lf 7933290003) (lf 7190413076100112) (lf 7933290003) (lf 7933290003)) (node (lf 6020121941324106766) (lf 7048716735240232) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 17486885526702) (lf 11288263542792) (lf 17486885526702) (lf 17486885526702)))) (node (node (node (lf 43848327) (lf 65661148) (lf 12250873095180) (lf 43848327)) (node (lf 8033879178167428) (lf 11841668929566) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 5660817894048293914) (lf 7190139271932952) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 60951) (lf 6767792317556782) (lf 60951) (lf 60951))) (node (node (lf 6316368399) (lf 210207) (lf 12114520465428) (lf 6316368399)) (node (lf 6556273527833738) (lf 15417364758580) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 34275683999) (lf 12530312829980) (lf 34275683999) (lf 34275683999)) (node (lf 49759) (lf 7472305472045110) (lf 49759) (lf 49759))) (node (node (lf 47001235) (lf 213321) (lf 7330053738222628) (lf 47001235)) (node (lf 32123999911) (lf 11976528377872) (lf 32123999911) (lf 32123999911)) (node (lf 31325523593) (lf 7048852832017438) (lf 31325523593) (lf 31325523593)) (node (lf 61198023) (lf 14521860114452) (lf 61198023) (lf 61198023))) (node (node (lf 49102491) (lf 10877022256144) (lf 15965763981354) (lf 49102491)) (node (lf 15717393957) (lf 8951418400057360) (lf 15717393957) (lf 15717393957)) (node (lf 107089) (lf 6556822717099048) (lf 107089) (lf 107089)) (node (lf 53841) (lf 11700592989192) (lf 53841) (lf 53841))))) (node (node (node (node (lf 69253) (lf 125669) (lf 8389841758244872) (lf 69253)) (node (lf 25677872791) (lf 11841667356696) (lf 13080607619122) (lf 25677872791)) (node (lf 15988452903) (lf 7188490004479000) (lf 15988452903) (lf 15988452903)) (node (lf 30253883085) (lf 7189592200469548) (lf 30253883085) (lf 30253883085))) (node (node (lf 27022140041) (lf 199939) (lf 12116139991054) (lf 27022140041)) (node (lf 14105727527) (lf 13216730873896) (lf 14105727527) (lf 14105727527)) (node (lf 8740170285) (lf 7473126079240216) (lf 8740170285) (lf 8740170285)) (node (lf 59093717) (lf 7894516866514990) (lf 59093717) (lf 59093717))) (node (node (lf 7259959083209862) (lf 220457) (lf 14315704852516) (lf 7259959083209862)) (node (lf 14645748269) (lf 14594750326842) (lf 14645748269) (lf 14645748269)) (node (lf 101059) (lf 14043757704220) (lf 101059) (lf 101059)) (node (lf 58981) (lf 7473130642643002) (lf 58981) (lf 58981))) (node (node (lf 7471476828873860) (lf 210263) (lf 8386959298296868) (lf 7471476828873860)) (node (lf 8737020457) (lf 7470651104317456) (lf 8737020457) (lf 8737020457)) (node (lf 61709003) (lf 8949358694788126) (lf 61709003) (lf 61709003)) (node (lf 32298539) (lf 5216926054750216) (lf 32298539) (lf 32298539)))) (node (node (node (lf 3412485) (lf 66973427) (lf 12116139466764) (lf 3412485)) (node (lf 30249665169) (lf 15413589067288) (lf 32779589692) (lf 30249665169)) (node (lf 50687669) (lf 6556133374842904) (lf 50687669) (lf 50687669)) (node (lf 42515) (lf 7190141956287532) (lf 42515) (lf 42515))) (node (node (lf 53287563) (lf 206093) (lf 8386956345506830) (lf 53287563)) (node (lf 61166247) (lf 17477875334188) (lf 61166247) (lf 61166247)) (node (lf 17062723119) (lf 13765120637980) (lf 17062723119) (lf 17062723119)) (node (lf 38427) (lf 7471892886746164) (lf 38427) (lf 38427))) (node (node (lf 21647138445) (lf 205107) (lf 23664293936) (lf 21647138445)) (node (lf 6589011495) (lf 17480969944128) (lf 6589011495) (lf 6589011495)) (node (lf 8036082504795268) (lf 17482160576540) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 120483) (lf 7895343916161088) (lf 120483) (lf 120483))) (node (node (lf 6414433838244998) (lf 201065) (lf 7330603762476070) (lf 6414433838244998)) (node (lf 25950509737) (lf 7893275889392656) (lf 25950509737) (lf 25950509737)) (node (lf 28105345677) (lf 7473126884546590) (lf 28105345677) (lf 28105345677)) (node (lf 17074789935) (lf 6906325683415048) (lf 17074789935) (lf 17074789935)))) (node (node (node (lf 51714693) (lf 130811) (lf 6274519346467852) (lf 51714693)) (node (lf 13569905189) (lf 26222821404) (lf 13569905189) (lf 13569905189)) (node (lf 13218614431896) (lf 6415945641256984) (lf 13218614431896) (lf 13218614431896)) (node (lf 7755433910044820) (lf 7472853885685804) (lf 7755433910044820) (lf 7755433910044820))) (node (node (lf 4830535840238408708) (lf 211225) (lf 8596276678510612) (lf 4830535840238408708)) (node (lf 5370334616419582986) (lf 17480965225518) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 25954184863) (lf 11980286482460) (lf 25954184863) (lf 25954184863)) (node (lf 25475669) (lf 8951010915032116) (lf 25475669) (lf 25475669))) (node (node (lf 28097979017) (lf 213313) (lf 31985818732) (lf 28097979017)) (node (lf 23802500775) (lf 10464695169040) (lf 23802500775) (lf 23802500775)) (node (lf 9816541705) (lf 6345027946043422) (lf 9816541705) (lf 9816541705)) (node (lf 61196965) (lf 7473270497516620) (lf 61196965) (lf 61196965))) (node (node (lf 42283657) (lf 211867) (lf 7330466860392490) (lf 42283657)) (node (lf 25146780339) (lf 7050087903559696) (lf 25146780339) (lf 25146780339)) (node (lf 28105873039) (lf 8948672842192936) (lf 28105873039) (lf 28105873039)) (node (lf 29153873) (lf 8385168833792008) (lf 29153873) (lf 29153873)))) (node (node (node (lf 43855495) (lf 33353279) (lf 14312462645260) (lf 43855495)) (node (lf 5298136284355380230) (lf 12391424747550) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 25684698779) (lf 6768201681630232) (lf 25684698779) (lf 25684698779)) (node (lf 111255) (lf 7471479764576302) (lf 111255) (lf 111255))) (node (node (lf 10611334663) (lf 218399) (lf 8597238751192084) (lf 10611334663)) (node (lf 8245948290253962) (lf 12806293058614) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 8950050334534814) (lf 14591904996380) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 115423) (lf 8950598866604086) (lf 115423) (lf 115423))) (node (node (lf 7121152531) (lf 203083) (lf 12116655366180) (lf 7121152531)) (node (lf 25681546895) (lf 13213483677712) (lf 25681546895) (lf 25681546895)) (node (lf 31329718981) (lf 8948808938970142) (lf 31329718981) (lf 31329718981)) (node (lf 62770855) (lf 28358768660) (lf 62770855) (lf 62770855))) (node (node (lf 12489861645) (lf 13424494929936) (lf 13080339183664) (lf 12489861645)) (node (lf 15719492117) (lf 11840162641944) (lf 15719492117) (lf 15719492117)) (node (lf 10892384785) (lf 7190416297325608) (lf 10892384785) (lf 10892384785)) (node (lf 124531) (lf 8174887233413128) (lf 124531) (lf 124531))))) (node (node (node (node (lf 99973) (lf 64342709) (lf 5780426305054732) (lf 99973)) (node (lf 7824008820896910) (lf 13424765463576) (lf 13080619678770) (lf 7824008820896910)) (node (lf 10915272581729302) (lf 8947708622027800) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 30253883025) (lf 8948810818018348) (lf 30253883025) (lf 30253883025))) (node (node (lf 7048438653193348) (lf 207763) (lf 11426507803662) (lf 7048438653193348)) (node (lf 14103628297) (lf 17480963652648) (lf 14103628297) (lf 14103628297)) (node (lf 11122667829094444) (lf 7895475986406424) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 59093705) (lf 8950872670771246) (lf 59093705) (lf 59093705))) (node (node (lf 10876100109) (lf 204075) (lf 12254388970534) (lf 10876100109)) (node (lf 14641547789) (lf 17479754382394) (lf 14641547789) (lf 14641547789)) (node (lf 11428729413) (lf 17479744648220) (lf 11428729413) (lf 11428729413)) (node (lf 6381115388755739682) (lf 7895480549809210) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 8139287) (lf 210267) (lf 16377276061732) (lf 8139287)) (node (lf 12868113) (lf 6415394811697168) (lf 12868113) (lf 12868113)) (node (lf 105037) (lf 7260783699850270) (lf 105037) (lf 105037)) (node (lf 65918635) (lf 6202088480577544) (lf 65918635) (lf 65918635)))) (node (node (node (lf 5511685) (lf 64875241) (lf 6203738284902412) (lf 5511685)) (node (lf 15418974878864) (lf 21918923804) (lf 8389849811308612) (lf 15418974878864)) (node (lf 50687641) (lf 7259820821862424) (lf 50687641) (lf 50687641)) (node (lf 108179) (lf 8949360573836332) (lf 108179) (lf 108179))) (node (node (lf 53302923) (lf 206095) (lf 12116141563924) (lf 53302923)) (node (lf 31319216805) (lf 12805219316782) (lf 31319216805) (lf 31319216805)) (node (lf 17062196791) (lf 15414394371100) (lf 17062196791) (lf 17062196791)) (node (lf 113363) (lf 7190830224801844) (lf 113363) (lf 113363))) (node (node (lf 28089589385) (lf 214325) (lf 23932729394) (lf 28089589385)) (node (lf 8468059687) (lf 14183643782220) (lf 8468059687) (lf 8468059687)) (node (lf 20746823) (lf 15421642156060) (lf 20746823) (lf 20746823)) (node (lf 117349) (lf 8951012525644864) (lf 117349) (lf 117349))) (node (node (lf 19253271211028) (lf 205711) (lf 15965226039334) (lf 19253271211028)) (node (lf 13217941772456) (lf 7893688206256144) (lf 13217941772456) (lf 13217941772456)) (node (lf 14321218848908) (lf 8951007962242078) (lf 14321218848908) (lf 14321218848908)) (node (lf 34288291535) (lf 11703821554696) (lf 34288291535) (lf 34288291535)))) (node (node (node (lf 69127) (lf 66975475) (lf 8174475453420556) (lf 69127)) (node (lf 5263726381305709572) (lf 27700010012) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8202774059) (lf 7190001832978456) (lf 8202774059) (lf 8202774059)) (node (lf 48729) (lf 8950872402335788) (lf 48729) (lf 48729))) (node (node (lf 27560057477) (lf 218393) (lf 8385307883359252) (lf 27560057477)) (node (lf 5372024291182003210) (lf 13218341486644) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 34276212383) (lf 13217241782300) (lf 34276212383) (lf 34276212383)) (node (lf 24422941) (lf 6768205708162102) (lf 24422941) (lf 24422941))) (node (node (lf 7330463521249416) (lf 198981) (lf 6696460157996068) (lf 7330463521249416)) (node (lf 25682075303) (lf 6554757911556112) (lf 25682075303) (lf 25682075303)) (node (lf 5912387943877872708) (lf 7048715393062942) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16798750967972) (lf 8952251086848076) (lf 16798750967972) (lf 16798750967972))) (node (node (lf 7610840062175368) (lf 219519) (lf 13079533877290) (lf 7610840062175368)) (node (lf 8527149196461202) (lf 7894512839983120) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 27836386959) (lf 7893279110618152) (lf 27836386959) (lf 27836386959)) (node (lf 29151793) (lf 6696456399899656) (lf 29151793) (lf 29151793)))) (node (node (node (lf 5507387911) (lf 34290392767) (lf 16786373244940) (lf 5507387911)) (node (lf 5299825684776764422) (lf 13216058474526) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 33737762475) (lf 7894101596861464) (lf 33737762475) (lf 33737762475)) (node (lf 126687) (lf 7471617203530798) (lf 126687) (lf 126687))) (node (node (lf 4866635143709463558) (lf 202021) (lf 16375128553492) (lf 4866635143709463558)) (node (lf 6588487181) (lf 14182432414774) (lf 6588487181) (lf 6588487181)) (node (lf 98881) (lf 12805997094940) (lf 98881) (lf 98881)) (node (lf 115297) (lf 8951011183467574) (lf 115297) (lf 115297))) (node (node (lf 11422413333) (lf 210255) (lf 12116667949092) (lf 11422413333)) (node (lf 6697148857535630) (lf 15412515321872) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 31327621769) (lf 7049265148880926) (lf 31327621769) (lf 31327621769)) (node (lf 27562537) (lf 14523475451942) (lf 27562537) (lf 27562537))) (node (node (lf 9998691925767180) (lf 13425300239376) (lf 23650662448) (lf 9998691925767180)) (node (lf 47539861) (lf 12802238986264) (lf 47539861) (lf 47539861)) (node (lf 25469519) (lf 7190828614189096) (lf 25469519) (lf 25469519)) (node (lf 64874163) (lf 14311925774344) (lf 64874163) (lf 64874163)))))) (node (node (node (node (node (lf 5637) (lf 25579378755636) (lf 8175849306094600) (lf 5637)) (node (lf 10069198377858070) (lf 15412515341840) (lf 8386960908909616) (lf 10069198377858070)) (node (lf 47532693) (lf 17475181230104) (lf 47532693) (lf 47532693)) (node (lf 25469517) (lf 7473128226723880) (lf 25469517) (lf 25469517))) (node (node (lf 4757210232804084740) (lf 8989227831901374) (lf 16374054836236) (lf 4757210232804084740)) (node (lf 8104935117636742) (lf 14590448019486) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 17205014647962) (lf 7472301445513240) (lf 17205014647962) (lf 17205014647962)) (node (lf 8670640303869078) (lf 7190417102631982) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 27829019279) (lf 200999) (lf 8389843368857620) (lf 27829019279)) (node (lf 8199099917) (lf 17479217511478) (lf 8199099917) (lf 8199099917)) (node (lf 50691761) (lf 12806265531420) (lf 50691761) (lf 50691761)) (node (lf 15491736383696) (lf 7190831030108218) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 4974933053048890372) (lf 221519) (lf 14315683870756) (lf 4974933053048890372)) (node (lf 90673) (lf 6766276462525456) (lf 90673) (lf 90673)) (node (lf 8177644761352328) (lf 6556821374921758) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 61196969) (lf 15971284734000) (lf 61196969) (lf 61196969)))) (node (node (node (lf 75403) (lf 32943483573) (lf 6906326220285964) (lf 75403)) (node (lf 30241275545) (lf 13214558224408) (lf 26335021116) (lf 30241275545)) (node (lf 50163367) (lf 6555858496933912) (lf 50163367) (lf 50163367)) (node (lf 7895689420968080) (lf 7190004517333036) (lf 7895689420968080) (lf 7895689420968080))) (node (node (lf 3938827) (lf 200969) (lf 6696732083115022) (lf 3938827)) (node (lf 44388005) (lf 12804950881324) (lf 44388005) (lf 44388005)) (node (lf 8740697647) (lf 11566088993820) (lf 8740697647) (lf 8740697647)) (node (lf 111257) (lf 6556824327711796) (lf 111257) (lf 111257))) (node (node (lf 10876099081) (lf 198961) (lf 12117486886954) (lf 10876099081)) (node (lf 23801973389) (lf 14044996081728) (lf 23801973389) (lf 23801973389)) (node (lf 28642218693) (lf 15418957791260) (lf 28642218693) (lf 28642218693)) (node (lf 117411) (lf 7191381591232576) (lf 117411) (lf 117411))) (node (node (lf 40185479) (lf 213345) (lf 6697147621204006) (lf 40185479)) (node (lf 5478632320136138768) (lf 8948669620967440) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 5984586550283113540) (lf 7190827272011806) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12814616116631596) (lf 7328125834763272) (lf 12814616116631596) (lf 12814616116631596)))) (node (node (node (lf 18106885) (lf 125657) (lf 8174063136557068) (lf 18106885)) (node (lf 26147) (lf 26218093596) (lf 26147) (lf 26147)) (node (lf 50686633) (lf 6556270813797400) (lf 50686633) (lf 50686633)) (node (lf 6128983214411523092) (lf 8949635451745324) (lf 6128983214411523092) (lf 6128983214411523092))) (node (node (lf 10342375949) (lf 220433) (lf 15964432289812) (lf 10342375949)) (node (lf 61170345) (lf 13426113413166) (lf 61170345) (lf 61170345)) (node (lf 17062194735) (lf 12529507520540) (lf 17062194735) (lf 17062194735)) (node (lf 128723) (lf 7472854959427636) (lf 128723) (lf 128723))) (node (node (lf 23794621065) (lf 219447) (lf 26348652604) (lf 23794621065)) (node (lf 14910510607) (lf 14596229081166) (lf 14910510607) (lf 14910510607)) (node (lf 60658375) (lf 6344753068134430) (lf 60658375) (lf 60658375)) (node (lf 28625477) (lf 7473132521691208) (lf 28625477) (lf 28625477))) (node (node (lf 21649239689) (lf 207221) (lf 13079009066022) (lf 21649239689)) (node (lf 91699) (lf 7893825645210640) (lf 91699) (lf 91699)) (node (lf 14919441935) (lf 6415398032922664) (lf 14919441935) (lf 14919441935)) (node (lf 17486886587566) (lf 5851894024521736) (lf 17486886587566) (lf 17486886587566)))) (node (node (node (lf 18632199) (lf 128244) (lf 8174887770284044) (lf 18632199)) (node (lf 30783392389) (lf 34134096924) (lf 30783392389) (lf 30783392389)) (node (lf 16524273195) (lf 6556820569615384) (lf 16524273195) (lf 16524273195)) (node (lf 61011) (lf 8952246791880748) (lf 61011) (lf 61011))) (node (node (lf 14041895736452) (lf 217373) (lf 6908251439390740) (lf 14041895736452)) (node (lf 31590275755) (lf 14180414168116) (lf 31590275755) (lf 31590275755)) (node (lf 34275686047) (lf 15416273426460) (lf 34275686047) (lf 34275686047)) (node (lf 58043085) (lf 7050093003833398) (lf 58043085) (lf 58043085))) (node (node (lf 39660179) (lf 209221) (lf 6274522567693348) (lf 39660179)) (node (lf 32124526223) (lf 10877012555792) (lf 32124526223) (lf 32124526223)) (node (lf 31325523653) (lf 8948671500015646) (lf 31325523653) (lf 31325523653)) (node (lf 27037223) (lf 14527762571272) (lf 27037223) (lf 27037223))) (node (node (lf 15482395) (lf 19344930832) (lf 13079545936938) (lf 15482395)) (node (lf 8201201173) (lf 7895337473710096) (lf 8201201173) (lf 8201201173)) (node (lf 8389164252632206) (lf 7049266491058216) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 28627537) (lf 11700580406280) (lf 28627537) (lf 28627537))))) (node (node (node (node (lf 9739) (lf 125683) (lf 8388192490790920) (lf 9739)) (node (lf 21650814607) (lf 21917349912) (lf 8389847126954032) (lf 21650814607)) (node (lf 16791892478100) (lf 6555171302161432) (lf 16791892478100) (lf 16791892478100)) (node (lf 21271057) (lf 6345167264046124) (lf 21271057) (lf 21271057))) (node (node (lf 27017941639) (lf 49729) (lf 6695220254615566) (lf 27017941639)) (node (lf 5513169417) (lf 11842341328936) (lf 5513169417) (lf 5513169417)) (node (lf 8202775085) (lf 7472851201331224) (lf 8202775085) (lf 8202775085)) (node (lf 25473609) (lf 7190829419495470) (lf 25473609) (lf 25473609))) (node (node (lf 7259957204161670) (lf 208167) (lf 12254120535076) (lf 7259957204161670)) (node (lf 6588484109) (lf 13770116599866) (lf 6588484109) (lf 6588484109)) (node (lf 25953919136) (lf 17479207775260) (lf 25953919136) (lf 25953919136)) (node (lf 15491735330976) (lf 8950049647657018) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 12389946041476) (lf 217429) (lf 16789594470436) (lf 12389946041476)) (node (lf 8737021457) (lf 6063276210278416) (lf 8737021457) (lf 8737021457)) (node (lf 20747787) (lf 7260508821941278) (lf 20747787) (lf 20747787)) (node (lf 29153899) (lf 28354108) (lf 29153899) (lf 29153899)))) (node (node (node (lf 99987) (lf 130807) (lf 11291505739788) (lf 99987)) (node (lf 25946305169) (lf 14182424550424) (lf 31166877756) (lf 25946305169)) (node (lf 64843431) (lf 6133920906631192) (lf 64843431) (lf 64843431)) (node (lf 15421267873936) (lf 8949223134881836) (lf 15421267873936) (lf 15421267873936))) (node (node (lf 37558923) (lf 198925) (lf 13075775780878) (lf 37558923)) (node (lf 23800925833) (lf 14594746656812) (lf 23800925833) (lf 23800925833)) (node (lf 8740695583) (lf 12528165338140) (lf 8740695583) (lf 8740695583)) (node (lf 47643) (lf 7893830477048884) (lf 47643) (lf 47643))) (node (node (lf 9575653213215752) (lf 197939) (lf 15965777612842) (lf 9575653213215752)) (node (lf 23264315532) (lf 15418975371328) (lf 23264315532) (lf 23264315532)) (node (lf 28642216581) (lf 14183613110300) (lf 28642216581) (lf 28642216581)) (node (lf 118435) (lf 8950600208781376) (lf 118435) (lf 118435))) (node (node (lf 41758343) (lf 197987) (lf 8385997494050854) (lf 41758343)) (node (lf 25950510761) (lf 6767375974161424) (lf 25950510761) (lf 25950510761)) (node (lf 5984586550283110412) (lf 8950045889560606) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 33349199) (lf 6273006981097480) (lf 33349199) (lf 33349199)))) (node (node (node (lf 51712645) (lf 33355323) (lf 11426239368204) (lf 51712645)) (node (lf 91811) (lf 25007256604) (lf 91811) (lf 91811)) (node (lf 98985) (lf 7471064494922776) (lf 98985) (lf 98985)) (node (lf 29718055573) (lf 7472304129867820) (lf 29718055573) (lf 29718055573))) (node (node (lf 4829408839209325572) (lf 202005) (lf 6274108103346196) (lf 4829408839209325572)) (node (lf 7931189803) (lf 15416559452206) (lf 7931189803) (lf 7931189803)) (node (lf 25954186927) (lf 14041341775900) (lf 25954186927) (lf 25954186927)) (node (lf 128667) (lf 8950873476077620) (lf 128667) (lf 128667))) (node (node (lf 28097979021) (lf 203069) (lf 15970877886544) (lf 28097979021)) (node (lf 5444222897855681574) (lf 17483252431956) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 60657287) (lf 7892865451577374) (lf 60657287) (lf 60657287)) (node (lf 26511909) (lf 7895894745720904) (lf 26511909) (lf 26511909))) (node (node (lf 42283669) (lf 201607) (lf 8389845784776742) (lf 42283669)) (node (lf 15450533427) (lf 7471888054907920) (lf 15450533427) (lf 15450533427)) (node (lf 6020685853485732878) (lf 7189454224644136) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 8953285932850350) (lf 6696318960945160) (lf 8953285932850350) (lf 8953285932850350)))) (node (node (node (lf 52236935) (lf 125148) (lf 8175025209238540) (lf 52236935)) (node (lf 8034428933981316) (lf 11840973985822) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 5660817894048289818) (lf 7471614250740760) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 6165082517612825622) (lf 7049267296364590) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 10611335695) (lf 213279) (lf 8385995078131732) (lf 10611335695)) (node (lf 8245948290520738) (lf 15419382480948) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 34275679903) (lf 12805191785500) (lf 34275679903) (lf 34275679903)) (node (lf 48719) (lf 7894517940256822) (lf 48719) (lf 48719))) (node (node (lf 7400970914441363) (lf 214345) (lf 8174478674646052) (lf 7400970914441363)) (node (lf 25681548943) (lf 12388846811152) (lf 25681548943) (lf 25681548943)) (node (lf 29180138181) (lf 7259959066123294) (lf 29180138181) (lf 29180138181)) (node (lf 61197991) (lf 14523470733332) (lf 61197991) (lf 61197991))) (node (node (lf 49100435) (lf 13421542128656) (lf 16378081368106) (lf 49100435)) (node (lf 15717393941) (lf 8952243033784336) (lf 15717393941) (lf 15717393941)) (node (lf 10892384841) (lf 7893828866436136) (lf 10892384841) (lf 10892384841)) (node (lf 53809) (lf 12112897269768) (lf 53809) (lf 53809))))) (node (node (node (node (lf 71301) (lf 125653) (lf 16373517965320) (lf 71301)) (node (lf 25677872783) (lf 13423423281176) (lf 13492926052402) (lf 25677872783)) (node (lf 10911423350197270) (lf 7258858749180952) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 28105874065) (lf 7259960945171500) (lf 28105874065) (lf 28105874065))) (node (node (lf 27022144137) (lf 201987) (lf 12253578945550) (lf 27022144137)) (node (lf 14103629321) (lf 13426111840296) (lf 14103629321) (lf 14103629321)) (node (lf 8740170269) (lf 7895338547451928) (lf 8740170269) (lf 8740170269)) (node (lf 56994505) (lf 8950048037044270) (lf 56994505) (lf 56994505))) (node (node (lf 74257) (lf 197931) (lf 22053705764) (lf 74257)) (node (lf 14642600461) (lf 15418170064954) (lf 14642600461) (lf 14642600461)) (node (lf 102083) (lf 14181197181980) (lf 102083) (lf 102083)) (node (lf 54887) (lf 7895343110854714) (lf 54887) (lf 54887))) (node (node (lf 14592727393412) (lf 213335) (lf 14315691221028) (lf 14592727393412)) (node (lf 12868137) (lf 8948394743058448) (lf 12868137) (lf 12868137)) (node (lf 61710027) (lf 6768202486936606) (lf 61710027) (lf 61710027)) (node (lf 65920747) (lf 11013942417416) (lf 65920747) (lf 65920747)))) (node (node (node (lf 5509637) (lf 66973415) (lf 21511567372) (lf 5509637)) (node (lf 13215790084240) (lf 15413589083672) (lf 15968448335934) (lf 13215790084240)) (node (lf 48065193) (lf 6767239608948760) (lf 48065193) (lf 48065193)) (node (lf 109267) (lf 7260510700989484) (lf 109267) (lf 109267))) (node (node (lf 40705675) (lf 197903) (lf 11291507836948) (lf 40705675)) (node (lf 31317118601) (lf 17480964701228) (lf 31317118601) (lf 31317118601)) (node (lf 17062723103) (lf 14039999593500) (lf 17062723103) (lf 17062723103)) (node (lf 63003) (lf 7894105354957876) (lf 63003) (lf 63003))) (node (node (lf 23794622093) (lf 207155) (lf 14317315465264) (lf 23794622093)) (node (lf 6589009423) (lf 14595415386184) (lf 6589009423) (lf 6589009423)) (node (lf 8036632260609156) (lf 14596199980060) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 124611) (lf 8950875086690368) (lf 124611) (lf 124611))) (node (node (lf 78361) (lf 209257) (lf 8175028698899494) (lf 78361)) (node (lf 23801975441) (lf 8948807059921936) (lf 23801975441) (lf 23801975441)) (node (lf 29715958413) (lf 7895339352758302) (lf 29715958413) (lf 29715958413)) (node (lf 34288293583) (lf 7328538151626760) (lf 34288293583) (lf 34288293583)))) (node (node (node (lf 43330181) (lf 128755) (lf 11701117277196) (lf 43330181)) (node (lf 5263726381306497570) (lf 26894700572) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 95803) (lf 6556683130660888) (lf 95803) (lf 95803)) (node (lf 8600134121530516) (lf 7895066353897516) (lf 8600134121530516) (lf 8600134121530516))) (node (node (lf 4830535840239196676) (lf 213273) (lf 6203876797598740) (lf 4830535840239196676)) (node (lf 5372024291182269986) (lf 13424772803636) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34276212407) (lf 12392604915740) (lf 34276212407) (lf 34276212407)) (node (lf 25475661) (lf 7895892061366324) (lf 25475661) (lf 25475661))) (node (node (lf 28097987217) (lf 215361) (lf 5992772710976548) (lf 28097987217)) (node (lf 25682075307) (lf 6062176698642448) (lf 25682075307) (lf 25682075307)) (node (lf 10890807817) (lf 6415396690745374) (lf 10890807817) (lf 10890807817)) (node (lf 64342725) (lf 7895482965728332) (lf 64342725) (lf 64342725))) (node (node (lf 29167530633) (lf 213375) (lf 12117473255466) (lf 29167530633)) (node (lf 25146779283) (lf 7190825392963600) (lf 25146779283) (lf 25146779283)) (node (lf 32132931271) (lf 6415535471877160) (lf 32132931271) (lf 32132931271)) (node (lf 29153841) (lf 5992768952880136) (lf 29153841) (lf 29153841)))) (node (node (node (lf 52252295) (lf 33349183) (lf 15961736378380) (lf 52252295)) (node (lf 5299825684777029154) (lf 13424498599966) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 25684694683) (lf 7049676660438040) (lf 25684694683) (lf 25684694683)) (node (lf 108231) (lf 7893692232788014) (lf 108231) (lf 108231))) (node (node (lf 10615537167) (lf 220447) (lf 13076581087252) (lf 10615537167)) (node (lf 88621) (lf 13425310200886) (lf 88621) (lf 88621)) (node (lf 8950050334530718) (lf 15416541862940) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 114383) (lf 7473130105772086) (lf 114383) (lf 114383))) (node (node (lf 11416119827) (lf 211277) (lf 6697147352768548) (lf 11416119827)) (node (lf 32128196263) (lf 13763241588752) (lf 32128196263) (lf 32128196263)) (node (lf 31325522569) (lf 6415946446563358) (lf 31325522569) (lf 31325522569)) (node (lf 60657319) (lf 14523474927652) (lf 60657319) (lf 60657319))) (node (node (lf 9996488740972556) (lf 12528860032016) (lf 13492657616944) (lf 9996488740972556)) (node (lf 15717386773) (lf 11977602119704) (lf 15717386773) (lf 15717386773)) (node (lf 13040393801) (lf 7894103744345128) (lf 13040393801) (lf 13040393801)) (node (lf 30729779) (lf 8385993467518984) (lf 30729779) (lf 30729779))))) (node (node (node (node (lf 71303) (lf 64334517) (lf 6202638773266444) (lf 71303)) (node (lf 7824008820894862) (lf 12803740038168) (lf 15968447265852) (lf 7824008820894862)) (node (lf 50163379) (lf 6063277284020248) (lf 50163379) (lf 50163379)) (node (lf 30253882057) (lf 6415948325611564) (lf 30253882057) (lf 30253882057))) (node (node (lf 7048439726935172) (lf 208131) (lf 6696457205206030) (lf 7048439726935172)) (node (lf 14105727497) (lf 12392634017836) (lf 14105727497) (lf 14105727497)) (node (lf 11122461266434076) (lf 8951007156935704) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 115417) (lf 8951010109725742) (lf 115417) (lf 115417))) (node (node (lf 6581132809) (lf 207147) (lf 22322116646) (lf 6581132809)) (node (lf 14645746189) (lf 17480968371258) (lf 14645746189) (lf 14645746189)) (node (lf 13576213061) (lf 13769684058140) (lf 13576213061) (lf 13576213061)) (node (lf 118501) (lf 8951011720338490) (lf 118501) (lf 118501))) (node (node (lf 6565383) (lf 212315) (lf 11704606938150) (lf 6565383)) (node (lf 8737018385) (lf 6556132301101072) (lf 8737018385) (lf 8737018385)) (node (lf 10354461197) (lf 7471889933956126) (lf 10354461197) (lf 10354461197)) (node (lf 61707947) (lf 9638996088840) (lf 61707947) (lf 61707947)))) (node (node (node (lf 9705989) (lf 126709) (lf 6274107029604364) (lf 9705989)) (node (lf 15418974875792) (lf 26213891100) (lf 16381571029060) (lf 15418974875792)) (node (lf 98999) (lf 7470927055968280) (lf 98999) (lf 98999)) (node (lf 109141) (lf 6768204365984812) (lf 109141) (lf 109141))) (node (node (lf 72205) (lf 211217) (lf 12253580518420) (lf 72205)) (node (lf 44386953) (lf 12805194150958) (lf 44386953) (lf 44386953)) (node (lf 8471207455) (lf 17475986537500) (lf 8471207455) (lf 8471207455)) (node (lf 113355) (lf 7261198969503796) (lf 113355) (lf 113355))) (node (node (lf 23798817423) (lf 219445) (lf 13080633310258) (lf 23798817423)) (node (lf 6319525391) (lf 14595952257100) (lf 6319525391) (lf 6319525391)) (node (lf 27038279) (lf 17483234322460) (lf 27038279) (lf 27038279)) (node (lf 28627557) (lf 7895893671979072) (lf 28627557) (lf 28627557))) (node (node (lf 9857674860046344) (lf 218023) (lf 22308485158) (lf 9857674860046344)) (node (lf 12186746441872) (lf 8949219376785424) (lf 12186746441872) (lf 12186746441872)) (node (lf 15146256012428) (lf 7895889108576286) (lf 15146256012428) (lf 15146256012428)) (node (lf 34288291503) (lf 12116138418184) (lf 34288291503) (lf 34288291503)))) (node (node (node (lf 3936775) (lf 66975419) (lf 11701129860108) (lf 3936775)) (node (lf 24338846373) (lf 28496930844) (lf 24338846373) (lf 24338846373)) (node (lf 8202769947) (lf 7260370577680408) (lf 8202769947) (lf 8202769947)) (node (lf 45639) (lf 7473266202549292) (lf 45639) (lf 45639))) (node (node (lf 11839114384516) (lf 220441) (lf 11702191019028) (lf 11839114384516)) (node (lf 25144679083) (lf 13426114986036) (lf 25144679083) (lf 25144679083)) (node (lf 25684700831) (lf 13766999693340) (lf 25684700831) (lf 25684700831)) (node (lf 24418845) (lf 7190418176373814) (lf 24418845) (lf 24418845))) (node (node (lf 7330465535301768) (lf 200005) (lf 7329778860313636) (lf 7330465535301768)) (node (lf 23802498703) (lf 6765864145661968) (lf 23802498703) (lf 23802498703)) (node (lf 5911824443228325896) (lf 7189452882466846) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 118375) (lf 7895895551027278) (lf 118375) (lf 118375))) (node (node (lf 79387) (lf 221567) (lf 14316489177130) (lf 79387)) (node (lf 8527424074368146) (lf 8950044010512400) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 32132404879) (lf 8948810281147432) (lf 32132404879) (lf 32132404879)) (node (lf 56913) (lf 7329775102217224) (lf 56913) (lf 56913)))) (node (node (node (lf 5509489161) (lf 17557085609182) (lf 7331424906542092) (lf 5509489161)) (node (lf 31052357287) (lf 13426109218846) (lf 31052357287) (lf 31052357287)) (node (lf 13081846043802) (lf 8949632767390744) (lf 13081846043802) (lf 13081846043802)) (node (lf 114327) (lf 7893829671742510) (lf 114327) (lf 114327))) (node (node (lf 21378702987) (lf 204069) (lf 16787446986772) (lf 21378702987)) (node (lf 14642600491) (lf 14592999467062) (lf 14642600491) (lf 14642600491)) (node (lf 8740698673) (lf 13218315528220) (lf 8740698673) (lf 8740698673)) (node (lf 25473617) (lf 7895892329801782) (lf 25473617) (lf 25473617))) (node (node (lf 11416119813) (lf 213327) (lf 12254094320676) (lf 11416119813)) (node (lf 8386960926004390) (lf 17474107488272) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 31329718921) (lf 7190002638284830) (lf 31329718921) (lf 31329718921)) (node (lf 12673603213496360) (lf 28363487270) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 5119330265992800268) (lf 13216054804496) (lf 16378886649904) (lf 5119330265992800268)) (node (lf 64318131) (lf 13214557419544) (lf 64318131) (lf 64318131)) (node (lf 21274129) (lf 7472303592996904) (lf 21274129) (lf 21274129)) (node (lf 65922739) (lf 15961199507464) (lf 65922739) (lf 65922739)))))) (node (node (node (node (node (lf 9733) (lf 13096641922902068) (lf 7331836686534664) (lf 9733)) (node (lf 10069198377858062) (lf 15419373043728) (lf 13492668106800) (lf 10069198377858062)) (node (lf 64318117) (lf 6062590089247768) (lf 64318117) (lf 64318117)) (node (lf 13040392721) (lf 7895890450753576) (lf 13040392721) (lf 13040392721))) (node (node (lf 4758336132710927364) (lf 65121) (lf 16786373269516) (lf 4758336132710927364)) (node (lf 8104935922943110) (lf 14594742986782) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8740173365) (lf 7894513913724952) (lf 8740173365) (lf 8740173365)) (node (lf 25473621) (lf 7471892081439790) (lf 25473621) (lf 25473621))) (node (node (lf 27829026447) (lf 202023) (lf 16375128578068) (lf 27829026447)) (node (lf 14645746219) (lf 17480967322678) (lf 14645746219) (lf 14645746219)) (node (lf 50691745) (lf 13218583964700) (lf 50691745) (lf 50691745)) (node (lf 7931769028452512) (lf 7261199774810170) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 28628560531) (lf 211285) (lf 15964957603876) (lf 28628560531)) (node (lf 12869165) (lf 7469963909544976) (lf 12869165) (lf 12869165)) (node (lf 8177645701663880) (lf 6767927609027614) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61182633) (lf 28366633010) (lf 61182633) (lf 61182633)))) (node (node (node (lf 83595) (lf 126583) (lf 7328538688497676) (lf 83595)) (node (lf 25946308241) (lf 13426107645976) (lf 15970863194172) (lf 25946308241)) (node (lf 50163351) (lf 6766964731039768) (lf 50163351) (lf 50163351)) (node (lf 14390073069712) (lf 7260373262034988) (lf 14390073069712) (lf 14390073069712))) (node (node (lf 11278859) (lf 201993) (lf 8385581955961870) (lf 11278859)) (node (lf 22726658697) (lf 13425307579436) (lf 22726658697) (lf 22726658697)) (node (lf 8740697631) (lf 11840967949340) (lf 8740697631) (lf 8740697631)) (node (lf 48733) (lf 6767930561817652) (lf 48733) (lf 48733))) (node (node (lf 10884489741) (lf 201009) (lf 12254925841450) (lf 10884489741)) (node (lf 12117892221068) (lf 14182435036224) (lf 12117892221068) (lf 12117892221068)) (node (lf 30789702341) (lf 17480549957660) (lf 30789702341) (lf 30789702341)) (node (lf 120551) (lf 7261750335934528) (lf 120551) (lf 120551))) (node (node (lf 48050839) (lf 215393) (lf 6908253855309862) (lf 48050839)) (node (lf 23802501801) (lf 6345163505949712) (lf 23802501801) (lf 23802501801)) (node (lf 5984022775292528652) (lf 7261196016713758) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 122479) (lf 11015016163336) (lf 122479) (lf 122479)))) (node (node (node (lf 37032581) (lf 119513) (lf 11288812996620) (lf 37032581)) (node (lf 84643) (lf 24201947164) (lf 84643) (lf 84643)) (node (lf 98997) (lf 6767377047903256) (lf 98997) (lf 98997)) (node (lf 6128983214008076308) (lf 7050091661656108) (lf 6128983214008076308) (lf 6128983214008076308))) (node (node (lf 10346570253) (lf 210195) (lf 21513689108) (lf 10346570253)) (node (lf 31319216777) (lf 13770113454126) (lf 31319216777) (lf 31319216777)) (node (lf 17062194719) (lf 12804386476060) (lf 17062194719) (lf 17062194719)) (node (lf 108187) (lf 8950598598168628) (lf 108187) (lf 108187))) (node (node (lf 28089588361) (lf 210235) (lf 31180509244) (lf 28089588361)) (node (lf 8468057615) (lf 15420862808142) (lf 8468057615) (lf 8468057615)) (node (lf 52792967) (lf 6415121812836382) (lf 52792967) (lf 52792967)) (node (lf 28625445) (lf 7895344989902920) (lf 28625445) (lf 28625445))) (node (node (lf 42283671) (lf 203659) (lf 8388196517322790) (lf 42283671)) (node (lf 7933291059) (lf 8949356815739920) (lf 7933291059) (lf 7933291059)) (node (lf 14918913551) (lf 6556135522326568) (lf 14918913551) (lf 14918913551)) (node (lf 16455422287022) (lf 5992631513925640) (lf 16455422287022) (lf 16455422287022)))) (node (node (node (lf 37556871) (lf 65661148) (lf 12113446723596) (lf 37556871)) (node (lf 6345029317903492) (lf 34142485532) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 5658706694147429402) (lf 6767926803721240) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 60999) (lf 6415948594047022) (lf 60999) (lf 60999))) (node (node (lf 14041896524420) (lf 218397) (lf 7330463907602452) (lf 14041896524420)) (node (lf 25144678027) (lf 14182431890484) (lf 25144678027) (lf 25144678027)) (node (lf 25683648159) (lf 17477865592860) (lf 25683648159) (lf 25683648159)) (node (lf 113365) (lf 7190830493237302) (lf 113365) (lf 113365))) (node (node (lf 40708755) (lf 202055) (lf 11704338502692) (lf 40708755)) (node (lf 25681548967) (lf 11564209944592) (lf 25681548967) (lf 25681548967)) (node (lf 31327621831) (lf 6345165384997918) (lf 31327621831) (lf 31327621831)) (node (lf 62771943) (lf 15352396292104) (lf 62771943) (lf 62771943))) (node (node (lf 41760403) (lf 26210220048) (lf 8386960103603242) (lf 41760403)) (node (lf 15719492147) (lf 8950868644239376) (lf 15719492147) (lf 15719492147)) (node (lf 8389164252630158) (lf 7893691427481640) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 55889) (lf 7330049980126216) (lf 55889) (lf 55889))))) (node (node (node (node (lf 34323) (lf 64349877) (lf 8599298724896776) (lf 34323)) (node (lf 25677872795) (lf 26212317208) (lf 16378886674480) (lf 25677872795)) (node (lf 93751) (lf 6766277536267288) (lf 93751) (lf 93751)) (node (lf 25469457) (lf 6767379732257836) (lf 25469457) (lf 25469457))) (node (node (lf 20573393541) (lf 197891) (lf 11428945218574) (lf 20573393541)) (node (lf 14103629349) (lf 12804414010408) (lf 14103629349) (lf 14103629349)) (node (lf 8202775069) (lf 8950594840072216) (lf 8202775069) (lf 8202775069)) (node (lf 25473561) (lf 7261198164197422) (lf 25473561) (lf 25473561))) (node (node (lf 7259959083474570) (lf 214313) (lf 22053681188) (lf 7259959083474570)) (node (lf 14642600485) (lf 14044994508858) (lf 14642600485) (lf 14642600485)) (node (lf 35395) (lf 13219120837660) (lf 35395) (lf 35395)) (node (lf 52837) (lf 7472855764734010) (lf 52837) (lf 52837))) (node (node (lf 14588969297028) (lf 218453) (lf 8175853064191012) (lf 14588969297028)) (node (lf 17064495) (lf 6555857423192080) (lf 17064495) (lf 17064495)) (node (lf 5948486421909898250) (lf 7471615056047134) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 28628523) (lf 55367740) (lf 28628523) (lf 28628523)))) (node (node (node (lf 6836920372497540) (lf 126695) (lf 11428944694284) (lf 6836920372497540)) (node (lf 30241272465) (lf 14590446446616) (lf 16386402865212) (lf 30241272465)) (node (lf 25683644055) (lf 6345027140737048) (lf 25683644055) (lf 25683644055)) (node (lf 43603) (lf 6767929488075820) (lf 43603) (lf 43603))) (node (node (lf 40704651) (lf 199949) (lf 15962004813838) (lf 40704651)) (node (lf 31319216807) (lf 15416291016748) (lf 31319216807) (lf 31319216807)) (node (lf 17062723127) (lf 12803044293660) (lf 17062723127) (lf 17062723127)) (node (lf 42523) (lf 8949361647578164) (lf 42523) (lf 42523))) (node (node (lf 9575653213214728) (lf 199987) (lf 22859012138) (lf 9575653213214728)) (node (lf 23667755148) (lf 15419385626688) (lf 23667755148) (lf 23667755148)) (node (lf 8036632798268098) (lf 14595931543580) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 124651) (lf 7262025213843520) (lf 124651) (lf 124651))) (node (node (lf 48053911) (lf 202083) (lf 8597103728156710) (lf 48053911)) (node (lf 23802499729) (lf 7259957187075088) (lf 23802499729) (lf 23802499729)) (node (lf 28105348749) (lf 7472852006637598) (lf 28105348749) (lf 28105348749)) (node (lf 33349167) (lf 10188751906824) (lf 33349167) (lf 33349167)))) (node (node (node (lf 39131781) (lf 32302651) (lf 6696456936770572) (lf 39131781)) (node (lf 84517) (lf 26221245468) (lf 84517) (lf 84517)) (node (lf 98969) (lf 7893276963134488) (lf 98969) (lf 98969)) (node (lf 32939281045) (lf 7894516598079532) (lf 32939281045) (lf 32939281045))) (node (node (lf 4830534739116168196) (lf 205077) (lf 11289874155540) (lf 4830534739116168196)) (node (lf 7931188747) (lf 15419380908078) (lf 7931188747) (lf 7931188747)) (node (lf 25954186911) (lf 15415736553500) (lf 25954186911) (lf 25954186911)) (node (lf 8811378329097370) (lf 7473267276291124) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 23798817417) (lf 209815) (lf 27959285840) (lf 23798817417)) (node (lf 5444222897855681550) (lf 17484854656096) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8106588688450694) (lf 8948396622106654) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64344805) (lf 8951425916250184) (lf 64344805) (lf 64344805))) (node (node (lf 40184457) (lf 213919) (lf 12117460672554) (lf 40184457)) (node (lf 5516420955310679586) (lf 7894100523119632) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 6020685853485730830) (lf 7470929203451944) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 29153897) (lf 7329637663262728) (lf 29153897) (lf 29153897)))) (node (node (node (lf 43851399) (lf 130687) (lf 13075507345420) (lf 43851399)) (node (lf 8034429470852228) (lf 13423424854046) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 5660817893911712794) (lf 7893826718952472) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 111303) (lf 7190004785768494) (lf 111303) (lf 111303))) (node (node (lf 10615529999) (lf 215327) (lf 12251946837012) (lf 10615529999)) (node (lf 8245123388097674) (lf 17478949076020) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 6768549873409182) (lf 13217510218780) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 65119) (lf 8950049110786102) (lf 65119) (lf 65119))) (node (node (lf 76309) (lf 216393) (lf 11704351085604) (lf 76309)) (node (lf 32128196267) (lf 12526286288912) (lf 32128196267) (lf 32128196267)) (node (lf 31327621829) (lf 7471065300229150) (lf 31327621829) (lf 31327621829)) (node (lf 64872167) (lf 12114517057556) (lf 64872167) (lf 64872167))) (node (node (lf 12803069781130) (lf 12391421077520) (lf 12255704933424) (lf 12803069781130)) (node (lf 8201194005) (lf 10878086297624) (lf 8201194005) (lf 8201194005)) (node (lf 13040393805) (lf 8949360036965416) (lf 13040393805) (lf 13040393805)) (node (lf 27566641) (lf 6697143594672136) (lf 27566641) (lf 27566641))))) (node (node (node (node (lf 75397) (lf 125621) (lf 11014211902476) (lf 75397)) (node (lf 7821947101064334) (lf 12391423174680) (lf 23919097906) (lf 7821947101064334)) (node (lf 10915272581735462) (lf 7469964983286808) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 30253883081) (lf 7471067179277356) (lf 30253883081) (lf 30253883081))) (node (node (lf 5921439234722948) (lf 203659) (lf 16376747580430) (lf 5921439234722948)) (node (lf 6587435529) (lf 15419379335208) (lf 6587435529) (lf 6587435529)) (node (lf 8740166173) (lf 8950869717981208) (lf 8740166173) (lf 8740166173)) (node (lf 111317) (lf 8950597792862254) (lf 111317) (lf 111317))) (node (node (lf 2285640201) (lf 199979) (lf 16789606033444) (lf 2285640201)) (node (lf 8199096845) (lf 15419384053818) (lf 8199096845) (lf 8199096845)) (node (lf 104131) (lf 14593515615260) (lf 104131) (lf 104131)) (node (lf 54851) (lf 8950874281383994) (lf 54851) (lf 54851))) (node (node (lf 14592728181380) (lf 214359) (lf 15964958674980) (lf 14592728181380)) (node (lf 8737020433) (lf 6133919832889360) (lf 8737020433) (lf 8737020433)) (node (lf 54367883) (lf 7049677465744414) (lf 54367883) (lf 54367883)) (node (lf 62772939) (lf 5779876012365832) (lf 62772939) (lf 62772939)))) (node (node (node (lf 9703941) (lf 66973367) (lf 21511591948) (lf 9703941)) (node (lf 15414813339792) (lf 15419375140888) (lf 8389849006002238) (lf 15414813339792)) (node (lf 93877) (lf 7048714587756568) (lf 93877) (lf 93877)) (node (lf 108227) (lf 7471616935095340) (lf 108227) (lf 108227))) (node (node (lf 44899979) (lf 200975) (lf 11428946791444) (lf 44899979)) (node (lf 46486181) (lf 12392902453294) (lf 46486181) (lf 46486181)) (node (lf 8471211567) (lf 14177439071260) (lf 8471211567) (lf 8471211567)) (node (lf 6237280849675981850) (lf 8949636525487156) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 28089589389) (lf 211253) (lf 23664318512) (lf 28089589389)) (node (lf 14911036967) (lf 15420057501768) (lf 14911036967) (lf 14911036967)) (node (lf 8036632797480068) (lf 15420836846620) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 100003) (lf 7473268886903872) (lf 100003) (lf 100003))) (node (node (lf 19244814706696) (lf 199021) (lf 12254375339046) (lf 19244814706696)) (node (lf 25950509713) (lf 6767788291024912) (lf 25950509713) (lf 25950509713)) (node (lf 15146256012484) (lf 8950870523287582) (lf 15146256012484) (lf 15146256012484)) (node (lf 34288293551) (lf 8172963088050184) (lf 34288293551) (lf 34288293551)))) (node (node (node (lf 51718789) (lf 128747) (lf 6696731814679564) (lf 51718789)) (node (lf 5263725831013024772) (lf 27423184924) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8471737907) (lf 6767789364766744) (lf 8471737907) (lf 8471737907)) (node (lf 8599858840176788) (lf 8950597524426796) (lf 8599858840176788) (lf 8599858840176788))) (node (node (lf 27560057483) (lf 214297) (lf 6274245542300692) (lf 27560057483)) (node (lf 5372023466279846922) (lf 12806024623156) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25954180767) (lf 12530044393500) (lf 25954180767) (lf 25954180767)) (node (lf 25475613) (lf 8951423231895604) (lf 25475613) (lf 25475613))) (node (node (lf 6203464102779016) (lf 219457) (lf 6203878945082404) (lf 6203464102779016)) (node (lf 23802500751) (lf 6132545443344400) (lf 23802500751) (lf 23802500751)) (node (lf 14112033289) (lf 6556134180149278) (lf 14112033289) (lf 14112033289)) (node (lf 64342693) (lf 7895895282591820) (lf 64342693) (lf 64342693))) (node (node (lf 56967833) (lf 215423) (lf 12254899627050) (lf 56967833)) (node (lf 6556824359486610) (lf 7261194137665552) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 28105870991) (lf 6556272961281064) (lf 28105870991) (lf 28105870991)) (node (lf 56937) (lf 6203875186985992) (lf 56937) (lf 56937)))) (node (node (node (lf 70153) (lf 6885977045520137278) (lf 18818824204) (lf 70153)) (node (lf 5299825134215644166) (lf 12803741611038) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 33738815147) (lf 7190414149841944) (lf 33738815147) (lf 33738815147)) (node (lf 126675) (lf 8949223403317294) (lf 126675) (lf 126675))) (node (node (lf 4865508142411944966) (lf 198949) (lf 15962810120212) (lf 4865508142411944966)) (node (lf 6588487205) (lf 13218609922102) (lf 6588487205) (lf 6588487205)) (node (lf 8950050333482142) (lf 17478134029340) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 130783) (lf 8950873744513078) (lf 130783) (lf 130783))) (node (node (lf 7121154581) (lf 212301) (lf 7330466055086116) (lf 7121154581)) (node (lf 32123997839) (lf 14175560022032) (lf 32123997839) (lf 32123997839)) (node (lf 31329723081) (lf 6556683935967262) (lf 31329723081) (lf 31329723081)) (node (lf 8671741968485542) (lf 14523743364132) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 9998687764228108) (lf 12526289710096) (lf 14317294483504) (lf 9998687764228108)) (node (lf 10844766129644564) (lf 12389920552984) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 21274185) (lf 8949634914874408) (lf 21274185) (lf 21274185)) (node (lf 64875251) (lf 12250336224264) (lf 64875251) (lf 64875251))))) (node (node (node (node (lf 75399) (lf 64342741) (lf 6273007517968396) (lf 75399)) (node (lf 7824008685366414) (lf 13425302336536) (lf 25529711676) (lf 7824008685366414)) (node (lf 48064167) (lf 6133646028722200) (lf 48064167) (lf 48064167)) (node (lf 28105347729) (lf 6556685815015468) (lf 28105347729) (lf 28105347729))) (node (node (lf 7048439728771718) (lf 220075) (lf 8385307078052878) (lf 7048439728771718)) (node (lf 10421727417093156) (lf 13424502269996) (lf 10421727417093156) (lf 10421727417093156)) (node (lf 11122667827517468) (lf 7895888303269912) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 59093657) (lf 7895891256059950) (lf 59093657) (lf 59093657))) (node (node (lf 10876100105) (lf 210223) (lf 13079022697510) (lf 10876100105)) (node (lf 23801976485) (lf 13769707917376) (lf 23801976485) (lf 23801976485)) (node (lf 5840188786643076100) (lf 14044563013660) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120549) (lf 7895892866672698) (lf 120549) (lf 120549))) (node (node (lf 14430743) (lf 221531) (lf 8174478943081510) (lf 14430743)) (node (lf 17064489) (lf 6767238535206928) (lf 17064489) (lf 17064489)) (node (lf 10891856397) (lf 7894102402167838) (lf 10891856397) (lf 10891856397)) (node (lf 17211874710698) (lf 7327988395808776) (lf 17211874710698) (lf 17211874710698)))) (node (node (node (lf 18094597) (lf 126697) (lf 11288800413708) (lf 18094597)) (node (lf 18979) (lf 26216517660) (lf 16793889462340) (lf 18979)) (node (lf 48059033) (lf 7893139524179992) (lf 48059033) (lf 48059033)) (node (lf 15725791765) (lf 7049679344792620) (lf 15725791765) (lf 15725791765))) (node (node (lf 3896777227) (lf 213265) (lf 21513664532) (lf 3896777227)) (node (lf 61166245) (lf 13425308103726) (lf 61166245) (lf 61166245)) (node (lf 17062196783) (lf 11842310131740) (lf 17062196783) (lf 17062196783)) (node (lf 128733) (lf 7472305203609652) (lf 128733) (lf 128733))) (node (node (lf 28093784719) (lf 210231) (lf 14317583900722) (lf 28093784719)) (node (lf 14910510631) (lf 14595960645708) (lf 14910510631) (lf 14910510631)) (node (lf 19172871) (lf 17484844941340) (lf 19172871) (lf 19172871)) (node (lf 30724709) (lf 8951424842508352) (lf 30724709) (lf 30724709))) (node (node (lf 19253271211016) (lf 199029) (lf 16377544472614) (lf 19253271211016)) (node (lf 13217941772432) (lf 6556819495873552) (lf 13217941772432) (lf 13217941772432)) (node (lf 15145852569740) (lf 8951420279105566) (lf 15145852569740) (lf 15145852569740)) (node (lf 32138698415) (lf 12253577372680) (lf 32138698415) (lf 32138698415)))) (node (node (node (lf 10228231) (lf 65922747) (lf 8385581687526412) (lf 10228231)) (node (lf 23264053893) (lf 28505319452) (lf 23264053893) (lf 23264053893)) (node (lf 16524801579) (lf 7471476811786264) (lf 16524801579) (lf 16524801579)) (node (lf 61017) (lf 8951009841290284) (lf 61017) (lf 61017))) (node (node (lf 14038137640068) (lf 211229) (lf 6274932737073172) (lf 14038137640068)) (node (lf 23533541003) (lf 13768097304628) (lf 23533541003) (lf 23533541003)) (node (lf 34275686071) (lf 14041878648860) (lf 34275686071) (lf 34275686071)) (node (lf 59095765) (lf 7471893155181622) (lf 59095765) (lf 59095765))) (node (node (lf 75283) (lf 202053) (lf 8174203796737060) (lf 75283)) (node (lf 32124526247) (lf 7469551592681488) (lf 32124526247) (lf 32124526247)) (node (lf 5912387943877872648) (lf 7259821627168798) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 29151847) (lf 8951426721556558) (lf 29151847) (lf 29151847))) (node (node (lf 8141339) (lf 10464705392656) (lf 15965762910250) (lf 8141339)) (node (lf 8527424342803602) (lf 7191375148781584) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 32132402831) (lf 6415947788740648) (lf 32132402831) (lf 32132402831)) (node (lf 56881) (lf 8174200038640648) (lf 56881) (lf 56881)))) (node (node (node (lf 9804456457) (lf 17557085600958) (lf 13487836268556) (lf 9804456457)) (node (lf 6415535501558918) (lf 13770109259806) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 17205419664554) (lf 7050088977301528) (lf 17205419664554) (lf 17205419664554)) (node (lf 126663) (lf 8949360842271790) (lf 126663) (lf 126663))) (node (node (lf 21378702983) (lf 207141) (lf 8387369467676692) (lf 21378702983)) (node (lf 8199099941) (lf 14594749278262) (lf 8199099941) (lf 8199099941)) (node (lf 17071677) (lf 14042952394780) (lf 17071677) (lf 17071677)) (node (lf 12391577405141072) (lf 8951423500331062) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 11422415381) (lf 215375) (lf 6697284791723044) (lf 11422415381)) (node (lf 8385998717799566) (lf 6062589015505936) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 8177645701663940) (lf 7471477617092638) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61198025) (lf 14526159816742) (lf 61198025) (lf 61198025))) (node (node (lf 9998691925764108) (lf 13213484482576) (lf 16791205083184) (lf 9998691925764108)) (node (lf 24340417173) (lf 13764315330584) (lf 24340417173) (lf 24340417173)) (node (lf 13040392777) (lf 7894516061208616) (lf 13040392777) (lf 13040392777)) (node (lf 8813030826419378) (lf 18281953288) (lf 8813030826419378) (lf 8813030826419378)))))) (node (node (node (node (node (lf 34309) (lf 13096641922902068) (lf 8177086256685064) (lf 34309)) (node (lf 10069198377856014) (lf 17474107508240) (lf 14317301833776) (lf 10069198377856014)) (node (lf 64318101) (lf 6344065068055576) (lf 64318101) (lf 64318101)) (node (lf 21273105) (lf 8951421621282856) (lf 21273105) (lf 21273105))) (node (node (lf 4758337232222555140) (lf 65089) (lf 11015017736206) (lf 4758337232222555140)) (node (lf 86569) (lf 15419376713758) (lf 86569) (lf 86569)) (node (lf 8740173357) (lf 8950045084254232) (lf 8740173357) (lf 8740173357)) (node (lf 23374409) (lf 7894104549651502) (lf 23374409) (lf 23374409))) (node (node (lf 6132957785691270) (lf 204071) (lf 11704364717092) (lf 6132957785691270)) (node (lf 14641550861) (lf 13219146793018) (lf 14641550861) (lf 14641550861)) (node (lf 25954181793) (lf 14592978742300) (lf 25954181793) (lf 25954181793)) (node (lf 15491736383648) (lf 7472306008916026) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 28628560517) (lf 212309) (lf 22040049700) (lf 28628560517)) (node (lf 6589010449) (lf 7892176377756688) (lf 6589010449) (lf 6589010449)) (node (lf 8177645701662856) (lf 7049402587835422) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 16042568028328) (lf 31193878588) (lf 16042568028328) (lf 16042568028328)))) (node (node (node (lf 99979) (lf 33353271) (lf 8172963624921100) (lf 99979)) (node (lf 30241275537) (lf 13770107686936) (lf 27945639996) (lf 30241275537)) (node (lf 64847543) (lf 7892864646271000) (lf 64847543) (lf 64847543)) (node (lf 15421268400272) (lf 7471479496140844) (lf 15421268400272) (lf 15421268400272))) (node (node (lf 19667467) (lf 206089) (lf 6697144399978510) (lf 19667467)) (node (lf 31317118629) (lf 13217267744812) (lf 31317118629) (lf 31317118629)) (node (lf 17062723131) (lf 11978407427100) (lf 17062723131) (lf 17062723131)) (node (lf 47691) (lf 7190143030029364) (lf 47691) (lf 47691))) (node (node (lf 10884489737) (lf 203057) (lf 22858987562) (lf 10884489737)) (node (lf 23667758244) (lf 14594341644352) (lf 23667758244) (lf 23667758244)) (node (lf 30791799493) (lf 14595394670620) (lf 30791799493) (lf 30791799493)) (node (lf 124647) (lf 7472856570040384) (lf 124647) (lf 124647))) (node (node (lf 41758355) (lf 217441) (lf 7330466323521574) (lf 41758355)) (node (lf 25950510765) (lf 6415532250651664) (lf 25950510765) (lf 25950510765)) (node (lf 5984585725245949964) (lf 7472302250819614) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 33349227) (lf 5780425768183816) (lf 33349227) (lf 33349227)))) (node (node (node (lf 39129733) (lf 33081643224) (lf 8385169370662924) (lf 39129733)) (node (lf 85667) (lf 24470383644) (lf 85667) (lf 85667)) (node (lf 92841) (lf 7048852026711064) (lf 92841) (lf 92841)) (node (lf 32940337861) (lf 7190829151060012) (lf 32940337861) (lf 32940337861))) (node (node (lf 10342373893) (lf 212243) (lf 16376749153300) (lf 10342373893)) (node (lf 61166217) (lf 14044991363118) (lf 61166217) (lf 61166217)) (node (lf 17062190623) (lf 13216704909340) (lf 17062190623) (lf 17062190623)) (node (lf 128715) (lf 7473129837336628) (lf 128715) (lf 128715))) (node (node (lf 23798817421) (lf 212283) (lf 41998396) (lf 23798817421)) (node (lf 14914706983) (lf 17482447125582) (lf 14914706983) (lf 14914706983)) (node (lf 60661447) (lf 6555859302240286) (lf 60661447) (lf 60661447)) (node (lf 30722629) (lf 7473269960645704) (lf 30722629) (lf 30722629))) (node (node (lf 40185481) (lf 215971) (lf 8599302751428646) (lf 40185481)) (node (lf 7932765715) (lf 6768200607888400) (lf 7932765715) (lf 7932765715)) (node (lf 6020685853485732934) (lf 6767241756432424) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17486886575278) (lf 6203737748031496) (lf 17486886575278) (lf 17486886575278)))) (node (node (node (lf 39654023) (lf 128220) (lf 8597100238495756) (lf 39654023)) (node (lf 8034429471640226) (lf 11840967951902) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 5660817894048293930) (lf 7049401782529048) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 36375) (lf 6556686083450926) (lf 36375) (lf 36375))) (node (node (lf 73231) (lf 220445) (lf 8174888844025876) (lf 73231)) (node (lf 31590276779) (lf 14594748753972) (lf 31590276779) (lf 31590276779)) (node (lf 34275684015) (lf 12392873352220) (lf 34275684015) (lf 34275684015)) (node (lf 113357) (lf 7261199237939254) (lf 113357) (lf 113357))) (node (node (lf 47000211) (lf 211273) (lf 6696735035905060) (lf 47000211)) (node (lf 23533014671) (lf 11839088900112) (lf 23533014671) (lf 23533014671)) (node (lf 28104298121) (lf 6767377853209630) (lf 28104298121) (lf 28104298121)) (node (lf 64869095) (lf 14519711049742) (lf 64869095) (lf 64869095))) (node (node (lf 41760395) (lf 11222518873104) (lf 14316496527402) (lf 41760395)) (node (lf 7126927893) (lf 7895887229528080) (lf 7126927893) (lf 7126927893)) (node (lf 8389164117101710) (lf 8949222598010920) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 55857) (lf 8174474916549640) (lf 55857) (lf 55857))))) (node (node (node (node (lf 4650039322884967428) (lf 64349877) (lf 15961200578568) (lf 4650039322884967428)) (node (lf 21650812559) (lf 13421544225816) (lf 16791205107760) (lf 21650812559)) (node (lf 8470160935) (lf 7047752515075096) (lf 8470160935) (lf 8470160935)) (node (lf 28105874121) (lf 7048854711065644) (lf 28105874121) (lf 28105874121))) (node (node (lf 27017945737) (lf 199555) (lf 11703823127566) (lf 27017945737)) (node (lf 6587436553) (lf 13425306530856) (lf 6587436553) (lf 6587436553)) (node (lf 8202770973) (lf 7262019845134360) (lf 8202770973) (lf 8202770973)) (node (lf 23368217) (lf 7472304398303278) (lf 23368217) (lf 23368217))) (node (node (lf 7259959083474566) (lf 216361) (lf 13078754262052) (lf 7259959083474566)) (node (lf 8200149517) (lf 14182433463354) (lf 8200149517) (lf 8200149517)) (node (lf 36419) (lf 13768878748700) (lf 36419) (lf 36419)) (node (lf 54885) (lf 8950599403475002) (lf 54885) (lf 54885))) (node (node (lf 14592728181394) (lf 221525) (lf 13078740630564) (lf 14592728181394)) (node (lf 12869137) (lf 6766963657297936) (lf 12869137) (lf 12869137)) (node (lf 54368971) (lf 7893827524258846) (lf 54368971) (lf 54368971)) (node (lf 29152811) (lf 58513468) (lf 29152811) (lf 29152811)))) (node (node (node (lf 68101) (lf 126647) (lf 11703822603276) (lf 68101)) (node (lf 30249665177) (lf 14594741413912) (lf 31972710460) (lf 30249665177)) (node (lf 8668436843023510) (lf 6415395885439000) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 42563) (lf 7049404466883628) (lf 42563) (lf 42563))) (node (node (lf 44898955) (lf 203021) (lf 19087259662) (lf 44898955)) (node (lf 44387977) (lf 15419380383788) (lf 44387977) (lf 44387977)) (node (lf 8740691487) (lf 13215362726940) (lf 8740691487) (lf 8740691487)) (node (lf 63051) (lf 6768205439726644) (lf 63051) (lf 63051))) (node (node (lf 19499129481) (lf 202035) (lf 16790411339818) (lf 19499129481)) (node (lf 89647) (lf 17480559688768) (lf 89647) (lf 89647)) (node (lf 7473132551373956) (lf 15420568410140) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 120515) (lf 7473131447949376) (lf 120515) (lf 120515))) (node (node (lf 48049799) (lf 207203) (lf 12254362756134) (lf 48049799)) (node (lf 25950510737) (lf 7471063421180944) (lf 25950510737) (lf 25950510737)) (node (lf 27567950477) (lf 8950595645378590) (lf 27567950477) (lf 27567950477)) (node (lf 29138479) (lf 6695219449309192) (lf 29138479) (lf 29138479)))) (node (node (node (lf 43326085) (lf 32298555) (lf 6204150601765900) (lf 43326085)) (node (lf 7125357093) (lf 25812566044) (lf 7125357093) (lf 7125357093)) (node (lf 86681) (lf 8948808133663768) (lf 86681) (lf 86681)) (node (lf 8600134121530564) (lf 8950047768608812) (lf 8600134121530564) (lf 8600134121530564))) (node (node (lf 4830535838627795972) (lf 206101) (lf 6696320571557908) (lf 4830535838627795972)) (node (lf 14376787499) (lf 17478143769646) (lf 14376787499) (lf 14376787499)) (node (lf 34276212411) (lf 17477328719900) (lf 34276212411) (lf 34276212411)) (node (lf 113245) (lf 7895479744502836) (lf 113245) (lf 113245))) (node (node (lf 28093784713) (lf 211265) (lf 16383194750032) (lf 28093784713)) (node (lf 5444222897855679502) (lf 17484863044704) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 102985) (lf 6133921711937566) (lf 102985) (lf 102985)) (node (lf 61196997) (lf 8952250549977160) (lf 61196997) (lf 61196997))) (node (node (lf 56963733) (lf 210303) (lf 6697148158074922) (lf 56963733)) (node (lf 5516420955041973266) (lf 8949631693648912) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 6020685853350202382) (lf 7893141671663656) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 56941) (lf 8174062599686152) (lf 56941) (lf 56941)))) (node (node (node (lf 52240007) (lf 33355327) (lf 13487825778700) (lf 52240007)) (node (lf 7394316839) (lf 13423693290526) (lf 7394316839) (lf 7394316839)) (node (lf 25684698795) (lf 8949357889481752) (lf 25684698795) (lf 25684698795)) (node (lf 126681) (lf 7260373530470446) (lf 126681) (lf 126681))) (node (node (lf 10611334667) (lf 217375) (lf 6697282644239380) (lf 10611334667)) (node (lf 8245948021818506) (lf 17480966798388) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8950050334534830) (lf 14179586563100) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 48671) (lf 7895067696074806) (lf 48671) (lf 48671))) (node (node (lf 7120103955) (lf 221513) (lf 8385584908751908) (lf 7120103955)) (node (lf 32123999887) (lf 12801165244432) (lf 32123999887) (lf 32123999887)) (node (lf 28104297097) (lf 7893277768440862) (lf 28104297097) (lf 28104297097)) (node (lf 62770887) (lf 14523739169812) (lf 62770887) (lf 62770887))) (node (node (lf 8194894349) (lf 12388850755600) (lf 7330605104653360) (lf 8194894349)) (node (lf 15719492133) (lf 11565283686424) (lf 15719492133) (lf 15719492133)) (node (lf 21274189) (lf 6768203829113896) (lf 21274189) (lf 21274189)) (node (lf 41521) (lf 7330462296989704) (lf 41521) (lf 41521))))) (node (node (node (node (lf 83589) (lf 64342741) (lf 11015017211916) (lf 83589)) (node (lf 7824008820896918) (lf 13424497027096) (lf 16791473518642) (lf 7824008820896918)) (node (lf 10915272581735446) (lf 7892177451498520) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 28105872017) (lf 7893279647489068) (lf 28105872017) (lf 28105872017))) (node (node (lf 7047339141565572) (lf 206083) (lf 6203875992292366) (lf 7047339141565572)) (node (lf 14105727525) (lf 17477338463272) (lf 14105727525) (lf 14105727525)) (node (lf 8201198109) (lf 7473263518194712) (lf 8201198109) (lf 8201198109)) (node (lf 56994457) (lf 7473129032030254) (lf 56994457) (lf 56994457))) (node (node (lf 6581132813) (lf 203051) (lf 12116950016038) (lf 6581132813)) (node (lf 14645746213) (lf 17479744648227) (lf 14645746213) (lf 14645746213)) (node (lf 100933) (lf 15418152481820) (lf 100933) (lf 100933)) (node (lf 58915) (lf 7473268081597498) (lf 58915) (lf 58915))) (node (node (lf 77335) (lf 221527) (lf 8389845516341284) (lf 77335)) (node (lf 17064493) (lf 6345026066995216) (lf 17064493) (lf 17064493)) (node (lf 8247326714725514) (lf 7190414955148318) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62772907) (lf 5990982246471688) (lf 62772907) (lf 62772907)))) (node (node (node (lf 18092549) (lf 64868023) (lf 5992632050796556) (lf 18092549)) (node (lf 15418974878872) (lf 17480959458328) (lf 16380765722686) (lf 15418974878872)) (node (lf 50687657) (lf 7189452077160472) (lf 50687657) (lf 50687657)) (node (lf 124627) (lf 7893829403307052) (lf 124627) (lf 124627))) (node (node (lf 53288587) (lf 203023) (lf 11703824700436) (lf 53288587)) (node (lf 23800924809) (lf 13424502794286) (lf 23800924809) (lf 23800924809)) (node (lf 8471211551) (lf 14589757504540) (lf 8471211551) (lf 8471211551)) (node (lf 114397) (lf 7050092735397940) (lf 114397) (lf 114397))) (node (node (lf 23794622089) (lf 212277) (lf 16378899782704) (lf 23794622089)) (node (lf 14911036943) (lf 17481641819208) (lf 14911036943) (lf 14911036943)) (node (lf 101959) (lf 17482429013020) (lf 101959) (lf 101959)) (node (lf 8530729332999330) (lf 7895481355115584) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 9857674860046344) (lf 203117) (lf 13078997006374) (lf 9857674860046344)) (node (lf 6767586187497616) (lf 7471475738044432) (lf 6767586187497616) (lf 6767586187497616)) (node (lf 7754883078391948) (lf 7473264323501086) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 32139746991) (lf 8384069322156040) (lf 32139746991) (lf 32139746991)))) (node (node (node (lf 51726981) (lf 128699) (lf 7330050516997132) (lf 51726981)) (node (lf 5263726380768838660) (lf 27431573532) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8471737899) (lf 7049264343574552) (lf 8471737899) (lf 8471737899)) (node (lf 8600133718083732) (lf 7473128763594796) (lf 8600133718083732) (lf 8600133718083732))) (node (node (lf 27560059533) (lf 217369) (lf 7329776712829972) (lf 27560059533)) (node (lf 5372024290913567754) (lf 13425309676596) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 34276212399) (lf 12804923349020) (lf 34276212399) (lf 34276212399)) (node (lf 24422989) (lf 8952247865622580) (lf 24422989) (lf 24422989))) (node (node (lf 7329364009621640) (lf 222127) (lf 11429460593700) (lf 7329364009621640)) (node (lf 32124526251) (lf 6343651677450256) (lf 32124526251) (lf 32124526251)) (node (lf 14114132489) (lf 6767240414255134) (lf 14114132489) (lf 14114132489)) (node (lf 60132005) (lf 8951426453121100) (lf 60132005) (lf 60132005))) (node (node (lf 56963721) (lf 217471) (lf 12254912209962) (lf 56963721)) (node (lf 8527424343074466) (lf 7472300371771408) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 32132931215) (lf 6767379195386920) (lf 32132931215) (lf 32132931215)) (node (lf 29151825) (lf 11425702497288) (lf 29151825) (lf 29151825)))) (node (node (node (lf 3359904263) (lf 34291445439) (lf 16374054811660) (lf 3359904263)) (node (lf 5299825683971458054) (lf 13425303909406) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 25145726619) (lf 7471889128649752) (lf 25145726619) (lf 25145726619)) (node (lf 108183) (lf 6767929756511278) (lf 108183) (lf 108183))) (node (node (lf 4866635141830415366) (lf 199973) (lf 19892566036) (lf 4866635141830415366)) (node (lf 8200149547) (lf 13426115510326) (lf 8200149547) (lf 8200149547)) (node (lf 8949980942916766) (lf 12531118139420) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 114335) (lf 7895480012938294) (lf 114335) (lf 114335))) (node (node (lf 11416121877) (lf 216397) (lf 8174890991509540) (lf 11416121877)) (node (lf 32128196239) (lf 14587878455312) (lf 32128196239) (lf 32128196239)) (node (lf 29180138121) (lf 6767790170073118) (lf 29180138121) (lf 29180138121)) (node (lf 119401) (lf 28362962980) (lf 119401) (lf 119401))) (node (node (lf 9998691925767188) (lf 12803737941008) (lf 15966568216624) (lf 9998691925767188)) (node (lf 47539877) (lf 12527360030744) (lf 47539877) (lf 47539877)) (node (lf 10892382737) (lf 7050091124785192) (lf 10892382737) (lf 10892382737)) (node (lf 64349875) (lf 7330599735944200) (lf 64349875) (lf 64349875))))) (node (node (node (node (lf 83591) (lf 64342709) (lf 10189288777740) (lf 83591)) (node (lf 21650813585) (lf 13214557423128) (lf 16380765699132) (lf 21650813585)) (node (lf 48064151) (lf 6344752262828056) (lf 48064151) (lf 48064151)) (node (lf 30253882001) (lf 6767792049121324) (lf 30253882001) (lf 30253882001))) (node (node (lf 7048439728771716) (lf 222127) (lf 6204150870201358) (lf 7048439728771716)) (node (lf 10421727417092104) (lf 12530072972332) (lf 10421727417092104) (lf 10421727417092104)) (node (lf 97855) (lf 8951419473799192) (lf 97855) (lf 97855)) (node (lf 111305) (lf 8951422426589230) (lf 111305) (lf 111305))) (node (node (lf 10884489743) (lf 219439) (lf 14315973287974) (lf 10884489743)) (node (lf 23801976461) (lf 13770118172736) (lf 23801976461) (lf 23801976461)) (node (lf 5840189336398889988) (lf 14182002491420) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124645) (lf 8951424037201978) (lf 124645) (lf 124645))) (node (node (lf 14433815) (lf 207763) (lf 6274935152992294) (lf 14433815)) (node (lf 12866065) (lf 7259819748120592) (lf 12866065) (lf 12866065)) (node (lf 14651005453) (lf 8949633572697118) (lf 14651005453) (lf 14651005453)) (node (lf 28625485) (lf 11014210853896) (lf 28625485) (lf 28625485)))) (node (node (node (lf 9710085) (lf 64344793) (lf 6696319497816076) (lf 9710085)) (node (lf 20003) (lf 23128201244) (lf 16386402867304) (lf 20003)) (node (lf 93865) (lf 8948670694709272) (lf 93865) (lf 93865)) (node (lf 6128983214411523140) (lf 7471891813004332) (lf 6128983214411523140) (lf 6128983214411523140))) (node (node (lf 3896777221) (lf 215313) (lf 13078214245396) (lf 3896777221)) (node (lf 31317117577) (lf 13217536180270) (lf 31317117577) (lf 31317117577)) (node (lf 17062196767) (lf 11979749609500) (lf 17062196767) (lf 17062196767)) (node (lf 113307) (lf 7894517671821364) (lf 113307) (lf 113307))) (node (node (lf 28097979023) (lf 213303) (lf 16791485081650) (lf 28097979023)) (node (lf 8468059663) (lf 15420594372684) (lf 8468059663) (lf 8468059663)) (node (lf 5876288089845695494) (lf 6063278089326622) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 27576901) (lf 8952249476235328) (lf 27576901) (lf 27576901))) (node (node (lf 19253271209992) (lf 202101) (lf 6909215927991334) (lf 19253271209992)) (node (lf 13217941770384) (lf 6767925729979408) (lf 13217941770384) (lf 13217941770384)) (node (lf 15146256009356) (lf 8952244912832542) (lf 15146256009356) (lf 15146256009356)) (node (lf 34288279215) (lf 21510518792) (lf 34288279215) (lf 34288279215)))) (node (node (node (lf 18616839) (lf 65918651) (lf 12113434140684) (lf 18616839)) (node (lf 30781297317) (lf 30107549724) (lf 30781297317) (lf 30781297317)) (node (lf 8471209515) (lf 7893689279997976) (lf 8471209515) (lf 8471209515)) (node (lf 45591) (lf 7895890987624492) (lf 45591) (lf 45591))) (node (node (lf 7189451020506244) (lf 212253) (lf 12114507882516) (lf 7189451020506244)) (node (lf 31587130027) (lf 14042975213620) (lf 31587130027) (lf 31587130027)) (node (lf 25684696735) (lf 14179318126620) (lf 25684696735) (lf 25684696735)) (node (lf 59095757) (lf 7894105623393334) (lf 59095757) (lf 59095757))) (node (node (lf 13380115) (lf 204101) (lf 8385310030842916) (lf 13380115)) (node (lf 25682075279) (lf 7891764060893200) (lf 25682075279) (lf 25682075279)) (node (lf 5912387943877871624) (lf 7470927861274654) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27577895) (lf 8952251355283534) (lf 27577895) (lf 27577895))) (node (node (lf 7616019) (lf 13420736819216) (lf 22845356074) (lf 7616019)) (node (lf 92725) (lf 8950593766330384) (lf 92725) (lf 92725)) (node (lf 8389164252632262) (lf 6556685278144552) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29139505) (lf 11425715080200) (lf 29139505) (lf 29139505)))) (node (node (node (lf 9808650761) (lf 17557083503806) (lf 14312469995532) (lf 9808650761)) (node (lf 8104935923207842) (lf 14044987168798) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 17205419664538) (lf 7190826466705432) (lf 17205419664538) (lf 17205419664538)) (node (lf 102039) (lf 6768204634420270) (lf 102039) (lf 102039))) (node (node (lf 23529857679) (lf 208165) (lf 8177087867297812) (lf 23529857679)) (node (lf 6051088909) (lf 15417633194038) (lf 6051088909) (lf 6051088909)) (node (lf 17071665) (lf 15417347172380) (lf 17071665) (lf 17071665)) (node (lf 30257029793) (lf 8952248134058038) (lf 30257029793) (lf 30257029793))) (node (node (lf 4973805503337735172) (lf 216399) (lf 8597240898675748) (lf 4973805503337735172)) (node (lf 8386960926004366) (lf 6414432739015696) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 7614145052117128) (lf 7893690085304350) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 61197993) (lf 28366108720) (lf 61197993) (lf 61197993))) (node (node (lf 81439) (lf 13426105548816) (lf 8175854674803760) (lf 81439)) (node (lf 32930883237) (lf 14588952197144) (lf 32930883237) (lf 32930883237)) (node (lf 21273161) (lf 8950047231737896) (lf 21273161) (lf 21273161)) (node (lf 125557) (lf 16373517940744) (lf 125557) (lf 125557)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dbca061df40177ce88661fc9f667fc83de98184c27e6847a1fda01a3a487be01f84b247d937246691f24e29296457936e47a939248992029538f124d88b320058196089893a7f285aa19786728008a06195876d24ec93a27c878216f877d005ce5e38e84c27e6807e125847a004801605283067f28c7631e8f2e802a01629a8ec200a84ee20687b94d8cf121309f9a3a4a59d219c7f27d99ff20f7a6061309f9a11e87f68068e921ef807e12c91f64dc919a47b93964d8a54e125850e1618552219a00e7ed87ba3af802a01582ba0c18c7631ea00a9408e3a2998ef72a78ef5940cc7a8028c763af83de1309f9a11e8e9201f84b247c938a45791ee4e5936247a9392480a6020688b322978a9e94066071fda01a1ef87f297e9f65980c4c27e6847a050801205284ea7f2865e17865ff18f85dd97ecfe21309f9a11e8e9201f84b247d93724e0900597dca1a31e8a3d97cc6d297bcfba80565eb054a5d5922cf1e92265e7051822e06565e3489920216985a2389801213a65df1849ff1976d1f24e2929624c65d711e85ea16865d312ca5cf3a48e82972e01a971d08280365c33498d0596fd08a34165bb420a01996dc0e614165b33b98d05941c0aa94165af1ef848e1309f9a7fca5261f087de7fba01a20e8fee92165ab3fb87ad969c482480922613a801216a515b4e59159968cdce432659f3d1a011966d22e44aa531965cdca29a659342b8905963cf1e805511b446801d448d122007658b3fba019961c4267e046d711f865e13984ea20780c280086d67d165832868e8e31e8a4146dcd26329513f0de90d744f91b5431d0c635e90d595fc0de341657b2888a6995dceca3c36573403a56f4afa56b4dc9381959c0da140656313e84fe00d8e4a178655f3aa848a20284cd956c8b27fc65574e49201954c48a02b8eae13544c3130a54f8048fce7f7653f13a80c27d1512b44a920994ec3967e04bbb28980de2ee8ede2a6537b3c685a5131d2024e49245130c4c2131536b481939648a47ff150848a1a8936a1348e3638e87fd4dac022009850239285d94d5c6727f2865e1a3868a94e525b28880ae3ab8a61467ca2202b8eae299513344c919d2dfd3924894b73481939649647ff140803617647fb2df8d762dc44c3122864618ea0127fc9f3a7f284c21fea00a3ab87fe15a84d5458c03a2a283223508b091ffc7fa8028eae8049ff21919f3a18e9fca1308f1a17987be2019f661ff87ee7fb511f4cf91611ffc0720f78a22052848222c82be16b9226447915646481a20c18b3231d8a691fec6467ce863a7f2814a8048f1a1209ff21798e862d093561fe9fee22c85ae489911e4da8f451fec07a28687fa1ff9f6680683de31e81a2290915e4aed38a4ae53571919f3a01ea0122d08e862869ff218e9fca130814a3c68482179848a15a84d638f8eaa8068f464da936e447912a48992ba16b8a4222988b231e9fee94f9f65130c14a3c68482179848a00a805e02b84c2029a00a7d98a1a3a18b420f781a2455915e447912a48992ba16b8a4222988b231e9fee80692573fb87b5131c56a122a54a802937a009805e02780a67ce9f6613184ce1ef87ee2029fee8069ff212182be3f98c7a0f78306464911e495879e22988b222a9fca80086a617444c70299f660279f3a017802a0098a1a1228e3a38f8e723a88eaa131a00e804a01a2d08c7a29092b24ae911e44a92024d5936e9539fca3c6860e3d1654f176865e1ab86aa1a8a0167d19fb63c58eba030847e38c84f23f9881a1ec9fed4dec56a952a00a12284ca13487be20187ee2028e3a39c9f667fba01a7fc82be31e84863f9900e4de911e495879e22988b222a9fca80086a6175654b12280ae3ab84d1951d38a47c65433a2807e12c653f0b387b594edf46805816a94dcf2e176653312080c219d84e994bd17694ad3a2474421f33591da4e39329086c21a00d821d949df9a7fc87da7d9652302e8ebe13a43773338375947d3764b65f9f14885127e7651b3788d3638365173788c222c78bc1934cde69346513057863e06d4ae31b4a50d2b1cae22b18d05943cf2e3e2650b3cc85d942fe4fe3e050bb42f90ba39b4b0f0f380592c0cb0e3368b01941ca223268ea629a650339e8ef593fcf2a3c98d9993ed34693dd39a4c35d9f79b892676764f336c8c820faa4ef4c4a4eb4e391c1939d1be4e69345938cdea34190ee366513b44e9301937c45e6574c1f3798a822c78c1e2f064db42ba4d716d8901934ca822f264cf2a08de230a8bc1932d0b643f64c73788c3636f8e05930d0ae4344f933cb85e13e3cf923928f8d92fc37a92ed1d24e891a192dd06a27964b347893524ec48fb0f0891a23448f723e8d9623d64af0d383ca10e64ab1d08c0e0618251929cdde0ee8fa1928c3d210b649f250a49b1e2882d925c33a0bc8375924c78a24287e93e8c9569234d4b3eb8fa29154cb33168cb23528c85923c33e10141630568162366648b120868222b85a5921c2ce1ec648311e84a9) (ReplayFast.packedGroup 6 0x368509169cf1e16949338059f46219cf1e1a1815216a48431ad8ed6156a5651fcc0c219d847a1fc84ea3868e26129a61216b47f311e920248193924e591ea48a84a638785ad1e9d02a174d0a243245af054867616a45a719e8ec296941a711d8dbe06e414336e8ca5017c0e6140401705aa609001e54e9679ff2001883a7ed883680080161e8881a95384961309f9a01785d20509fca130a5267d99ff22299f9a11e81a647a91f24e4938a4809296169935670586ae46645a718f9f3a0f7893513bc4c29739f99069c4c27e69f6601fa52611ea5d1050c4c27e69f6601fa5267fc847a17e81424e491ea97441a337290c9050d2024898939017dff2001883a7ed883680080161e987a2206a54e12584c27e6847a8048e8a18b85a647a91f24e4938a48092264db805e24e9f3a7f288f20509356068a00a1fe8b4270886ae8058f163d141a316b8865050c4c27e6849600580061e8883e20d87a620e9fb680485a647a9392480805e7ce807611e881a7fc862e489a00224e9fca47e933e4b08e8a2109ec67b285c21fc868a7d181a231d81428028a2202a8c9295f8059068c4c27e6847a001881a7fc862e16991ea4e4922620e9fb620da002480893a7f2801616d85c2125a54e1e887a60179f3a47c938a4579f820688b322d0a00a28880aa29a8a5e0168e9e45841a31309f9a01d847a06881a6004822624c84ee143877d24ccebe80385861df47f31309f9a11e80062069ff2804862e16991ea4e4922620e9fb620da002480893a7f2801623c87a21e9805e7ce807647e933e4b091f24e2915e4db8e8a1fc9f82219a00a2d081a20048f46238ce2613c486702a83251fcc4c27e680768048e8a31d814280285af3268c9643445a71309f9a00180161e987a216980760179f39169dff21309f9a18b8e8a11e84b296b87de97241432868b42290405f026a53a0c540071309f9a804800618b9ff1001dff21309f9a0019f3a01d8866983a01a3a48016229849611ea58a12c91f247d938a4dc92964e089360f79f827d98c761fca4863f8900d001e0121309f9a219a60e8068e9200588a6953849611e805e18f9ff27f2a58a3c6800612c91ea47c93924e292264db937a16b8f46197a5fa05081522cca0027d1826606e8022961820d001e012953805e18f9fca3c68866983a01a7fca58a1309f9a3a48016229849611e800601f85ae7d9922e1fca4864e28fe24df405f219a60e12584c27e685a6017808601fa00a7d98a221fca48638f8ff64348dce96545a7219a60e80684961309f9a7b19eca16988e21ef87e61ec9f663fd809a0c983160e78dca36681623278b5e07148e31309f9a219a60e8068e9200588a611e84b247c938a4a588e27f288de7fca00227e8931238d1ea4e4922680484c27e68016229a54e125847a3c6937a16b865e97e81528009f4628182661de45a780484c27e68866983a01a3a48016229a54e125847a23b88e27fc9fca800a58a3c6a5fa12c85a6984cb7e47a660f12587f63fb87b197ec67e19ca5fa7d180da7ed660b1aa85d97e0c3de7d99f821fc83960c766070e58465962c4961309f9a1ef87de96287b14dfd37e401660395591e996bc4c27e68e8211e84b212aa5ae9804867219a0120b384c29499ff27d9802a0118016229a54e7e6847a3a2a54247c938a4db929624d83de7e09f3a0a3a51206e9fca2cc82b9980c51a7ed65fb19786727ed855213e648b1548505005c4c27e68016125a48a1eb8fee80687aa0b39f661f9886697e648b20e9fb620da002206886600584961309f9a7fca5fe806925601182ce7d9a52601fa5c61309f9a11e8e823af851a12ca48a4e491e997fcffe43165e36f09bbe2449981967ca127e0653f0b3a5030268315922c4c27e6847a4809226139893a197868e7f28f92805536317e9ff1219dff213085d27e640171309f9a7fc8016174c62e80440171309f9a1fda01a3a487f27d9807e7fc87be953849611e84b247a93924809226981801621987ba206883620ea0027ed893a7f2863e057a5fe17493563cb919b1aaa0167d18ec203084f124ec67222b85a61688e2600484f1219c4c27e6847a3a487be01f84b247c938a4db804600a9f820a3a51206e9fca2cca0120aecf1a3d1401798184c27e6847a1fda01a3a487be1fc9f6601f84b247d937246691f24e2936e47a93924899ff21259ec67b29f3a0f7886624e9fb6005851a803886a1ee802a01582ba0b4830631d8c7a80293623a78a662b18ece39b536338e93622cc8a6924ee54e125883a1ee803a13e86ba1ac86a2805a0029229fc9005df3a21987f27d99ff20f7a6061309f9a11e87f68068e921ef807e12c91f24e2915e47a9392480a54e125801624ea5023b0a0161ab85e2011886a1ee650312584c27e6847a94085e2011816a1ee9f4620680c213b65031309f9a11e865e1aaa53d24edf3a48992027fc84c27e6847a7f2814a065822624e85aa9788e2622ba5328009f4628186be1df493b7f2865e19ca002)) (q (ReplayFast.packedGroup 6 0x4158dea466937e69f519b65e92463249ba23889b8a466924a0f18dde48a8ffe4a59b9e34291f23255b970bb8c973168c95466c91a4665b930f18dde24f89a66e1a48e1e291e223e93524a4522b3249ba237a922a3869b9d48ad22a24f8c926e8937b415937337a937948acc926e8922a69f9b926e3902a6e093728a0892665e53736e0951627489c66e19b8a1e2890a4dc5b933249ba25c5d0564e0cdea4dfc9b24ded0a243e537396aa27148acc926e8922a6e38e226e2905637a9516405902a4289b8243e89a66e187ae1e2997a246a2711e8c7a223f522b491922a0ee997948ad19a342922a3168ffe65e89260be8c95458d3a24d04ee74748405324d97a4928ee660d91626e283c23ff902640a9b9a6e08c5a0be8d12321891a324524b36c92453b9d97a4589b8a351902a6e0891a2269b8e4099b9a3b9911269f9b9e37b844624c522737892490f3c3ce07d8429458d19a65e92266e3916269f90266e689263b94f473448c5a3d153633c58c854d6d3524aa52c33168d120cc82f20dc91a246993a24e691d24c384063558c85489d97a4b0910a48953572229b814c4d3a24e752970ee8db2316846247c92954b0d16269f83ba4099b9a36c8c5a3768ffe40a9b820be910a6e784624a5c45e5c598363448332321930e4c4939a4e391d646991c2100837a498c22a0fa516349891626e384524429b9d458d26237b90266e68ffe4449b9e65e902a3709b822499161498cdee54590ae405902a3869b9e497899a4449b8d497c3d237ba4a223f834e0d687b1493c9b60d6a4a1492cd2a36e8e0d491d0266e6523326e81c948acda2489db9e483cde2386520b377894a0f18405480cabe47dd30e4e692d147cc2ee226983546cd38e4c4519b40a9b813b9c9663b951630be8db231691126e78d36381844611398365c58d12321930e4c4939a4e391a6470837e0fe80fa0619b9230d9b953f8d39a4e94f4732183723c5d30e4e691a53b9cdda36c8c5a3ff83ba40a9b820be83ee46f91c24e6938e47593121018cbe3214e2342d905637a899e43e4e1f4c3939a4754e1b34d8931325cc86324d3124e391c20fb4b7307582552d7d0164088e6d29ad2aa3e889ff4d491e127dd39a46f49333708e0d238d1d24e8929d1e6c3ba92986d70fb86a747493a246e45a70d0a4a113bcd1a37e44ab02184a9139c15e1b4a535130c10e480939245044a73cb8f85072d0b6017d06a43e401b1238ee696d400f123800e2158d063b9805d003c48e13f800b416a5b1001c4c27e6801a7f7a5de0069fde0028006003873e129400f001800e800801a7f79ff227d81ca97644c74d491b1128c15e06d40070019fee1308a6a7e6400b0069fde003a00227f81ca0069fde003a00219780067fb84c27e6800a7d184a27ed86ea97b44a320785121d1924e4e284a2324400b0069fde003a00219780067fb84c27e6847a0029fb62078512030874613184e1002c1ca0069fde19780067fb84c27e6800a1f4a01a13992464e4922697aa5f27f2400b072801a7f7865e0019fee1309f9a11e8fba80586d27f28152975922e48a938a4e591f2497924a139a01a3a48fe612c800a1e744e70069fde19784c27e6874614ba5c5072c00e80080061a99fed006c00e80080067fb86a60019fee13ba01a3f984c27e68e921f4865e11e9ec67b284e67f281ca7ed848e1ae86b6169a0167d1815216c922e4e2925e4d6879a1e7881a0068e323ad8eba922a00e03980e241ea5bd072c4e67f280067fb84ee8068fe61309f9a1f4800e800865e11e881e1e692624dc920e48c86d67d186c68058f1e3b081c91b5c15203088e216c44e70019fee13ba01a3f984c27e687d2003a002197847a1aa86a21ab9f467eda01620780c23b0879a2dc84f1128ce22386847a482925e13984a21e646a722a9ff1169c6a21aea58e7f244ef13b85a680586ba1b59fb5169ceba97144ef80485a613ba015169c00e800865e0019fee1309f9a11e86ae1ae86c67f29fb67d185a620780c248b912a13c45a711e88be180937913bcf9e80441cb13c801216c400f1309f9a0729fca4d8800d072c5a61309f9a1a986ca7f785127ed400f16984c27e6847a003938a48b81ca7f785127ed86e61b88931003c5a60019fee1309f9a47c935a13b8b5e1ac86c27eda0161468f1e3b0a00e96e847a1f48fe600384b12d7c4ee49791f216984c27e69fde14ba00e0019fee1309f9a11e908280687d23f984b2002a55a1e745a70019fee1309f9a11e85a67ed86b21b286e61b89fde7f2a0167d185ea219922e4e291f22d74c9311e91f248284aa00084e11b5cebe97145a77fc86d67f280067fb84c27e687c217e86d67f284c27e684a61fc91ea7d193921bb85a6805400f0038e311b5c0067fb84c27e686a61b69fde8058ec21b592024e491ea97780067fb84c27e68b5f1298a6b1f09ff1129c4c27e6847a97384a524dced624d41cb1b0a58e1309f9a11e865e1af85aa0549f45070c1c200981c924ecd3e3414937) (ReplayFast.packedGroup 6 0x35181ca3249c9e4429c9a3788dc23868e0698b845a6ab973a1e0873e97c9c8a03f8ef22209c76727a62e6ab897e3788e1a116973a3518dc23818bd20f089e27169fda98583924749b924e89c96343a5dd3f8cfe24a366a342589728055fdf37b8a8230b9fdd9a7c70e9a6c4de88b669728c8abd329cd2e329405f37b89d20174c833168c819a4c1860fc668f3479ec99a2cdb29a1c2ee3d141cb072a683370a67f42b90cd99ec9f64a866771b0877199cd2d64e3917d99bd8663788e0e38184662f48c4230c9c8a724810299aca722ae666340990c197ccbd2377a4c630a9c8e7248f560758b12987a5b22e565df4b391762ae82560968a6e29c81ce0619c929459c8d96cd2f245d4cc736da5b1072c1ca42b8cc697ca5de61e833299891d24e891a29228d12999dcbe068d02606866630ee8dde929840671b89668249cc5922e48a0dc9cbe997c2da996cd2a6e465f30728cc6324a5de97c8926996888271b665b0ee8dde3e8895647493a24a7873a2804c9736c8c95977d116331659f0be8c956acc2fa0fb5283377a6169239c9e24fa60948ccc063048bf27239c8a3079c91331dc9a0728c923319c3e9918dca7258d0a2249ab26194cc77268daa072954e0ee8dde42b8c929779c9e37a9056982923243d893e2709c5a706833e92384de47491da4e8938e46891ba4c293424a088322098cba331a61a46d8dfa9679866351908e1dc8eca3f784fe8d6661b1f587ca0fb4df73428df6725a61a068512f007933e44b4ca74108ca5994c3320dc664b03d8379718d7320619c61985cdde262a48d824cdea48c5abb05d83e96adcdde260a48d6accdca7258c5a3739c8e36a83ba37783320bb91b646991aa4e6938e46f930e4d283ea3208b3a13b41cb42b8c929858de237081ca6ab94d23868d369918e066a889266ac96fa1cd87824439ac6415a60a43d893e27089ba3d28a026a79aa64a784de4e8923a1a781da6ae8c223dc9ab607084fe061a09198ec9f645e5ab32f4845a30c8c426029aba6ac82ea29c81023478ef20da8aba94791ad4c6d3524c651874ab9185072cdc29918de234d8e062f48e1a113844698e8c9299289b696e81ca073a6521cd910e61f9c5603d82ea095a6570da9fc3492917d7e8e0227e8851a7f066534439745993d1a24bcd3a24bc664b370a6463788e1a11188a1991d0ae990d02a432663f3b28f811e8d0ae1e8663b3788e1a1119866324844e5ce80f637090ae98dd362432437f46a81ce4e3917e095436b0df8cbe0da53633ff902a4099c3e72582ea3168db234493620df6633261a5d198bcdc294ecde2111a53998acd6635483ed989d24a4a95b933199b91988ccbe32e8831291cc66291661f0618be2094661b36a8dd24099c963168d0a967a4fa37e659f3ff90269679c95985e5fa3279ac2984d1166ab4c9f42b89c69824a4f2938c9d982cdea41590f946dc3720de82da0ba82ee0409c3e7259c8a3198dca41091b597ee5fa727911673165fb443a5dd6e4d0266e465f32249c5197bc1fe11d65eb344a489329cc663728ca5977d10a72665db37390cd490d2ae49065d70e5a1a5974c4de20c65cf0bb83ed972cc6632965c76e6837196fc36e36d818693ad1aa93a83e996ecdee0d683d210e65b70f0891a0ba83ed96cc1860fa65af36c82ee96ac3323d1537341a937104dc0d604d65a735e8d7e23f659f0be8c85493cdee4936597378a539963cbae08641130468112016658b37a90a241a89a643e658720b88d295fd27e956d39a4a3654f3168a3231f527b4e8927994ecd3a38353234e893223356537418906639b53af4eb92ff4dd92fd949c0fa0de64bb41081a1922c2ee0dc601b378893133cc9b237b90b633c90f9805c78a23e601337b89c69284ca70c48ca5803c202307600b3b58f0d7fbc0fa0db5ba33a884cd6e7cdee6e74cf333c8d026e7c99a9285b933728ca5050cc6605051e74ab91e56e2cdbe30f8e096e1ce3a3c3597b36590c9324cc9265e5b83476882e69fd38e4a058370dc95174d2924b4e391a9324d83621d9b862229b824929ba232495166e49b9e3788e1a1148dc22829a7e432898a42b90a66e287ae1e2891a9085b93492910a6e85b8f416905239b58376e3924a4439ba14e0ccd646893a24c853570ce896e800524b4929b8e3889b8a21d9b862229b822269836415997a7fb93564e09a7e377896e4df93723549b913b9cdd20f18dfa4d093a20cc89763b9516345891d1800cd1a37483c64a584057fccc6e42c8ff94d5d24a6e38e226e2891a4d55fef4929b8e222889a6e082ea60d5fdf0808bc17f2cc663718ca57edcc663294a472918c9d7e6cc66327524b32492497e0c33234483717d1c2ce1ea5f3b0f089120fb5ecb0dc9ec70fb9b9b27d91a54dfc3ba0cc86d6101529792e837104fc332482413b04e802204f524b4459b9e491d0a248acdc2432519b3da8f7639b4c933249ba24669b9e47cd0a240ccdc2433501b406903239b519b46691166e3519b3249ba2))) (q (q (ReplayFast.packedGroup 6 0x4e8928948ed3a248e529b4a693654b1d29a4b151734cf9171453d33e453511b4e49119459d3924594e334d78e3135ad33a35a52e34cc8d694b2d33635a4cd74cb8cd5463d32a335518b4c98cd52c6d2e22c64a7f4b28a7d0b0d18a0b0513746382c1007d1360075127449801d97cc33e101cdde10165df3468dfb3748df920fc7f63fb82d220f87b1291cd263718a453e8cdde3e84a4f3728a4d6e2cde26e2493735089357d1c4967d1493337a8931960c08296048671208865005c4920056567123a565139c492139525712592552b8cee22b8650b124a509932cdea9324f931248f91136c48a13644d712284d5296ca222964a672888a653fecc6e3fe42d731c82d5133c48a13344d312284d1132c48a13245071238505142c48e1424e133788e11383cde23834e0b3788e09381cde23814503123850113fc48e13f44fb12384f932bcc6632b4ca33198ca132acc6632a4b2f28a8b2d297ca222974a632888a612f0cde62f04e173788e152a6ca262a645e312485e1175c49217545df12485dd176c4921764bc73798bc52efcde62ef4bcb3798bc92f3cde62f3510737a910543dcdea43d50ff37a90fd1edc4961ed47bb12587b91ecc4961ec47ab12587a91ebc4961eb6487125a48510dcdee10d442b37b8429928cdee928442f37b842d10ccdee10c50fb37a90f9440cdea44065bb26da5b97fcd0627fc484312388411ffc63a1ff64c734ca4c592bcdee92b648f0d689ca10ecdee10e530f4c383718d3ca8634160c71008d622e460032a08c2e2c25fe700e83217f6c33a13bcd1a374837a54584ed7f5c3328005f330f380597bfc08a04a503b0a78139293cc6640e8a4d71ed0a20175b933798a82341573795691d50f3cdee0f34ad32b48d054d6c33a3d1530f0ce9c594c0d30e4e691a60da51d33a88f0d46ad1f62ac41f707d81fa01650330d0a0112dadec60da4a6b2c78dbe3088b69169cde211185a5072cc9207283924749b9229a8d2a34d8d3e4c04a6b29a90a240c91a946fcc3e11951ab324839229a91d2428a60a24f81ca6e4873a37a91aa2448a024a8939a46f987a4e7a66546ad862720935a3708e0671e8a024a9938e46a973571ec926432902a70e5ba33778332101539f36c82ee7ce51d33518a6a4288dea0e481ca324905698290f6474891299d873a8989efe22088920e8838a7f58d06006a34214985168fba2e248cc48a6e851d3428911640c9c8129ac3920728c9229a91d234a8d3634f92324c051d30e48a6a32481ca7cc8912445910e61f9cc61ce8de2370a01a38191d2280894a2509ac671c844e0d6905e1e0974603d9efe7f58d062b38139474cdc23788e06806929e4a993a24e391d246a9c7a715886a71ca4a66b1844e5d180f6386939e0da5c7b4a9938e46a92a24e691be0baa5b60da8db603d9cb230f97455cdc36a03d81025cd8c4271e4a6b0e481ca6e49f3224483c23249fda731873a98b9ac6377894a2208a0229a9c717f6d10e0e45f334439c857c0d0aa4298e6d4e7c2da4e75b9344583914b5d38e4b553037299c8272f91b661e523348c93016e1d5160da52334449231553c882276539f6e49cc14d6c2da0bb9b9271f51e3478935a28053034449c854b6df3a4a3e67a280523f0179ac1473d2ae473523361f9caa73091b70408e1b36c82ee0da9b9a7ce4df74a78a0124dc34210f811e0ec4393324839261989367268de23708d363818bd237da4c63108c2a72381c25ce87827248db60618b1203d873e0969f3245e8af24e6a0c64ba8fc22d44df724d9c9a37083926198c92722810237d90a298d4df73249c8a3bc8392619810224d9c9a34d8dc23788e060729c767278df636c8db67259c8e4098c3e308973a1e0813a724873e3d590c27f990aa98f9fe137dd8660408de23868d3637d9c5a21a9c3e96d82ea470924a0da4df74258dda3bc98660408d1e3708de23818bd20f08972413833a46d91a246a91ae4e8938e4dd93324e7917e4b690ea99b8aba2af8fba3d5844e3309c925ce8d6a308825a2cd9c8d24dcc920729c760e4910a72790a2982986637c83c224d9c8a37d9c5a01789ce21a846e706877270f8712246a26137dcd1a36a8dd20ce91b646891aa4e8938e474934a4a084ee6ab8c062fc8c1a7239c92803973924dcd1a36a8dd20408c123bc84ee4d2938e4b591aa2ae8cce46d43930e490a224d903272649370e490a298281ca24d88826ab8daa37490a2982893e37a905643d9c760f09c5a276a48e1bb91d248c93a24d0889237e8df670f493736a8dd237a905643d8f4a24f8d465538c920d0805e2759c5a70687721c484de24d973a306928e6e19c92076869e48e923e4e893524d0930237e8cb62e65b8737a8ba63dc8d0613f9ef124dcc9270687121dc9c5a0d08d4671d954e10f893604783b22249f4670f891a1e2a3d924dcc927169c1a13787121dc954e7228c123bc928e24d8d063b78ba60068f8a6e1a35124dcd8a7c19ef224d84294a3df028d3801a3414393) (ReplayFast.packedGroup 6 0x2ef67330ee83ed9cbc6de943672b2c492e19c9c0a23a98a659c0c1d610266ff29c9aad4ddca724dd66fb4d890d19bcd16237e66eb428a29741590f53c1cf0639b623f3aba579888e29688f851a888534f4bf934d726dc9a32164df3209c9b93d934637e59b33338b91048d9b2072889e0485c9725b9c8f0f1a5f1722cd621005b872a08c4d380cf763da8b5d048ce024838121619c9f60fa573b36fa5192edccfa2f341239379c96372986666c81225ce9c9a30692824d29346346902634a9b867e68a2e9ba9c8e2919c8a03e8bb59bac1869bc66d3274842d937dc9a048973a306a4dd480ca3236b92023204bb74b5924a2ed66cb25f9ba19acc0a22985c930cc81d60db9c1b492a6d106fc15606f53979588c854dfcd3238353633638b794c3cb524bb91c5380d362723a6fa9b28e0237f8bd2048973a619a6fe66c81864df9c964e590267e68a2e9bc91a64bd930e32d8d1e7228c2a7248b127068b8d71dcf0a3c18a614dfc1225ce9362723a6ca66c818636da6fa37f98660bb937e47083ea0f090ce42b9c754dfd866344937d4d8d3627259c5b40990c54d8d8669b299b29aca6fa30d9c8a3089c9229c8dd634781225ce80fa3169362412905e716833a9ba53639b299b2619a6b29be8c367228c227248a7234781225ce80fa3808bd24c3936246b908e947a7019c8c0ca04b537707593759c7c9c69c5671b04b803a0c5671742d90f99c4d0fa43d893e3d2840e2e5a70f4bf91dd9c2c2f23d167077c08d999c0ceee2ae66ff04884659bee6ca9bdcdc29b766f336d89f64ba83ea3588b499bbcb2239b66eb4e0836d23cc8f236666e70f484399b8cabe47dd1f631f66d347692fa4dd66cb04884752edcd2a99690260b69f9a0db8a2e3338ab5297e4fe2ed8b2d0e4ca822f043770258a5d048e6e2723a6d20dd83922ff8bde7229c9234c81229b243530d783519b8e6d236f83762f4a6df34d8e059b6c3320ee84019b4dc9a0dda6d20e466d71a984019b4cc122fc9c8a724a6cf0488d3e9b2cf0a80066b30bb9c963719b8593cca323208b46727d2ee4c55c1b3d58f5e7279c1a60dc9d64de51ab36b8a3246a8c810dde6b260d8c3e7238c420dd8392619a4f234d9c8a3478e0e36e99b298d9c959b1c34e01666c328ca1819afe4f64638aa232066bb3a98a619adca722e666b30dd98369abcd3638566ab3588b919a9ce82920583760d9c990b5c34e0b5667b47d8ab598dcdb60bba63538cd12e38c666f41a90f9999cd32381663f3a78a6198ccf9a2e365633c5836d950c0ae3ab84d96e5d0a243d5aaf2c48b8d4a0cdaa977437766c98660dd9b9660d9c9a1138c426ab9c8a34783ba0e4887e4c39c5a468a52a4a0a6164289c9d60dd9b26e5986636a8d1a977934a4dfd24a4c3c392619887e4c3437761983767268d1a4df43774e683754dfd8660e4a4f266c8376619937e97798366e5c39261982ea6e5537f34a8daa4df9c996e1cd2a4e5c2da0ba93967ed437766c98667258d1236c82ee95883766e19c8e9508dfa726844e3109aae722833228c836e70fcf163205b870dda56266c986672582ee36c8c3e6e19c990dde56266c986672582ee36c8d120e4a6327239c3e0489c8a28c8c824c5931e94790d60dd8ab598ce63295899b26199c960bb8db26e1db86977656366c986672582ee36c8d1203aa5627239c3e9508dfa726844e3109aae722833298dca32320931e435a5e9950d86672583924d2924a21fa54170fd9b261982ee36c8d120e49c3e320930a4c7a4f694a91ce4d18dfa726844e6ab83ba0cc840610083ea07381760ac875a706898226389767169c9e8249c7570fca2e28c9c3e722656366c986672583929588c3e726a4f29256563958a6337268d36982cdbe381659f3d58b8d958e4de7256543716a5230cea5e9937d8660e4a4de93cc33a21f9c59937d9b2619a49736ca5de831d34a7e7d24a97a5c3f3c28b016e5c88e70f53a3449915d4e6cd2a4df43930e499b14e5d03670f53930238096328538f0d780d70358d054e2ca527e6537f36e8e050d4c3520165377375a0c54d9cdb2967535f377937d4d4cdb26e5533f316a4f14ced04e98c4ee73468ee54b0cdde4b05337344a49512ace9612a5333124a56116bc47e16b532f1479f9d4cac526948532711ea5414abc446937440b3778409138c47e138479f121879d13ac47e13a44f311f84f116ac48216a45a312085a116cc48216c4a3b2868a3928fca1a28f4a432868a4112cc47a12c4b933758b91321cc5a3214c7f3168c7d322cc5a32244133778411100cdde100440f377840d43acdda43a4b9f3758b9d2e6cdd62e64b8f3758b8d2e5cdd62e544af11e84ad488d2ae48851cb4d491c929fd38a29f51274e29125465d38a465514b4e29149448d39644852b74e592b547bd39647b52ef4dd92ed460d376460521f4dd921d463d38e463521b4e3921949cd38e49c52cb4e692c944dd39a44d52eb4e692e949bd39a49b52e34e892e10b0d3a20b0528b)) (q (ReplayFast.packedGroup 6 0x3664b2b2ca8059a06cd9210e681742b8d99890c666890681302680a232841f79fe81f62c3e7fa10d84320d58b0da03c156085680b38f87ada01c44a2668a15a00c3d210c67ff98084e9909c02a1ec6217885a4261f387c6886621785da2721f6a2159fec3ca0d3842d47fd1fe28e42d70f282d59fdc7ae3fd8fee43263db17aa3d99fcc34e6e767ef3428daa475a52a27da4f64d083ea3208b3a37e67eb986882d9f9cd0a36c8c0a37e934693d817f97f8c85007c17e00767e30ba8daa971e5c696d67df2eb8c4d9f6c08a06e67d72c48b959f4cfc287467cf93a9c959f2c5b623d50ff36390fd9f1c3d61ec67c30ce83326b966c73fd87b198cc3569b1659f2ff8b1229ca59d93ccbfe2c4a63293c650b36fa5099ddc18680b67730bb8d120ee92959d8ca7e4c266df30c8e119b5c7c287766bf0ce8332655668707f8435985cd323108e1596acdb20cea68595fc3ba6e8650b30f8e1193ac9fe4a1648b079a7ba104642785e87c285952970cf929697c586f29c986d49dcc8649d87e989fe546457622b35e90f980acce23835fe77f9a0c680aa39a18aa09d831c5ea1858612829602b17e85fe82f5fe7728a2e281c86068b05ca3728a06e187a2c97cfc5ea18686128ef5caf17e86028fc5ca317c85ee81e5c930089fe571ac0a6719ceaa1365c63368a5a9717c3324a59ba161dc0aa95e586f03e9c912bacdae3214acb2ba8aca3414ed33b48ece341586b3688c85480cbfe480580b0cc92955a9df02535ce9a43154cf5a994ce1f294d55d0c33a0dc56a78a496a689f573328c8c815becfee92156cf23fa50a23d56a71f0a229535c7de88554cf89c87d288653b3265a4d54c6c5c639b52774c69275498e1da31ea425463c33a3d4c78a25c904e9a8a57e20b4f4f80a9f3e090a121387c2ea0dc4d6b45899a90cac0f60da431f0ca802a0c74a7f94aa75d1e4df9e47640bf5b381221e480be61d8a7e21d9c6929fcdc21149abe0cc84625d08a7e7288d1e03e91f2730a4be9d74a7f0ee8d329318e0672b8c2a36d81869d89cb505ed0a243340bf04887925b3887602f40c70cc83ba34482ee36c9396321930a4c7a52a473926210040bf36c8c5a114846237080be61796a6602833e377a78e61f904e9d791d6476a4f6031986a343a6de4638a7261c8c2261b8a3297f8c7d053cd0e93c40c70ee8d329318e0661b8c2a061a76261c40bf3708db211484620bb8f5202f9aa65be833a3d18db20bb8f4e6aa94d65338d1203140bf34482ee3708db20ee833202f97323879c5e34d80fa29fa4ea0db40bf0cc83ba3768d120bb8db2316904e262a61647591da27f91e627da4f6492918e4ec83ea3218c820db8a1e3ffa6be02f90ca4248d6a43a814e2cd81793d4c4523d4a78e6b14f5334482ee3708db211883323d49c6271c8e1e4289c5e03e8ec64e55c630cc82ee36ca5223d191a23ffa52a9309c961749c853d4c2ee36c97463d190a23b14f4f0cea4c23ff8f45387c3320ee8d323818a7e30a83ea3879c653b1cffe4324e1f075a6d52c6c4063878c8529fdc6236fa4c63819c5e2f48c2203e9c6629c9c911e4c1221e49cbe442a78e730417b3d58f523d38a7e2c6401f061817a28e92c6007479702781b51e4d6ce9dc812221d8db2922844a5c5a0c661e9c6e0bb833a97f8f45031c97242583c24138dda0ce82ee36c8c5a0dc91a2469927a4c4932227da4f620b883243a83ea32087921e580c63b18f4e05f817a3a38e31831d10a5d1987e71c8c1a0cea0c5922cdb211a82269228ffe40aa7c29dd98799f0d10a9f0980a61f985a0ee8e224d9891a61867c336ca7770bba7763d1648b11a82269f1987a6b09c6e9dd83ba9f091da492a4899f1e78e442987e0898db20bba77628283724de91a24929c726b1a52a4d29c9637e9c86301a4c23739cb19f0dc969859c823889cc59efc71e09560c783199a99eee70e2e667b735d8e059ecc37254599a99ebc2f20dc67ab05785d99e9c82e9e6d27a46867930349efd9a5ca2a36659bb03f825566dc98e9e659ab3688df95b3c1229e497e2670845265284625b3a78e67299b621d99a966dcdc29b78bd2344904e262a7a666ba6ca42591da27f92d64ec90ea3ea8f5666f8c2a30899b666e80fa9a567a7344a64693099a63ffa7899e8cd0210e679f260a79b074840d9e5c976102679304899c644299ca9e3ca0a4de678b0cc82f20dc8f464688d5694aa6151e8c3d21e8678702784d99e0c9ae43e5c8b0759c8a2e5677f07584019b2c3c69b2677b3d59aad9ddc33a0cc97321129aa59dce77261d8d1a72f67733448d0a61e676f03d9fd947fd2c647f676b3dc8f6639b67670be91a99d8cc0e2c481d610091d647792ea4bf8b523e78b959d5d0f643e8f4a24fa7562e6675f0eea6159d6c3ba10167574c191e6102675346ea52a4bc99b366c84013e9e61e3e98b519d3e52a10266bf3168dde0cfa616475a6be476674b22781c99d1cea6296674305581b59cfd0b6441673b33e8b099cdca82) (ReplayFast.packedGroup 6 0x9f8c91a0f083ed939e4c29f98dce5a044571128456544946e0cca495860ca2228a8a262f48c123068c0659b941286096817d2d282939a5b5216cc6a28980425988dea41590a29f88d46341885a0e29f4935acd6a1014b1b0be83ba2c65f4b288a8b259495b67d282fa5285f4b288a8b200c80560c98dea31a90562898d46341803285a889e0e395261359f4a145a1659f8ca22a2c96524de893e42895b651282f29f895ee824805e5849fd653d67e3342893e0ce94a29f8a77258489c653d618334f8afe373a8a559ace6e288966a86095d6a16965a443969e37a90564dea8b25a4a98e288a8b25a48c6a2898d4634184220d2950e58094c2a65c926a66698f596946aa63a99658a89c611b699734482f20dc91a627d939e530698f0cc833aa65950da16ce6e59aa18257580320158042226946aa16962a1ed8876580878aa6496920c882f22258a12135952a141a98da64ca22a2c685b39b966a860889a2888e225a7a8b221d95d651a96920bc8d1201596021ec833a0dc91a294a9602530a85a9d78ffe543a4c2266a5a5860e1822229659860d4c2288a8b25a4803228a805628989f2443969e428937a224a29651a846e11d831a0bb89c6275842658a959aa0e8bc2244871a0a9a1bd59ace6e288803231a80562898042a64965a443969e37a9056428a8b24de9692a68902a22490ca51a8dce530831a59f82ee85ea1822448a3258a966a21a89c634fa9a70d88d05a68ca22a2c965a575969200c805653083260bea99f249a179a66c2fa36c8799a65c9d2580699339ba99222295d5a64e99239ba9961ef80561ed962a28180321efa99e21d889a580a99a4de969da66c78a1ef8a2200c805625ca4228bea8b21f6832287769971ef8a22a2c90ae5a4a9965438876a669601a67c4da1d884d5a66ce225a7898a226946a9dc94c1a65c99a497699339b80320158042222889621d889a1ec95d6135952a1419602a64959a13787128cfa2aa1f0a341a64d46a5758a2200c8056a2c96920c882f2a63878a58a8996285698f86ea196144a1a993cd64628c965146aca7236d8d1e28c82ee32091aa4c292f293c698b36e8ca1a61cc9a29948cf270a715232c8ce35988c93c1cefe3c153533449351a60ceca3c98e6da5fcd3a24c573fa5f9c26074973da5fc1e607597294b1c16a3cb92c5a5ed34666a69775e7896e5e269733798deea5bc0220098221a5aca061dc69671258492241532b11f9329a58c0d204a695f444968da56cea2a55c09e134695309d86be086694f211a94b3b584fd1e7cfe61e769470f19ba1a50c092134693f043a93b45391f9a4dc5821e069332bc8131a4bc39611b692b3b58505a49c0d203286f9a48d712252979da3ce8f26d5691f25f9db1a46d2d699a69173b884fda44c0da13e690f0348501a42c0d213e69073b58501041c22a02d81056a2da8a6a689826f65a8b26389866a264b392c90e9980e602a394d173459e4da40c966256894e6c168ff89f8195a3ed99a444999da3dc98a25c9b25a37c0baa3768f325b9e15a3bcee214068eb08981b9a39c0c21a4a8dda38c97225f9a89a37cec213a68db3798dea3e368d70558211a34c16a3e468cf4d099ab34299a9a32c0ca08468c71b08f8d20acee2959482720a8cd220968c301aa481a2fc0e60368bc1a2ec07692052c71b785d9454d2c6454567759e9676016485b34090f643e8ee21b9885a14268b73fb87b19e0ce5ea0ea7823e06843022825ea105e833019e817a2cbde2fa9e897a0cbf23049e81a2ccd2a37290267e66707373a705a2bcae63a780962995163321a4ee331430f32d8cce37e9162101411b34b811a0c383b1a2ae0be8b886328fc68a70a0829e2db68a31ab85d9a27cc06925685b580946a530a5aa5a462c73728dce95e60e300b804a06d5f8f3a990c57e1df8e14b852214d9f857e3df8e14c851a7ea5f8fa169f8d835c02a06e60d33cba7a9813e0d6921a04d828cbc23e2607781da0d28ea862a82860d317e85fe83460778b1a2f6181a075820e0828c185fe838608318185fa82060af8eda0ae18aa2d1a1ae89ea1aa0a6180a079a1ac60ea1a689f83aa30e17fa3bda26e89a181862a8b6689b82d85fa8226897301a8930cea495a23c9829dc4167105816608362e78b9a88e8c786228c0688f184861a90e62e78b9a40218ba3e1726cd0a7264443110842da22c6d213f4d6b3428d69a21c91a4d968830618259a1fc92e525687b3088e05a1dc45e806686f3aa84cd5e4e86e06481825e4687381785fa815686f5b7818a688686b18ca2c9a19c8be83668631aba85f3cb85d5a16c5268aa685715b84c9a14c33aa13cd1a9f84163058a81206d409b02683250fecdb606483f50f9c3e635583f9a12cb963538df9a11c0a2a10c15606e683f05781b9a0ece523978f89a0dce3a3e26833125849223d95a9619d1d60618db6619682b7e6a82a7ed4ff71eb8ff63fc90f9a0bdfb67e682cea0ac0aa0c5682735e8d7e240682300881b9a07d0a2)))) (q (q (q (ReplayFast.packedGroup 6 0x3665c8b0759c8a3338b999e5c3c69e56a7f03f8ab94d3d0f643e8f4a24fa84a1028d563588dfa4d38b95a9ecb1266cc1d666c684b477a52a4bf9342a126797074a795a9dc2f27f55c630bc9c610fec92e0fe6a730eea5f1a9bdd762469e09a9ac91a73f6a672478121a98cf5668f6a5f0bb8c85a96c96e9dc6a570bb9d797edc02e0148315349c91ea874b372cd91f532bdfb632b8d264966a533048c067916a4f180a24da92c9c29f2661b02aa619a86cdce06baa19a91c9562599a15a90c496123885da8fc7520aa6877259a875a8ec3ba0ba9c5da8dda020bc9a75a8cc49612488f595edf8e95e4ab729c8bd62ad65d30cf89829746a2f4c191e61006a2b2f681e69f5469b3d78699a89c33292f84014cfc18628c933da88cd4e0fc6a1f36d81920fc4cc33308409a84c9c2a8450473908059294d0462948cada86cb1e3098b75539c3c65396a1706083f19bfcbd69bf56ab1d0871a5aa4e0b3088e099d3e74e4a767532e98d055d3c1d62c4a7520fc52ab1d0974d44ed13a4aa530f061930e9a46a1316da825a47c98aa476a0f461931da7ccb12a7c506f41ba34da82dec23299dada81c1d677b69eb079a7553cdcd32a7a4b2f3cd8b2da80c71e62241433488141a7fcd322a08c2a2bf69fb45d8255a04cd22a04a6b9a7dd15a45169f3303818a3d08b51330e52e0944b933778b120758be22e48402330a9ef4b291d5a7acc2a38169e72c491f540fc9662559dfd130d32a02e84c1407d03e40791994a5c3324a5a5f21f19b81a78cc2e93469df2f781e6104a70ea1669db2c492f24b88cc26ab69d7a759e122599e41a75c94a25f9e7da74c09ea6168a7122a8a5a73c00a14160833948a263978a2a82069cb055a9c7032820d88fc0ae88f69c37e38a59a6fc806a6ec0a613569b713e84fe03880099aecd22050a6ba8cb69b32b7939229869af3d08732062a0c92a2ca8a8ae4b5712284921924b4f2d38d4e2d56977a5d897e25b9dfda5dde422629dbd98fcada98f577ba5d897e2629779a6ac0ca04a666f269a66da55ceaa191a955a68cea6028a579a66c3329df698f41a9101a62cb129c469873aa84d5a40c99e93268f725da945a29c49219344ef03a84ed6e1c93e4de4b032c19b862c068a30348131a22c9ae4de687b16588d5a1dc9562529dc1928e9029289b3da16cf5e9f5680300880260834b932c481d6100a70e2e464331ce872e32463af273937122ce2f272ba3a522ac8aa8f1a43222ca43922ae8028ef88aa8eb680322f88ae90a67032898c6a34160cf8338c7a80d63fb1338eaa43063e78f9a3fa31ea1bd928c94a9c054bb2c28afe3a7a57947dcc5a36b92c93cfd4b652e80592d1d49252380592acd1f62ac4a372ff8f3e28d8b45045c34604583b180ac9bea00443726fa4a110cc43210d8d7e80a685742889d643e506341a90621ec67bf2538942685679f0d689ca10d678330c8e0a3368ce22f08d9210a573336b97319ccce5612384923988f821bd6703250894e6c8669336da691387c33a38752033439201831c95aa3d5e8b2fc9e89726cda27265caf17a9cad728e0c672866d30cfa79d44dcdaa9cc4c6331891350b0cc620b0618337aa181986cea6a6165c33b8a889939cdbea1e44430d08441937cf2ea2863db024a8558e5c35a9b447a326d87a112ac47a12a63533428da2937632f348a9898afcd3aa1d5c6b2049c69293cd262934b2b9e3920d2a4cbca2f18a922ca62bb319a5c12f9cbe629c8b8d297cd9a05b8a5d89ec3d237b90ae3738d9988cc3d210a618b03ea7bd860cc6a2898d464158d05849d02a43160af3488dba7e65fa328a8e5e2898e5230ca0ae2f0532f4cb9fa214985328af60af0818f862ef60833e18bcd7f8cd964335fbb3d79f873d595a14cbe0228e585168cb485b7e1885a4cba2ba14a9fb97cbca222898d422c1566b820a0ad57ec5fa7cb55cf126a86a18ba899239c8e636655c38f6a2f52c6cdb22c655a741a95a5539c97e9c0485b7e19fe28bb85168d4445739b8a2259a911644284562229662a2c937a40a8892428965224f944a528885a53d89d257b833a52890ca373a89e591485b0bb83ba6e8a7ee4328dce591445759a910a4458e6e216845653955af3518c6a289905e569c34a34154e700c8a2a31a8056013a18237aa58a4de90a21ec899e26c89ae0f685e23668d9e3728dce0c994e6526947652b94863018ee62269419539cdce3728d9e010a58a4de89ae14289b2267893e42894e6415a29657ea781539d5ae53995a657395c20f0a5f23428c069bc55fb3738dca00c8056013804286295fa5889676564878a301a27a892a2322eb8676849618b0bea17686287ca85e618b3679c9a3f2a189860d10a288803201595de532a8b236a96960c982fa860941297f9c9a3f78fb685ca18e1d78f85860d5de0be8daa0158c1a66a9c9a4d18ffe27da4e61ed963685d83c2986445739b885a288a78e57794caa2c8daa5a582fa86099aa72693463ff89f611594129399636) (ReplayFast.packedGroup 6 0x8ffa4063e6a4010d1cdea56940d70d180d50d2c34a0d089d95cadc2e5ca9856483845e9d299a15cadc2e9bd972a5cf504b29c8dd63478c5a0bb8db2497836e3ff91a246b9322947904a99a8eee423573f4838dfe048910e05e9c315cac36648389f2118845202f972a6a799a24e683327079c260d9920e27c80be4e699a21149a9e0ee8332118972a34780fa5cf8c2296f9c21709d9a20d9920e27c80be0b682ea0509036705573f5ca80fa347973ea895c1f7078c2a30d9c261009c2197bd1ce3354ecf3b38ed22b18d2a299493b3c3905e24e62e38b88d4b352a44a3e6a44d8b8e4529168fc691742670a3826610a5caf8b89f3e72ba3998b8e2e28c385f68b265c734483ba0be9c5d922c0f6344a4bea51457315c9231868cdea269906a3418d8643e5ab33008a329b857d336c9ab140cc43e40c57cf35190560d08dee111a59635c8d7a35f8d068a58bba10a57af111a1a15e5c426a5443ab0ea838a341426f0e6808e160826ea6a400fa6d885200357833a28632a2e4e0b36f8e095aec08e0c9526f49b97ae5ae8e225f4976e44297cd5dbe6825ae575f29ca4895cdc976a3d97365d756bb5ae926e22297ad5bbc45248356bb49b97ae21d96ba49b889a5eb56bb5e0976e5e5926e5eb96ba0ce96eea13918e5f38b2a5f4575f0f0891ea1e572369fa49d5c2c3d25c8526f971926e27c910e5f4920e11988925c2976d5c8c9be936526f49b910e5f4526f71e978241590a24dea62ea158dc224f89c65ae975e5e596ee244871a28092a249b90c23ff902a5db82ea924570b5c288825e0570b22697ae22797221ce96ee249937a24f8a024a7a52a929970a98ba5c744597cd966d27a20965730baa5c595bd12e48d642f0baa03d8c5d1e297c539336e93929ae62ff0bcaafd8a8c1aa06c80598a7c35a8a6c42e97b8439890c912a9961f796685ad1b3c6ce3b5a565404ce8e40461e33a78a65868cd3a385501331ea5f695b901184acc7a95ca5f54c9cce22148019141c62e4c9401b00685060388d05846e60212b575b08f8b865d6466b19aa26e890a12919ac66a19b869288b466b848866a846619b8668fb63f2a2a1866e29e3e7a299816c0360098131144e05a85ca166144a169816e05a88683de815605b86683de8188512816619b898851288d6197865a42e87d87de1f0a1e1865e196866a3161f5a2f5866c7c61f8a2fd865e19686687ca86861f790ba1da1f4a1f590bc7e61f687ce90b606fa1aa89a18d860a81b4af70eb8af604e43030af8301a4ec06ea4e810dac6c15221981ee45c923516ec036009850216e84d113ace8212b401313a801216a6617113a615ac5c1e6ac4c33e1036b0f310a665ac2c45a9656527347a525302cda6302a5ddac1c2720f28429ac0c45e9656aff4c09731a9ed2f294a83baa9e4bc330c8bc107ec34610f81fa10a42bb18082b90bfc2be0bf4b03abf8b0231564872a18b05200c8029216aff34f8d363156afb00e80460854117008803a0c98115abdc7aa7d182d20ec6af33688da636a9a59abbc16a194693ba4e84a9454d15228e504712290461356aeb3a884d5ab9c4de6f26ae33fb87adab7c3c60cf896e10469bb204a9b9ab6c0b6018822a0436ad739f932a28e92b64816ad3160a7a30e8812981ec026085607381ea071297ca5e9e865cb32f8cce2ae4d2f34ba5c93cccf321776acf07fa5b9a61c4de1a768ab202a9859e0c146067608b030866613a607b81ea08a184861683a608b81ea0ca18aa8a981ec62e18c861a82f6073822a07a81c8636a2a607b188a079822e2f2822861e8c348334138831175cf3217566d30ba935d66cd2f294a99b1862cb122f881da2e5a5b298745d337285d14ebcc168624fa7302a6f29b44cff41a91052f0c2029e0844e35d8d7e2f08cfe10a4b9f103840a3338cd23588d662e793ae43a44032c48be20758db606183ba100aa2e47591de4ba91823e9635b42d90f55bec7da1f787c2869a35a5bea33d1b8c8461b86acb2aa8a39ab1c15216846e31b8854613e6a87089aa863059e51ab0c2fa24ba03daafcdca409a4c1a21c3c2a216abb0bb9c5daadd10a79e6ab34429dd9aabc88257a6a833d59e15722d2f294a9c8966ec73666e687700f804a083538b40b8d2a4e2685b2f7a859928e8769286783113a78161acd0a61a678b342aa815cccd0e5cc41173508115458cdb2458416331981619d9cd0e9d953772fb93759b8cd0e9b86637344a6354e5cd129e2525f344939546aea3249751032f791a92edcbb64404ccb33290e9291d0262916aab3c28b05aa9d11644297b5aa8c9562599df9a8bc1d6a8b8b95aa7d0b68a5534f079934d9ecc2f29ec6a9b98388fd9cfc9c29cf607b189a079aa5c0fa7004b7b28a8a222de6a9331c8c6e1ec6a8b079aa89aa3d10a760684b2fc81e63d7a84a103676f306a76d7f6c1027f666ab4bca52a075840e1028cce9aa6a8b257840d9a5cc6a9a56a873048c1a5e84c270818c262f1cb1e2f16a833688c7d2d6cb5a)) (q (ReplayFast.packedGroup 6 0x11381a25d19cc206180fa72c904a9399cb970dc0fa412575f03ea2fd5cbe5226e6939d5c8c5d24de889697e52970f192953d4d87a71b9c82731833a3d499c5559c33a89c53a70ee9c5d44eccba9614df744e8a01174c896048889e1748df647c910e61f4df704887174459879174c896048910e1748896223887e4e98122197893e37d920e9bd91f227a9c72895844e0ce99ca5d189261c58a024a892a627d924a0f9a5260619caa30d9cb1558e7d2873554b0bc82ea6704df74e981224459cc6048871a37d55434a98a0137ddc6e0cea56a048893e552924a69f956255099c694a892637d556371b833a0489c829278cba0dc554b71b833a048893e47692a65509c82551c90a28055433279ac29d699c554fcbda4a054db3698df94e9c12224f9c360cea5f671593a64459c514e9e6ea3d290a254d953a370920e9bd871a4e99c4a3d98f722d790c14e9cbd24e9972eac3844e71099a66a883ba5d753a707693a67118c36710a5267f093ad4e9e18a6694a4f1c58f6286245d3225888e21f889e048972237c972a4438a4e4e985d25089426558987d4e9d53a54d95627154a4f5509c7254f9561174c12224f85d229389d69ba89c253693a6552954638092454e9c3c64e99c5e0b682ea99699c1536d4d25369563a159245293c33a048893e895837246891a694a928a27d8a4e721890a672a62a8054a4f24f89be6b1a75a67245d30ce8d363708cba3478d1217495665589caa7308a4e3c29026423905a6afdf0243045d327589c271fa49e4a189fe72594d25369abea1585d171fe6ea552954671f8e0217457232258122227887e223893e894a2927149c6e61e833a95aa6b273189d62709ac272083c6a519c5e4768cba5c866b3225a5f7443812195ac2da0bca65a72f6293445812189ce84e67262570b682f29969cc1894d1165ca52974a5a58585bc9261d0a31584acb6298f605f36690a242f5f733a7a6b14e1c6baa3b500f0a593853a1ce8640385f6182aa4e179ab3e8a1a7b689853872d881c14afcd06215a9cd44cc2961e05013120815202d9119402c846a454e8740385f6182aa4eacfa26215aaa4eacfa05e027900e18285f68988e8617984caa56a9561efa28a8a492be85e80821fba2723f9900a2a7a129402cfe60208c7a3a190124028aaa4e19f7e44c82860c0836604e501302090114afc5e60279f71403ea4e179a20e4af8a9e895a252817a24e0278622891856a40384ca201a16d403c082403625f020a5f5895ea4e88385e6952856aad152bfa93a20ead1856aa93a20e17992be895a95a81752bfa93a20e17992be892c0a67dcc80613252bf9cd9f72a93a20e179a54a8948aaa01bab4685ba05e403e54a8948e86027a956132a25e1ef8c7a97d92be95a900e3f987ee89267379cdab4789186228936737a93a20e179809215ba05e0a1a7350e3c0ce0e38129ad0c12e00d81b59cde05a06d600b156a0091e7c2be1e7605f9cda066817860a81a6b3f883a226182a219896e25aa93c62ea93625b89685fa8a36937179a93533eccfa4236b3b0188b3a70957bb2ce82465ee6b37423905e41487b1a88ea22883862a8936a2318185fe88667b715aa5499cde73689686068a3673718d860e89359b317981c145ec1d60ee81821ca825245d917a66c89f6a8866279898a014e9c94a0f1a749334cd3230aa7b69cd440b4e991d626399b61028f5a3348d6643a6b2baca97318e5e396365805d9e7c1fe9e76633255a7714d7cdb20bb894a244935d4bde632341500729c8bee2e64e2f361a295318d2f64bea4f669fa6223214a3b2868e8e28e92b24afa56a4018e2e3f98c6244652434909305169c9be1696b33373a67dacbc2ee3206b2b4c292f29bf6b2724fa717415a71523cc46294648ef23b88f1a97cdb2a9750ff370a6452edd0fe2ed51630bb8d1245868130618dba348a692470924a0db82da4e4a8127cd6b2326fa6e5ac7c08a04bab0700d81b9abfcdb20bb83e9ab2e63a0f96a67114a0196aad0266aa69bb94aa759a61c45a48369530d0843e88c440b074840934bd03634b440b2638409a3dc8f6240a89b0f5a8b5a1ec34210f83ceac18111a1acdc2381574f0ee81862f8974da15ce029ba501b3ce9019a11ca02238813d9d2c2f2717648b0cca4899b8ce9e4235f9f7e791c19aecdce9be66132c78c1e2a08b6e0978afd980cb62a1164032eb8f8d8ffe3fe25d897a6a663ff6a3898e6fa622b3aaa9b97ddd05688aa51970cd98a667997e2638986651924e6615c2fa09a67d709ce7eab25c230f490b62718901004cec23c7867a0044e279558b7e94c8e2616b5c1f0ee81d6a895af32fe99a96aad2260e581411c3c70ea61469f1c48f5e1a75aa741090c56a7e6126a89af26a79aaaa13833a21d9aa56a7cd1a26589922679a9e6a99ac60ce8e1e468927a225933a3245af34de910a6b1415b05681b93c6cf1a87d4c6f6bc8a326be47b731b87b5668c34210a573f1cf97a505bc16e08555a7818822a7dd4f9b) (ReplayFast.packedGroup 6 0x55a822a0359af28c99e1652c326008a0792d2d2ee2d2587b73d987a75056cf22698992f0d9ae652844a26a89b25b39d422f0aa6674d8d32348a50a74a9d3e74c910267a56cf66b994a26689a226a99be73d9d0e22296cd66fc44a48359af652889a11289aa4839899652c89a26a89b2652910a627594b222994a26689aa26c99ae44299bd670e55253359bf0ce9d12a139ce966bc9aa26c99a744299e9652c9a226a89b24429cf961fe80a135587b62696cf739918e6794e5b5b385da39687b161cc3d242b9b9e266986372e88fd617c42a3649fdd616d2fe9bf58570bb95395f8cba63e3572b0cea49910dc34210f84354e8d3a206552e71b187792d4d2e62d455670d0842e10a81fe277555b0d08435555c332100555336c8d1e99eab2d552c2f2994553b3479fed54dc95e35953af0758bee29c8332706a525104c33207493ae10454d336fab012f5cffe0314ab33438a322f58a722ac54830bb80fa5ccaa0ea204cc30ee81d2330547f0be9c9944dc3ba44d86a61014fe341390969a88fe243a48033fb88014cec33a4ce542749ea49d508c08e9c653af94b93ad4c0c97e9b44fa73698fa54a5cdaa0eea6f26ad523f7e7939d3d4e9de2f78cce9d54e2f01b9c25330c71e0618cc1380d0360c54d5b01080560d8a701238c0fa29c81da2fb825696c8b991c5c982ac545d330e8b75103ca02238a4a5072cdeaa458e2ea6d40bf10385d202f889a04881ca4a5889a0728d4622088929ba90a24158c92a5f8dc2a6183a28fe947e52087821c5908e2168e02a454717428908248a40bf02f80cf42090c502fc0ce21d812210390a2017a0924c080be1748d5a4de893e1c59116714a56a7299c826b08d1e0f19c5d374cede2d740cf10380ce04dcdce05e40cf174840e02f923e324937a9ba9302374900a2289c46216a78e5c58d5a428905637a90c67118c923ff90864098f52033808a04d5303174840e356888a04881ca4a5d116671523f9ba937a281a67502fc5d2103a6ea4de905634f908e40a8dd2402a96a02f4dd327389ae22840bf1748c92103905634f908e40a9022133885a03a8dd24058d5a9ba929602f987a509985a61591169da8712048987238888762fc87ae618985e1e2a3dd02fd296409901640885d21038d5a9ba8c9248f9cbe5559c2a9da91161c49cb602f8bf2899523f4a5902a4059022174840e356a6ea48f9c5254e9c1636891169da81227128e225c58bf270e8ee66a8523f356902a4058ffe4de893e4288c924c0972a1c4942222892c248f542338888761eb9c8271b878a137a33d4c0c2f24c098694a5d02a4098ffe174840e356955a5089536554911671881225c594d1374d05634f908e40a902213390263ff8d5a428937a37a8c9237488765c5a78ea228a066e5885a2b3a5da0334f530c78f51033d0ce35c831e34180ce0d8804600a81c63d4c51267197e267099a67189949374cd3e32488a227388461dc885a2b3905637a887621281221ce8dd1356d0a24de905637a8c9234d920e9bd8a0a0488d5a310922a1e0873a420902240a84ce228884a211885a2b38dd33419f067b9851a7bc4d5b37090a235690824304d5b483a6f640e937a2828d36415908e408902a13388a227388461dc8859103cd5a10381222269c5a02f920d356d10e3564d670ee8d12aae4d5b27c85d207299c9355c39a9418b05103c40e97e4bcb92fa6c9103c8763d4840e4429c71103cf52226840e442987d103cf52559888a22685d21039ac67158d1a27ca2564d5a65272191a6aaf89f693d9cc202f9c4661a99ca0c791361f7a165103cf52559840d2e2c98a413833a425878a4a5440f2229a9e10382da99699ae552440f262904e0ce8d1a374a65271791a249290d63558d5a35983ba94a93124d28cd610390ea9778a6e0738b8a3d28bd22f299bd6a7da9e652554b55299a5559d5663d462533468e1d7f0df468cf5cab0cea649559d10a22288762269c7261f9c567f095667214f537319caa6b08876226888a7148f527f0c89a27c90ae26683d2aaf88fe02f9b9e72ec83e43159b70ce933a93a99b572ac87671b898a226987a72a9c82aaf9cbe9dc99c572ac87671b898a226987a0ce904e2229c521e29ca96e5c4fea4590666e55cb30cf9cab9f3882d71fc9fe7255c4f01380560f6a695472e6a20f0891a4a491ca5f45ab303f8dae6ac5c47a1b90c5710c0f62da59af0ba9c415d3e74e28057470f0891a2da5723118a6dd412c45249345d321f85d13fdcdb65d345d322785d2225a5f63fd937a71c4ff722388961749722048a5f6412974666999ae6728942242878a3fda4215d1c88e22585d25c8812297d904a4de9745710c2ee71357477159c8624989421e2a4227d1987e0baa1e5412e7166729c7261f9c5624982ea370a6f62f4904a30d8c2aac39cb272e974636d8b1206183e646e91c247192f249292ee3878b5232d8f9e2e3504b9bd8bd242b920e0ba833a2498d3672a8d1e38791a2469a52a27da4a60f99ac6))) (q (q (ReplayFast.packedGroup 6 0x7cb47bb9bca7590f6ca2259c40ef03b9c49084c2125308db257c421336a8da257240ef084831203b83da1eea9864ff47bb1eea62e53d47bb37895ae57b88a60ff81d6ab78dc29bd9c4e2f490924288b9a59843db22680ef34d82120c480ee1ee8e020f6aa6654243db0c480ee08487ba0f693be2c48b3200c8e02015831a37888a6375804e3168dae4838452118947606e93d60f082ee2f88186331a04a46e8dfe4b8909271353bf34daa6650743db0c4821203b87ba38093e20f694524ef941d4f8d50a59e93bf11497390f6c31203b82121ee8e024828032015831a37888a628a8c6a0138e5201093be36fa4c6946812e11483da51d93d671394fa0bb90a203ea05e5448f567db53bf34daa6653f520b34d846280647bb34d94f65129c5238094a257b96521ee964648293fe1139b89482c33a2fd8d369bd8c3647ddc3658f47bb2298e02594944a52882ee34d9c5257b805639987ba00c831a0138b3245e93fe06e818680e878a84995b545ec44e48340ef084831228880eea2c8dc29bd8bd245e944a59491f64ffab0e528910258f51f7288a8b25948dae0cc8b120f18b16a8b90924258f4a8a5966145ed20e3708a22a2c83c60ff8de222984627139092428917a47d95ca5db8db62c551f72c483c63758dae47d8b16475a6ca504517b2c483c6375945e4ef946e47d91d65394b935329696440966d2c5c3322e440ef0ff8de208488a6288a8b24838dc29bd80ee2c58c3e4ef93fe49b9c4e4f290a2504897e971888a4f84b17591846250040ef9bd8bd23708a22a2c83c60ff8de222983123758032015804e010917a51496760cc8c5a344a77e71394ae47591da4248db203182ee27da4f6492a5b64b2ab2e61b836e2c5806e03b517b931917a9bd8bd23708de20f183329df91da49281d60ff88a671390924288b9a5329686615966d2e6d1e64ed91de4bf8f5625f8cca2e6517b93181d69bd8bd237083fe37888a65138a7271390a251b8f569ee94e5084ca22536968e54383c6712821245e9432a2c9456517886a0cb942e482890a47589f65f4941945ec2127128de25a388a656b8dc271390a23e8d10e58242130c494da5a3950e71296922068de20f189f22299c26370a6f6a619c4e2f48fa242891de278918237888a63709c4e4288042013821201583da252831228a8c6a394910e817968253294129318912075874245e966e85899ba85380be7ee874a54c5c270f188a64438b123758fa24758de23709c4e42490a247d96855a4c81a34d8de23569056443946d5a3d116536968e51a910e540946d5a3ce5e3998e6a3948e4298b8455543d116229950e3788dc271390a25a2d10e5445673a2c950954fc34286054db3998e6a3908e5e39494da1158366380953e59c910e540923e53256734439696540d056540961d54fcdf20cb833a58790564439671536d10e229953e7128de23709c4e42896864d794c92f6cbda536553f0c4910e2889512428a8b237a950a2299476713939e3708dce27d950e53f934654f5687288a8b25a555f328895f159cd69e582835a515564b3d5a18d57ce8b25a455cb2888032015804e010a8b23cf55034de84224834e032888032015a32e380a0ad52cc3ba7b1a651515d05e587503742b9c250d1cd2a40d8ca90c4c312515964a3978e6639a8e5239084564438de25a38d3648390a2415937a370a7020d184227134347824a71e3564313515964a0c4910e5a3431370a968a34e831211189310c4ca2631a9c2a5a28d3a0d195f252c94565928a22540a4a647589f671b968636ea32e0b6831257289261e683e636d81762de967171bd4565928a2631a9c2a5a28d3a0d195f252c9502a6588925725c2b515964a28894b270a95f2444968e860a8b222483425a195caa65950170acd46515964a31a8a260d1a95d709cdee0f4a695515d45621d95f1587cde234da701515d61e2269455587e9925a1961e5a294b234d881a22295ca3448e1e468aa6694a950270a9c26971561f2228056399881a1ec95caa64968600c910a5a38e22587878a22694560c882f29e3a175717e25aacf58731129871715c3ba9fba75d714d05e37b835a9c05c4b3999c3b39a8e423978e521155c2b388a58a5879c9657c58670ee98669d65c275a3898a57c5c1b3618d823415c1735b8d723b45ac7247aa156b0cd7e7f856cf42b96cd6addd422519e416a8de723d79d255f2cdaa7d256a75a990cd5b3e5a6433559706481825f24ecf0a481c12f0c6b69594a3b98ea88126cc576a2a49a32d881b90d3ca0a0d340ef03b8a390d3c9a23728c6648389aa26c8dee34a9026996a8b228880aa4329f8e2f09f02416888a226908e3b3834e0c54bc3567910a56549a326a89b25b39d3e26c89aa4839d422f0976630689a22229ce9268cda234289b226a899a74489a273e893e37e93424d1928a27d99ea61ec91a80582fa98a56cf442920e26689a226a89b274396ce222836661e5a9f343a5625cc59cb08b9f25671e8aa42359bf) (ReplayFast.packedGroup 6 0x430479f229879d2e8caaa51549eb02d823604348e72e1a8e6484917207b487b17ba0e9183c87a183a09e182a0bd183c636183a39921ee0ca8e986068fc481338d8e3a3e14167010804e083415b204842609d86be28384661df94ca056887a27a415b10986be28397963798baa09d847237f8cea1198d3a2e88d02239877e1de8c22963a8024da90ee059815a00f804219584be3cea535532c42609d86be204a58e28394ca27aa35a27654cb10986be2838276119887a1df484f343a54d212c84a2139c19204c42609d8a0e2048471330cc0e330549b2a997b92eccde63398bb236648131098a0e09d88114dae4e22e88e05239c8e6341a4b627648eb3c7867aa37936a16a48e723a88e540dc55640d54871d0871a5d85477833a0c131fcc7e9058fc29064c7f3e78faa9044b6f296a7469b84b2f9daa6e9098c0ee7128c7e5638c2236f8e1203b9c4a31f958e3088a2228a8dbe2db8a269458b2e3798c6a0108262059a81d31fcb2e71280ee3798a2237090a29a583b6415a6f6540a8b24de961e30a94de564893e0cb958a36b8d0e1018a32475a4f63b18c7d2cbdc4a01380424e28b2e08394765bb958551dd10e56847931cc8791504caaa28f426b055826a2eb80da5045327340932551bc686ac6546b19b9759515c06eab5513b055aaed021c08644e410701881052accdae2ac4fe325c8fe14e4cd12acb500b34893913a2c29aab442bb3a282b9290ce9629046e71b990091e7c7d61e7543b09aa60150cc25ea72541f344aa5d141c7da1414af71638af5502ce8e89753f3158a94d4e2e08203b4b2f7e880ed26cc09226c417305c8b2d4e1cdc64e2401f286801d4b8cdd6a76414f36b814d47fc966a474a430218a411a9c6a69a447bb36a87b93dbcf6e3ce411b0d0811a07d51f763082ee680516381c865a02f513b3a591fe12a5037034938520ac9de0d389ed1bac6ea20a4b3f2cfa27e5e04b3f01d8b3e08c819d2c3c492009804e05a8b0d3e8ce8aa304f971b7a8d1328d98213799ed2edc9d63df820a2ed4b93246878a25b83c60cfa6d24e98d5244e4a4f1d78a15204cdc2384a86a34e84651e4c18209443db340a71d0c4df9a2048ca1088cdca40d40ef0888a4e712879251d80ee53b8e22544831200c8e5e0158e520108f823d583da36fa4c623cab0253e812e4f5941e380831a03e950a0bb9f6d0f6d4fe51d920e8af8dc2356a4c20f6846250783b63ff91624f5479329380ee08894ee53d99ba5a242237128dc299f82227128d363788a4e03b8312584949a0eea2be50e8e025888d1236c82ee37088f27138e064fc90922f48b1661b961a9319615088dc4a03b8312088910e2e4963637895ae50e94560cb8e0252696221e4aa8a8eb95792e4d10e7128de208895ae27c8a4e0c499ba3d88b925a08c3e9bd4b9351ba6f63108e022e44f63119920d356cde228a8c6a370a815088c0ee08895e666e8fa1088dc4a293822235680ee4439635356cd36378905650c8d59088c2225db9c4a142910e5a18dc2991a996577450b44394c9088dc4a03b822255e9486288a8b23709592991a99655b42230108e52142804e293822225589f27128d3637880ee0c48e5e0798f6227685e284da146137867a547a1622278f964158d593d8c31207989f23978e5247d974e0108e520138a4e08883123978f9627a8f6253251f70c481e625589f20108e520138a4e0889c4a0c48a2200c8e5e015a8b2370a6460c999ba3e589ea3d8a1165a182fa5774c47262904e92ca75d293d5ce03b831200c8a2a31a804e3908dee70991f6556962a50295f251a953e56b969e580895a530a27a59f81ba2f88186293959a26f970a83d955e31192e2224952a13495d6127a07d57cd5ce709955a03b962a47d89f20d984765308366502803228a8c6a015804e57c8c760bba27a0c6967e06ea775591c18a83f555b47d80ee540910e58d8dc240d51f77099b8a34daa6603b961247d955a51293fe0c4803239780560138e5201094a238096520c682ee668821626fa7165988f8259251f74ff83122fd8d3671495ee03b961200c805601384465128e020c694a20ce96520bb91f693181ba59181865a4a04947dd44a4ff8d3647d5b8b573965a57380ee6e29629709dc2670ad20e7125c271139c49556c34201380425565b8b0f4899a399805642b888a23f88761ec59bb3978e52415a6ea2338f89556d55a085a231668c31280aa10e327a83a0769f8686358573bca6695dbd056233574f42d8f8a8a5569731ea1ed5a4cdfe40d4f633d88986858568f118a50959ecdaa9735677165a11d59ce3b68e886128b4566f15ea9bd572c43e0d095c9582c1d65d355cf37c9c49572c9d69a1553310fa79d543c1fe66854db113a509514cb124c3cdb64c3544f8cb9c6a82b543337a8dc2428a62e713542f03e942e34f963d50bca2228980ea03eaaaa58f54131ba82152e6c1d64258bf62e654030f1a9994f8e162852a13a281866285453bf02f95ce81b52e30498f0a)) (q (ReplayFast.packedGroup 6 0x373910a6969b6399187a678f5a5b4428f62346ab3276e9a2a6cd9e3e7589c72a229d0a26093a53d8d93e38898ed04fcf627ab813e4429ea9648c5b6265a82623d90ae432a89a9364f6374b9b623d89e5e6488e22788592374b9b623d89e5e9629de604f9eaa7a19922696a8522229d8d7a1dd2e6d88f622269e5d74bdd2e5c59e5d74bc13e7dd4a5f1c68bf20baa1c90f6c3da804413f74b9b6204f9e5e3708a5e701c8f249b4a5f74b9b6204f9e5e70199220cc8a5e7ab9ea27a1888a6969d8e0ba953a468a52a9d79f857a8dc066489d2e6d8813e79783322979eae3708d323cda86a6969ea22f483ba3d5aa2e3578c467e1c8767795d2f2979eae34daa664439e5d701e62e8af9b623d89e5d297ca5e6d8813e2ca9e5d297d0a25c5805e7979a5a7798a5e763954740a9245297cf626d88dc25519e2242b8a5e4439ead297c3d237b89c69c78a5e9325547249894270195462809eae3d89b621c6983674b55474459eaa3d89b624639545701c9424459eaa3d89b624a792a649e924a54f954798b99213d8df7604fd10e7ab954649b8f62779813e2209921551d546779a98604f9921551da5a92991da4b5924a370a6f6a61ab0e2f48c326489e867a88d1e6158e1e701888e7634f6355182260ff89f24458f627aa5f774459ea9551da5a0ee8956224a16e763413f4dca3ae824893e74b9e2204fa52a4a7871a21a95467635f4b075a6aaa7e5f3f7cf9f4a8c286368215f4b18b86328395f3f840a32a18aa4550c4d25a0c4585734781026154d9b6859de277c9dea4409df9339cd3a11183420ec4bb303ea656096416f0378ce63668bb205b5f33124849626588f57cbe32e2d893997c9c09eaba5f07125848a86555e7a9598a9573d5ce57997f559ccb5e43145ef35f890517ad67217b85fa17a45ef17ba305719dc6643145ef59c85ee8ba45eb8ed85ea8fa5ee77b99f0617e86128915f0788485ee8835ee7886a24e17aa2612efca2628a8bbe03b5caf02f88b372b88b27b985ee188a2d97b9e2f2182a2c122cdcae7cf862e22c45f317c80bd72fd9e665c81e669a594b6ec994a72f5ec70578f324335d37725a75e63d4cfb05785dd336ccda33e5d2b18aa191730db1a6bea8526cd5cbf7029a966668d66613484f36b884d72ee5ae62f498f263994121ec3ba0cc9f9eabf460f95f83ba47589f6abf83ea0ba9da517dcdd6a7945f318385f672e85f221e5cbb17da3be187a0b517dc62218985f68295cb70ba8b91729c02e0148325721cf5a8f25c83226988171fc03a008832571cc2fa0ba98ed2d3cbfe28c8b4d71bd10a76a5c6b73899ce0bb9881710d10a75a5c3725c898a6ba5c330be82ea64f5c2725f9ce96e9c04600a81b56e7cdce0705b8b3aaa7856a0c0921324bfb28c8bfa8d44c930d58c9166ec886134583b16d80bd419cf76419a73d441cc1a42cc33234687b93fad0b23fa9105002c00aa4357bb0cfa9dd547eb3242b863e4319ac2241a8b6011a0d533cd2260c9443323da6c6240442f6ec9a962639c110d5c74e1da8762281888a5ee8cf221d9f76946951e60e8d7e10b835610ca7fa35e8d369aba82696991aa5a4a8b6acd8e3e3938c2a3c34cf32268cf160ed9ba6e99baa25c9bb533cd7ba281874e1d88cf260e9a824dea3fd6a0ce2221d951d60eccf25ee8a061d387626a09bb260e9baa3889a8b4429bb560ec97e60e4cf3281874e1d88cf26ec910a60ed37a6ed4cf35ee874e1da87626a288a66e78cf2493832e60e9b8a2619c125c98c1aaaf9c329259c0d6e2dbd64429bd96a2d7ba1d899a221d99bb66e897a25a9bd966edbd22619be9668ca064de594b6a589826f557bb21d889a431888a281a282409831e5eea17e1f687c6887a27618e9c2eab8586f3069295547da8a5479ba560ed83a610898661457bb28187624de9bce442920e6f246a71a9a75d5e5eafa652575b0cf87b95d3c2fa9f94ceb34da4e52cfc6322cf4a5f33a8a5d5a7c9260be97d293b973109cc6de0328bae09c969305a82155a2ce8214ca4814dad36a3414ffb4058ff9130c06213056830bea7ed59fdd226b79ce674e9cf6a6599e52bfcd3e2bf56634338dce06e564b348a8291bdc48e12486f558de742008a80d588d1ba32fa9b9587d80e72598a1586c96e25d9cc9585c2ea71046d70f086d69e55603220977d54ad52a7eb55cf0be82ea64141fb07e9f3140bcd2a573902e42355f30e5a195579c2f269055df1da80bd573ce9e3a69f994a4c96e4a4a01556bcffe49d55a300a8131566c976330559325789466ba558f1c687425d2552b54aa371562c1120ec4a9b2e98a99561c2ea87688be86d557b0d0844610b556fac38465192c64a557dfe602f555b1939cae02f553f3878cba5ca529371f929154ac5328ab47b731c87b5547dbb62629a81544c3a204e43772b7837553fc6d2a435457148945553ec0ca53754f7152a90d53bce2a16a54df02485769e844b712d80bd532c57aaba54573afa0894dacd8635c90cd43be856) (ReplayFast.packedGroup 6 0x4b74403a0f864d0fec89a0fe96ee0fe8dc2100841299f9a29104d30e49b83fa37084025ff996e0cc87a604f83c62ae9a76962937aa22893e6788412a778f366994abb100996e4c3926e0fe8dc25ff83329b291da2e6924a6998f369499a4d23cc022ac146a70618db62c4aa7a2d444030fea682100460f2608cc1100c3fa5bb860e0fe8dc21e9813e10086a663b9b3678b920a0cc8f3649b9e1a34780fa2229d6271ca5bd1a9c40218383fa37087a604f88f260a992e5c8926e5669896a22993e22298ba24686a523cc40218383fa37087a604f8db6482926e0618b2a4b88f3623c9b5a22280fa0c79afa24682ea297df5aac7a03d23cc3329bd8bd236d88f2425897e9b2986647691de47982ea4b591824eda05e34780faa208fd63ee8cca2ae48f32229daa24682ea5858b922f244030fe8dc21e9813e23c98ee6cd83321009c0523cc60e0fe8dc21e9813e297982a4c0993e23c92fa49b4a5f18383fa37087a604f8db64c3926e05e8d264258b16297891a302530f48283f94c0e58a4dea88a635893e5ee98954b8db6e2ca888a7ae9d9a3d8c91a4c04d275559b791a9c6a621d98d5302c88a6be4a5f9a491ba36d8b122f892e23e7930d183c3ba0f09b350fecd260fe8a5e69c43fb34983fa64e8e2277943fb34987a604f8e220fe987249b860e302888a4d29c6e492a25221d9ec9183c7a604f8d260fe987249b818626690ae0f489023889ec221d9df61839d3a1c78986222831e76982ea81093ae870460f34987a604f83fa61c926e061970a22280be070831e769892e90b43fb3498e221e9813e1838f6221d8e227b283ba34683fa74f933b30192950fece227b2888a71b99220baa25202f9b9a0fe460f34987a604f9b7621d8e227b09df69d791da69f898a1839d3a4ce9fa1183cdb6222860e648819202f53af18f81c1349cd2669c9d2e3499a725ff87a604f8da668a996e4429a76a2299e24a4cc063b94d274eb8d264a497164429e3d4a4d3ae34998ee1e9813e6cd8c064429b6242c4d274eb8d264a4971677952931e9813e60a945e64f909621d98d64a49735517d82a517945a9baa58aa228f4a635989672591de4bfaa2a64b9a0f3dc8f6659c573722298b9349d3ae3499716222887671ba8527b24d274eb8d1a1e9813e22288767308d2624f9a0e25b937a77e53af64e9e3a4eb993a1e9813e36d9b7621d9df672591d627da5b67f854e72f3940335d8d8e4324d27730833230187b926ddcaa9e6933921bc3c234947a7226886e5ceab322cc89b678e993a69c94026dd87a6804540378e93af21d971677d9ec24639fe11e9e58a1e99df672d9da5309c92e7ee486facc8c269318462114926e21b9e1a6459b5a4eb8cea7a353af5008b9a04d9e9921bcc2633a886d2f2dfde77e486f309846249b84529318b3226d8bca6cd9d8e7e180fa2ca888a6de831e6be891a46382ea6c69f5a21b81392f2c46249b8b2a2f298ee64f992e4becb9a5394bcb34780fa0cc93ae78b8bca7ae4c272cc89b63099b762cc89b678e97167b08b3226d993a7fb9a71309cb3226d993a69c9e3a0ff846a04d9ec242592fa7adaa1a02f973674e88763099df63d28c454bed0963d58c464be605f2229d85804dec27fbdfe246392fb21d9df5461cc1629c90064be93064b591862ae8fd60955fe32229da57f7c86e7035fbb0f9a63a0965faf175a2957e8c8967025a0f25c897e6c6441365b9a0e69399e20f1896e1045f8764e845260a5d8f69c845265b49b704f87a204d89b574bd71626d47a37eb87a27e19fa274b813e4459d8d2e5cd5e2e55d8f7a188a67a890a284998369689d8e7e6aae2227878a6e59bf6137a36a4208fc28d95fa37e89faf2209d2d7e8c13e1e89f867a88dce2298dea4289c4e4de90ca276a856445964d7e1c89a74b5f774a2a0156b1c3c26b15ecb4429df974bc7a27dd9f8674b9ea2428805e7b2886a7635ecb7a8937a24f8daa246a6d27b25f8721d9f771e8813e7dd9d2e7e19e857e6d1167475f873739ea2428a8529909d8d7dddf76442813677e5f7704d9f751e9cdce1e95f77779a8522229c6d74fd10a74f5e5f10f924d1e8c7a27aa889a7975ecb4459b4d7aaeb3204f5ea37a89f757a1d1167745e232f380ed3d8d10a6de47a33d887a268a8a5e69091128249a75297ce2226dd10a69d47a31e89e8679747a37a19e223d88df204fa0927aa835a0f4924e96e87a226da29a11d8276080827a0c79ea279e9daa74f8a5e7ae5eab373a6468248d1a36a9ea279e9b7a76a83320ee82ea2499ec97a1c8763d85e233d898ee8249de7442993d3d8cf6204f5b872d886596d8db8678f5a5b6c68e1e6be4f637798dce7889a5a5c5844a49b910a3d89dfa69d8d1a36a8c1a6d88dfa76a934a492a251788de227a19eaa7dd83da7975f774459e797abc1820f95eab7a190da7a8d112aad5e873739e225c5910a78f90ae93083d2266a7f2aa65e5f4459e0d788da5a779cdce445a67e7835d8f4459d7974bd1166415a5b))))) (q (q (q (ReplayFast.packedGroup 6 0x349cdc243b4ce75f496224d9460f370902243043f3137a1a50eccf7e03b91990e6cd464158dea0d097ce1118d265eba53a9858c2a35c8d7e341842a2b388925e58ce5099d11609981de4aa88820fc83b227c8c760e6937a27689f259f94861839277227877d183c9f211ca2622499d566bfab321839d910fcdc7a0fc50331379fc286943f332783b25218db20fc9dbe7559cf624482fa1c3e7e21b5c9464a343f332783b252189f236c937a9ba893e1b58f4a22786e6280877e4a792a248e928a27d83f20be987a7439be6137a5d688b43f35dc9d667399bca0fc8df61c3822a88b83a27ea43b360d88825db89f211c839a1d0937a9ba893e1b58f7e1bb86c284883b2a819b1d0ecca024a792a294a928a27da4a66bf987a6ce439b5c39772a6597850d2c3c225093b50bdc74a02f426744582f607789f24aa937a40c954e40c86d627c937a0d2a182428a2963518db2227843e8e583ce0728f924df82fa4318ffe4059022420927650995fe6f58b2e77b83b20e6a22a21682661dc545f36284290ecd5fe10f89360ec9ddea1e8ef22faa1fd099dac20998655509d0823ff926a6f984de4b852777439cf649ac78a924927649a8cbe32e94254dfc43e8e58d4622781ca40c86d67398df643190824b8e3723f0a37540cd37a24f89f2428a29631d9032824967e4b8892657595d26bf9d56acc83ba0cf9d92a779a0e76752e340ca09227c8c7659f871a4de893e4b883ba4ed871a4de893e1039d554b8d03282489f231d967e1c6937a24f9afe6c782fa351905636c8a024a792a24a9927a93d921a2279a9613788269888c863ff87d24238eee14e52ab22481dd37deae675542f707782f6445976e37d86d724489261b54df7224937a24f888237d83ba4aa93b675552ab0ee937a24fa31537dd5ca224937a24f976e6ce9afe24cc3c24ed46d72249d650bdc1de44588820bd873a224889e6f5a9966f242f71ce9116572889e6a541df0bd81de34d89f224c86d632798365aa95025518df6401c91224998a537de6ea4de893e42890060f0924640590223d293b65ab988250aa76a62d81da86298b29318df662b50073708db25ac98a60be8a024a889f693d83e643081863ff98ea321a4c634398e537dcdf640146d734d89f21b5893311989311b5dc7a60d8c9e4288dc256692aa1b5891224992e249146d74288dc21b5937a24f8a014aac71a4aa52e340a9d451b5d2a293d8ec650741df0bd937e4b8945e44581de8248db25af982e62698f2244886a1b582fa62f545f4b8937e8eb81df445982e07796ed4edd28e5f4537f0bd956e27c8476415a71e60da39644594864dea6ea24f937e3dc8f664ed962a58996714dfe6ea3d2937a24f90a24ed9d0e78c9dbe5e6a18a96a9e263ffa5a10bdc2f645e82f64b8d1164b8530334f908d4b8d3024df82fa4b8537f60d989a1c6937a24f90569c798f22448db24b653034459c7a60d90569c7937a24f955676f946673d42f70bd930234d913e4df95426089b12517a5a9550cd3644f9542634a99655198b1550d35e98c8d66ac99db54dfcd3644fa3ae824937e6089b2e34482ee0f08912325945f4288dc23b1537f34d913e31d937e624871a483a6f621a8c320a9827a0c798b264782fa079a1114dfd35e359895e74153030bd937e5cd972244582ee344937a24f905627c8c764c09b1e5179afe5d0967e249924a1c695415cdd1165bbd37a24f8d6642899266368dcea65a64262f537f824937e4de893e27396ee5c8d11660b56ef4459b3a6b794674e78912518c71a4a3537f82489f211b937a24f8d6621a911631d831e63c98be24482fa85e53034de905627c9b665178dce99189d944fcc3e9824c6f0cc83ba0bb8db27e783ed0bde6ea3d28c6e0bd911660ba6f63108c326079546609ab2a0be980d0bdcc6e9ba8f4a42890560ee81de9bd8bd23108c3255182f644f937e4c093af2c481e69d58cce9c45303644969e62d42f7929a9964eb41df27c846e4de893e9ba905636c91164c098f224481de197871a276886a62f82fa078d28e9f841df244911651894660ee8dde4288db2316989a2738f7e1b698da64ca4a60cf879a2c48bde47582e60bda7124b289f607781e2427886e44b923616aa24d4c0d11682498daa6592e384998bd31bd37a24f8c76359956e483a6f63108c320a995460c7954634d905631d8b322db8dc20bb937a24f8db25bb930e4c0a3ae4b8871a8718a3231b9b2a242928e96d56ef428a0924c0959b3b1a5a955bd37a24f8d6641591165179ade1c6956e4ed9b3955be0926c7955797fa5a9517c8ce2739b3a5cb9b1d3d4c1e63d453b74e789124a353af47798b661698ad4dfe3ae21a988e5a798814c3c33a98d923e6ca53036c591026c352e36b591026b4513f628969e6334d27275a53a35f957928ec86e3008a39332e4e604f4c0b330813d2f2c342ac843f30f089120fc492b24a80bd2e4d56e4df4b53082a81a9334b172f7a7d52aede8677d47a76158102104d13e) (ReplayFast.packedGroup 6 0x4f98c760c7917a9bd8dc234d8de227c90ae0f4843a05b9d5a5e2892624aab3286f951e77a818680f492b37880be1de81827b58b5a80d416f0f489f2417835a96e816e3419ed6230c87e1df443b4f9895210e892628092a24a989f649283e694896c206187ebacc992910ec43a630474b44387491e6cc763df474b98b917a36c989e73a97664f989261d29d120f0972e5859cfa21f9bb51d2d17a5d9a62e627843a73ea5ba073937eacc9d3110ed0ae3709599103c202a54434b077840e10e834a4439116338434b10e840e00181de1d2910e1cb91161c688827909dae0d29dfd1d2d10e1d2840e10e81de4459dae0be888277f8952249871a280929e4a8923a27d879a0f997d6061ab327ac479b227a95270481ce08084de1a79ebd1d2c006077872f443872d10ec892103c1de10e910e103443b10e8006077910e1cb911654d9b7d1cbd116750443b10ea12600181de443840e4458d9a7909d426ad94624e7443b8498006077910e10393e631d831e4459dae750843a249871a254a626948443b27c9d4277f871a96e924e11d820209d8f8e7af8f5e875440f4459941082cede42f4007077872e443820a3708006224840e99f8d99103c20a001889298ba6f69a08882443874292882520be9b021039d59094e4a22f48db20949b224aa91ba470a52a9aa91b29d69df232f8c2230a8c8277a8a32778425336c879a6cf834a6c04007082920e443822627c8466849800624a970a3664007443820a84993e608989f248384669bd8bd23708d361d08db2316a6820948bca1d2905e272835aa90887e714837e0f09f3a46e91c227d927246c92a20018ffe4d48c9632c98c2343991a28087ea2d48c3623099369ca9929001d3e636c9f3a47092d60f0a6f62f48dc234d82264238eee10e8e1a61480063404e1b38680f6aa5443b3be8f026af437f63d9d6a6fa961603d83b60da837e10e474b44393e631d831e2f4874236c90064aa9d5a7708d1227d83c295c8e1a4a896160cb80fa2809bda778893e1d28b5230d8f0a8739df277a8fc25144bcb4f9881a401a52296a833a46990f63ff923e27d8a2e0f98176061a6fa78a42534f98c760c7822627c946686f91c21e091b221f90c64a39005082d1164438742094820a790889276b834a2209dfd0d2c9120d2420b2248ce25c2820a2f2425365082ee08989f211d8c76849831ea679dad082c1ce08282514aadd5a77083c25f442531d09cc676b9ebe24881820be8bf6ab28251401d00663098de0d298f5366c9122499d692d6cb5a070472f077910e445a1261cb8d9aa61a62e46dc8825754d9b36c97d676b82fa2498d9a3389e4276b834254c843e07f9dfe10a8d7e3658ec649a4d9b10d8ce3220954d1cbd10e445a12636c8c7627c93e60c7872e3388de234d920e9bd8aa211996c25e79776344a572a21832e0ce8ffe5e2905e272887e42397261ce91b65ef8aca36287b67b5843a1ad885d338d3e636c89f2790994255b9dae0f08d12550a572325833a3ff9dfe4f5882335f99791cbd10e8498c760c793e627c90ae1cb920e37088222a884665dd970a21f80be5c9a4321e0a3fa127a1912a8e6f634d910e4f9913e45e8c4230c8aa20ee8d0235989fa3384d03630992a5a79919338c3ba36c83ee470924a7e04aa360c9b6a6d791026dc482337090ae20896c25669789208e6f634d8c7644f917a3108c322088d9a6374823208a632a6598c1208d8326da93ce6d7472f31d831e44393e64458db231689f25f5994276b8d1224992aa6df970a4edaace02f8ce20cb8d0277f872e9c290f697a8ffe49290d642392a622885621618a023c2858e8699eda7a79f522088aa233550939bd8dc234d8db2316913e45e8c4230ca4a257f83c24c38dde4d7992a637993674d8b1247592ca42490c14c3d8326da930e6c855ff63d8d666cf55d75dd978aa65971155bc9122499d65553ddae6dfa99677f55436df935e79054eb1b5939d2ddc36e091aafd292c7fa2dd8a4a9bb4007646813a34380fe001a66a30899352afcc0e34380fe3bc8a32a20a6722af5487a46917d519c92a7ab80bd007c0fa00754270f489be93553e70be91f54f5c9ca8a752ab0ee8d1224992a9087d04e376a75e0cf821d4f3c33a98d53b70f489be8a6537f061aaca92a4f5343e893e3d4533f3bc8abd407cd0e4cf501b40790194d9c1e629c8bea9d552ab5529b9a5f4528f3ff941d2f6d3462f6519b11da39543dcdb297a8f164e450ef17680261344f7f0be9c6937acd726e44ce735d8f391a9cbe21a94933022a05a06e439b1939f2619442671939cad077cc7607782660e689f2224937a9a090ee5538c760e68dea4288dc271387424de893e41590f63df8d2624c8ce6244892656a4ce70ee87424de893e4918ffe339960a571493353894ea249893143bc1de099a682224937a27c90a231d839a37a90ee3709c4e466954d339c3ba339519ba6190a28eb8d264f6a9964f950ef9a0937a27c90a231d839aa6193d64f3954e)) (q (ReplayFast.packedGroup 5 0x585836a36d91ae04fa51e3088c367ae98567a6473749ba6f64439dfa64f9e3e1d089420ce83c22448a024a892a627d924a9a4a52604f8c367a6470f43f98369bd970a98b8dc2443926e02f81821ca8bd264f9daa0ba8bb25199e9a4718c363cd92ee04f9eba36da9f11b5eafa92b4633443811a001874a44586d610e86323298d9a99682da79097d6a82888277f87362508a02007929e3549f7518cd11610ea8b2288a65a0b690263728dee79097d6650870e4e18a467a780fa347895277f886a18ca5a1254c9120f089425d08b6a4688d524a2a0168499dad1b5c6d649b91164de893e78e87420f0891228092a227da69204d813d1d2c006aaf87491cdc7362279c1124acede341474b32786d74459ec1046d10e04643bf220993907dc9121b5411b45e81f600183be445968637b9ec25a69eb29968db60b6aabe79089127ce91ba27d927a4a8870e0d0889e10f8ca6a82830a2209c120f3811a0449dfe7d1893e1e28a02209851e7de470f7ac8db699682da7ce89f64a891c249291ba49e8912a2c80aa4098dca34a8c66650874a76ba82a1c382c677f905e423902e2b18a611d2c86a77f9742250a622280836a147888e704470f250953d0efc1f6001843a04f8db64de89d227c8c9e2ae893e60da126445956e7699e3a74e878a1c6801e0ef8a011b5c926758443b42881a10efd29e0ba927a64e843a20941f700194da2cc8dee04d83be3198d2a4e18dc6409a8b25a18a56aafa1269688d9618c889e10f950e22081f518cd0aa996902634a8c66a0a9fb60b19f026e38ed2423443b13782532279c0907dcdee27c89de094a9b607da23a581959e137952d0efc7a27b0437f30094810d2cf56aca4337375a729094c252770894673e4253254894274441e306497c5077c632819416f30080fea20401f24481e1001c34a00181de007910e0cd816ea61a6f60df871a9a08d9a0ef82fa46d888209443bf27c89e66c0977656481d23309d963088f8e0869da23d7a1610dfdae273aa9962209cf90cdc89205bd20e27c84662a8920e27c846640a886a43f910e424401f0d28006077a1261d2871a443917a98ba6f62f48dc236c93e605b8d9a10e892a1b5801e63d89464b6401f36c93e61c38d9a0df8a024a892a627da4f6492939e0f997d2507939297a836a58b83be4008336007437f0d68d9a24f894621f837d1b5cd9a77086d64aa492b36698c253a9d691c3cd9a5dd870e5e7443b366881a401972e2f2979d05be62e) (ReplayFast.packedGroup 2 0x2e543e707d8dc29bd8d360ba8a024a892a627d924a0f9836a061822a03e813e7b38c369688d0693f9666374494307d926e62e9d62754958e0f0833a28092a24a989f6492a692949813e30d9d851c3c70e60d926e98ba6f61cd886a1d2c87e44381f62f4993e78f9daa70383c270c80f6))) (q (ReplayFast.packedGroup 1 0x9ba90a2183893e108841a1098f4a551831e07d89421d083e651698ee63598961e28a02491929e405927a4a292f22cb882680588ca64b8676) (ReplayFast.packedGroup 0 0x106d10e76a43e79a0870e49ba6f62f4a62e4838dee1cd9056540937a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,22315549),(2,2051487102957728377993),(3,7825802242117799),(4,5378642594998538279),(5,16104159270543),(6,2273100658525699920039),(7,849723348786400475668),(23,34291150495),(33,2678969353654309),(38,14592727393421),(47,88108),(49,4087232486191633),(51,233),(53,4439367835569164935),(59,105667),(65,9291426235685385),(68,3500503712831706249),(69,7472923698868871),(70,21378662941),(72,25814925356),(77,130765),(78,13766483845257),(79,28507678796),(80,32808217236),(83,1948551218563944980),(86,25682068111),(88,2309849961116699009165),(89,13423693340815),(91,4902630614204955153),(92,27702433451),(94,130780),(95,23376993233428),(104,128213),(105,2041829659807357146244),(111,7189451021032068),(112,27425579149),(114,8986882762952871),(119,5639134906440229),(120,2069715346704102072333),(125,3825609158015875613),(126,469829719989945189635007108),(130,2347049764682007678618),(132,58820189),(134,14179607584911),(135,2290930479854796317),(136,28639590047),(148,7895888437487656),(152,51207214),(153,46224548),(154,16452050296461),(155,23795670665),(156,16452051345033),(174,25028539209253),(176,14534585141962771),(181,23932512403),(189,23802499628),(191,4973807084423358980),(192,4974933056136686084),(195,1750639124755791386),(196,3970782161138707109),(199,28501422229),(202,19246962976785),(205,7444245411029359130),(209,28639849108),(210,4474267034227220),(211,25954172462),(212,6838365632402564),(213,13286660980776),(218,37587527688),(221,14596634151561),(223,1533938092928676369),(227,11565176787588),(228,14321487286926),(230,8210351870268584),(234,8670639495398041),(236,8988677133917858),(239,7895892464019480),(243,11016496292491),(246,34274623647),(249,2079084175277801112093),(252,1626309079712109711892),(254,55673428),(256,3681141655940962948),(257,19662099985430),(258,28604360310289),(259,14250072158865),(260,22620525571080),(262,8951423220875828),(266,11016497343630),(267,2346777856274084167208),(268,3429327725530789010),(269,12874072011409),(270,130773),(272,13288402138265),(277,8530729333014690),(296,11842739051140),(297,17486885510315),(298,20075359784997),(299,10280715587439108),(300,10280715588487684),(301,24337795628),(304,969752721797568010761),(305,219929),(306,12392635386500),(307,15692245061797),(308,15691170269828),(309,15692244011652),(310,15692245060228),(312,10347922430381574),(313,16447085301389),(314,10281059184822788),(315,4826937134428694),(316,10351222040579590),(318,12530342776454),(319,15829952975015),(320,15828877659782),(321,20080732949013),(322,34142454300),(324,1626309649891054342685),(348,16035843758245),(360,10488934797694474),(361,15487026937497),(362,10492233332577802),(363,10492233063878159),(364,10492234943714826),(366,4151345467640072843),(372,7754676517020300),(373,17273598859435),(374,16103756617354),(375,16105367230090),(376,16105367754378),(378,7330466882428973),(379,17209580414122),(380,23667496076),(381,14680278366460442),(387,65653473),(396,30106485277),(402,23666968716),(410,8385997507206191),(422,5443132182320927758),(423,5443132182185135118),(425,3805351367162385),(435,16034633436815),(437,7261060746520208),(440,13147877744262),(441,32128192679),(442,32122162831),(445,16380783058595),(453,19664387989023),(459,17484857508398),(466,161270676311065306251885386414609),(475,13149222293648),(484,9575652813709838),(485,11841933744778),(486,3248724269231258133),(487,21053289293333),(488,14581570246685),(489,1588087257248838166),(490,12806297577106),(491,16655125670067),(492,16654588274322),(493,28368791731),(494,1750498386051349014),(506,8949701486876696),(508,938299795181423119),(510,27971127436),(511,23801450149),(512,32931145365),(516,34154072750),(520,125083),(521,21311373730854),(522,8949980942916654),(524,10915891057019926),(527,64317079),(528,31319215759),(530,17277631692471),(531,23380213668425),(534,8174891275718697),(537,20493313791503),(539,19526681647645),(542,5845323887116),(554,13080635955259),(556,23666968621),(560,13218747866256),(562,11052161512006698),(563,34290103983),(568,1984368424414622225),(569,524930602805904386298886),(570,2001149307240846345),(571,4006951489215751851),(572,27418237575),(573,25550480554),(574,5660817893912503325),(586,4439967002313991318),(588,7191378387868297),(589,13833995626641),(590,1102436881185352412123286),(611,2346777077257332342296),(616,7367090867868804),(620,64309897),(621,2290928621338243601),(634,4758337853920645636),(637,213789),(639,219935),(653,11688164568896585),(654,711516777111545455112),(655,11406619797654020),(656,22276404709925),(657,55941833),(658,1144938034923066742097036),(659,13288406335633),(660,8072368135432852),(662,15696548434117),(663,965210180318542752126984),(664,15695473642116),(665,15696547383940),(666,30253357764),(671,28398203977245),(674,8670639898832007),(676,2198916836179791387780),(678,8424898512916102),(684,4088545417140809),(685,5911824375046506504),(687,1533938092931824145),(689,4439755275991616150),(690,4439755275993715350),(692,2273154701721233337481),(696,32132126375),(698,11970669802986004),(701,31329689737),(703,14320680929416),(704,4187236143350227080),(707,13079693835915),(709,22967089928718),(710,1071499418283345197590),(714,66962113),(715,8988675652027554),(717,3848347209169083053069),(719,1966422125421795850),(721,3283766948358286364),(722,7659361836674353164),(723,11688644665709068),(725,23667754636),(727,16867739141282),(731,8670227448565957),(732,4902736579635454472),(733,352252385969729494486747719697),(734,29581739660),(735,199467),(738,2290928897293041177),(739,11759150178276422),(740,7931629033045144),(742,10106652781723153),(743,5156593958729039374),(744,3699591022661129),(749,34279874207),(750,32130567823),(751,62496963),(752,15829280312975),(753,16383207119502),(755,16383071587470),(757,8626016485650961),(758,28600344550989),(761,11759152459977801),(766,6677217972756),(770,1959032768863326190097),(775,27836912270),(777,378279023623945672988680),(785,4476813809827357),(792,3091922545385173437460),(795,5849216727577),(799,32004726832),(801,11970670340647444),(802,11970670339852308),(804,6802769751070760),(807,66942623),(808,3284965267565465116),(809,55929497),(810,16796599290004),(811,8600133716494996),(816,2713463574772241),(817,9997656972077073),(818,7931355635427404),(820,32002907849),(821,7786378383466204182),(822,64082119),(825,17211874720426),(826,59088589),(828,7928874739770500),(830,16105367230093),(831,17557083487415),(837,3826102565609973824),(841,8989225001770658),(843,29583829657),(850,31193095740),(853,2263913103353794081429),(854,30250202778),(857,5849485163033),(858,1750392832935080982),(890,8670571583607446),(893,2069320301528942140967),(894,24202299093072),(896,30254925464),(897,30256771280),(898,15490927663776),(899,30256771232),(900,30256767136),(901,30255718560),(903,9857678894709273),(904,66945723),(905,13689750181400079),(907,22279223282185),(908,276136600307031751799606276),(918,460276575888292072804394122),(929,22859012653),(930,12184992418948),(945,65648757),(947,14389796225677),(948,8213862748890262),(953,1750639123141246489),(957,12680200686454824),(961,8530729726726818),(965,174873),(966,1967161272925441551),(972,17273598334602),(973,30256766665),(975,3824198903642761244),(977,4087720769235988),(979,3176173414194881038),(980,2356472129820057943578),(984,2291069634507192857),(987,8812269935353514),(995,34154060974),(996,16448965138058),(997,32126883471),(998,8389849023282224),(1000,10281332988987913),(1001,1750498178957590033),(1016,4475982331013661),(1018,17556413734078),(1021,2784864855931409),(1022,33619044018),(1026,7931148401453193),(1027,14388858017933),(1028,7009926146103710212),(1030,617735023500759576084305058),(1031,1533938090377750545),(1036,230697747957693179908876685844),(1037,32124522121),(1038,7367300252774537),(1039,4583551040603061791),(1041,3248514064563375236),(1042,15487835401887),(1048,17556665624210),(1049,34286171823),(1051,4169151857939541654),(1068,3418389980396057),(1070,8847113526539938),(1071,2347050046295766572186),(1073,244),(1077,221977),(1082,13449173917031486),(1083,4223403268374352037),(1085,5850289943062),(1086,34291182782),(1087,59078325),(1088,2996110820129305),(1089,3417148868538897),(1094,7009925527627107332),(1095,207629),(1096,7081983121665035268),(1097,7154040715702963204),(1098,203559),(1099,7298155903778819076),(1100,7366751707811981),(1101,1749582213826227220),(1102,23667744395),(1103,30255717009),(1106,203529),(1107,207625),(1108,9330740770671108),(1110,201485),(1112,46221452),(1113,199439),(1116,207631),(1120,217873),(1121,1984685499427855368),(1122,7498148007314492438),(1123,4472477100292633),(1125,203541),(1126,4601566138008940688),(1127,28506688165),(1130,4512127327262556319),(1132,215893),(1135,4060607311704833176),(1138,4474264344095261),(1139,221981),(1140,16042560671909),(1144,19731230259248),(1145,221983),(1147,201509),(1148,130785),(1149,4582000870678620181),(1151,6768205724679711),(1152,3665026206672904),(1154,59081361),(1155,115360),(1158,215849),(1159,217897),(1160,221993),(1161,59091616),(1162,65661153),(1164,16035842445477),(1166,211759),(1168,171823),(1169,66971873),(1170,215833),(1171,25146769567),(1173,16861283575442),(1174,27432946341),(1175,2092913033848825864),(1176,3537095112298625074),(1178,548644595755258077800980),(1179,28491950096),(1181,13217941762704),(1182,211767),(1184,24202295917081),(1186,211771),(1188,1750638916982816281),(1189,1750498385116020253),(1190,208745),(1195,7927568107846684),(1197,201541),(1198,203589),(1199,2051487104606995819654),(1200,4087236653235737),(1201,32123213455),(1208,31182059558),(1209,8422282870464655),(1210,213837),(1211,217933),(1212,211791),(1213,595841864647958121852769412),(1214,8737992228369),(1215,217935),(1216,33081643209),(1220,211839),(1222,2236207379969595496098),(1224,7444104811786046486),(1225,8107689534115479),(1226,20217631100425),(1227,4295601049061874729),(1228,6556823552086183),(1229,9857472736277000),(1230,1750498178957590045),(1231,5911824443227787784),(1235,1206513731101948720733727),(1237,3416945931858452),(1238,4087720777101844),(1240,17278170400908),(1241,2356472129819521072666),(1242,16934844337302),(1244,66944183),(1245,6026877271229082641),(1246,130750),(1248,5066204208534424598),(1250,34142510222),(1251,4439367835577029255),(1252,11969020128410137),(1253,2291915846417923609),(1254,59091664),(1256,159786306414064146735172612),(1257,3100489519739412),(1259,1206513730503195508882970),(1260,8809381025897114),(1261,4041993539637031062),(1263,23130097804),(1272,1125706402024213857197582),(1273,4582000870678608405),(1276,31322889383),(1280,125131),(1282,22280832846357),(1284,5840366359381545476),(1287,23380213643801),(1288,7049264363806857),(1289,17205013863071),(1291,3519574730978107913),(1292,11978432912009),(1294,28103220877),(1299,15490522110117),(1301,20217631886863),(1303,14521326185614),(1306,3717098084220822031),(1307,2002345645007969798),(1309,2254039801739206746124),(1311,4088064381053469),(1313,4921596025857937928),(1318,3681984076846471689),(1324,1660425014953128468),(1326,1996074744839839223940),(1330,31320001156),(1331,16791486152757),(1332,30252827289),(1333,119525),(1335,11360360534662),(1337,16799550508174),(1339,10489553272985098),(1341,15828877396617),(1342,11360360537737),(1343,8424893404237449),(1344,34284603039),(1348,13766486204553),(1349,181017),(1354,4185192348230111782),(1358,9856644067895313),(1361,66962101),(1362,9857682921242137),(1364,785430348292074779144),(1365,11422939673),(1366,23666968636),(1367,12117758003340),(1368,15966579744788),(1369,1201255331172660982395537),(1371,4041781941740272157),(1374,15487425393817),(1377,842151875548788106213913),(1378,523173590245163783388996234),(1381,4582844745842440717),(1384,7048439057683078),(1385,3176173276195987983),(1387,2261386575766258738196),(1392,3212766662235806251),(1394,17546996429457),(1395,7472301440264725),(1399,25950495276),(1401,1958819979967973046805),(1404,8597240910524981),(1406,1570500051329181030408),(1408,6765932865154064),(1413,849632958894326690321),(1414,3284965681361872927),(1415,2641169367134261504024),(1421,7259960962522765),(1425,3751928134525803025),(1426,4403444866954113170),(1432,17199233569924),(1434,7330053753970733),(1435,31332584085),(1436,31467340962),(1437,3068087012243036686),(1438,5119507910001701913),(1440,5173551107818142234),(1442,10281058110280196),(1443,30252827281),(1444,7259960828305030),(1445,5215341765757500),(1449,16042565928098),(1454,14592727393417),(1459,49903282),(1470,861134083227851738336293),(1477,66945695),(1482,5588619562386745881),(1484,23376050819604),(1486,59087520),(1487,3681702601197380137),(1488,19253279076884),(1489,1659404186856728584),(1491,3418735596812817),(1494,1750498386057641501),(1495,2995972839059985),(1499,66942639),(1502,4582214040905596432),(1504,20080727443981),(1508,7190413071374861),(1515,30253596313),(1522,3418389583510041),(1524,9998210895723034),(1528,17486880018094),(1538,19734309122580),(1549,66936479),(1550,25144677932),(1558,29220562311753),(1559,3736063566748918414),(1560,17205419652247),(1561,1389292250501490705),(1562,23380216818196),(1563,1750496666051164689),(1564,25953123985),(1565,15696548432533),(1566,2901257903689260886557),(1567,3357094072058727044),(1608,6803458830196397),(1618,1059768731788789327904808),(1640,66945713),(1641,17478126427164),(1642,47270111824),(1643,3825179865969351708),(1644,27418237485),(1645,2289766986495570449),(1646,8035324033845892),(1647,7262022815260301),(1648,4402456951055794229),(1649,8671327487609476),(1650,2887238926039522824),(1686,678001282580428331282872857),(1695,215863),(1696,12392635386505),(1698,8948810273545256),(1703,1533938089839831048),(1704,4582918419585228352),(1705,109237),(1706,59091609),(1707,11759150178277958),(1708,2093335253306593809),(1710,10002063475094548),(1712,155),(1713,9998691795745297),(1724,24202297252425),(1760,10106032023692310),(1761,7367647746415268),(1762,16860476164749),(1763,17005177570466),(1764,8670227180917398),(1765,17547939893415),(1766,146201),(1767,29707280525),(1768,19662099985433),(1769,23124058253),(1797,16042700419222),(1798,17281662946454),(1799,1588048768432087560),(1800,34274628767),(1801,2345985215510822804511),(1802,100000),(1803,49903274),(1805,3357022184479157812),(1806,63553731),(1807,9893142582298644),(1808,8949636517884980),(1809,24204365989),(1810,114883),(1811,8811378325157022),(1812,29042241183),(1813,1173118641306393655828),(1814,213),(1815,22860087341),(1816,4088064373964313),(1817,24204364420),(1818,3825397648589872149),(1820,3825607230377703957),(1821,16039070225028),(1822,66940575),(1823,28501420679),(1824,6802976686496792),(1825,4294123575326563882),(1826,14538715573272081),(1827,19662107340319),(1828,14592728181383),(1829,38401764895),(1830,7984500744212),(1831,174925),(1832,11704359477805),(1833,28501427861),(1834,9857678891561489),(1836,4156024447329311),(1837,2079664646142489),(1838,1059473041406003483000349),(1839,4042485225194797071),(1866,1626273051327407073293),(1928,16382399448718),(1943,12875145753233),(1952,14183645102673),(1954,15420595675727),(1960,17483251630676),(1962,28503222348),(1969,15143294555789),(1977,12117487992877),(1983,5921439235773062),(1984,17279518606498),(1985,32791930933),(1993,16035841395341),(1995,15490524457101),(1996,25953132195),(1999,15964967063597),(2001,12806297577109),(2002,1443935713211720200),(2012,16039071025805),(2019,117445),(2022,7472304401721390),(2027,8988395128314027),(2034,16796599294612),(2037,3417152627159572),(2038,1750639125022396953),(2041,12117487982637),(2044,34289608370),(2048,8177645567419016),(2050,16042292241063),(2051,14252499091089),(2053,5660817893913029149),(2054,59093152),(2058,12874072276622),(2067,1144955796130354849916940),(2070,13766481745545),(2076,23665383469),(2077,6274522591290413),(2084,66942647),(2088,2208609392785905769614),(2091,32808217284),(2097,6768202503454263),(2100,16447354001037),(2104,23128252557),(2118,1025597568283200200196),(2121,181),(2122,16039741299332),(2144,34276717206),(2146,1984368699292531217),(2149,16791486146613),(2150,62496928),(2152,8986884915424918),(2168,16040144767620),(2173,1913118077396995599),(2181,12254120585269),(2184,4186670233081126953),(2191,28507736741),(2192,13217241003549),(2194,23129574037),(2213,66974958),(2216,3699789372880132742),(2222,8670639898856598),(2223,59081369),(2225,30659676804),(2232,32004743228),(2233,13080365923373),(2239,2995972839059976),(2245,1173121464749014554),(2259,4439684908055106198),(2260,6677218756628),(2277,34273575071),(2283,66940591),(2294,12393307523721),(2297,4402421487757457456),(2304,17486880005263),(2313,16654588274309),(2337,8178677567555720),(2338,1533409364335669777),(2339,12599194104974),(2341,3418735993172502),(2344,8949636802314815),(2345,19662508932637),(2347,25543124622),(2350,65645237),(2352,64075963),(2353,59087561),(2355,15489718391438),(2356,16383207117454),(2358,13081845258906),(2359,16447756654218),(2361,30255718093),(2364,3826243522003241536),(2365,213845),(2366,181077),(2368,12389946041485),(2369,32936921749),(2371,16454879108267),(2372,12186336434820),(2375,217929),(2378,211743),(2379,147217),(2380,10351220562611727),(2382,30256742041),(2383,12393570708109),(2384,26488166565),(2385,203557),(2386,26486067365),(2388,26488164517),(2389,199463),(2390,213819),(2391,32928518309),(2395,5388629661773728772),(2397,16455287541928),(2398,28507736708),(2399,19662099986969),(2400,22280833894933),(2402,66945719),(2403,8423450695245967),(2404,25145463962),(2405,30256742553),(2406,28389479834662),(2407,22969371630153),(2408,65661133),(2410,7982882241049),(2411,7982875949593),(2413,9998691797842457),(2414,25146769038),(2416,16448427479207),(2417,2994939356789273),(2418,11547631627283976),(2420,10915271640109599),(2422,128205),(2423,24202299088921),(2424,3465321199099471912),(2425,4829585862192536068),(2427,5138261802572352534),(2428,19662106279450),(2431,117),(2433,13215790082704),(2435,32931145362),(2436,2033040290787992373393),(2438,32935873173),(2439,4902701257823887886),(2443,59063961),(2447,16039743163012),(2451,171801),(2452,19253272785428),(2454,109204),(2455,109077),(2456,65648853),(2457,30256767177),(2459,34291155639),(2463,112827),(2464,115387),(2466,7982875423254),(2467,849867391540517940244),(2468,9997661133616145),(2470,3176385745946435113),(2471,3176385745946169873),(2473,10281058111080964),(2474,14536653850295825),(2477,11759150178275854),(2478,32802965644),(2479,12528158519831),(2480,3536461789303968276),(2483,27835847313),(2484,1659510224232135193),(2485,1755652461492973095444),(2486,19657938711054),(2489,13081841052814),(2490,130798),(2493,115408),(2495,22967089928777),(2497,1088251226483723187340442),(2498,4087720776577558),(2499,171807),(2501,66944187),(2503,34290103967),(2504,7047339143139972),(2505,16864778488461),(2507,16454879106703),(2508,8951012270366371),(2510,8706511870202504),(2512,11839114910340),(2513,16864779538629),(2514,1588262008191202329),(2516,2273262788112292355734),(2518,19662099986966),(2519,19670830431773),(2520,23450401652253),(2521,960764735757185739293),(2522,4602202692574348450),(2523,3419213677212177),(2524,2994939625224729),(2526,11760318409382470),(2527,10068163423644689),(2528,4830535838628321796),(2530,23380216818244),(2531,66945697),(2532,5922471102454409),(2534,159513),(2537,9894925791159318),(2538,16103756617357),(2539,9857682921239062),(2540,1750498732070416918),(2543,8949346196026908),(2544,6415946446025239),(2545,8527493062551195),(2546,13081846046381),(2550,14038137640073),(2551,8424486197076111),(2552,9998691797842452),(2554,384448640364048011400739828758),(2556,13287999749779),(2557,15143297181875),(2559,10316036593176070),(2560,11978433175173),(2561,13288003944081),(2563,7259957204163206),(2564,73151932385824941552922666848494088),(2569,29712021162),(2571,4403268670215775896),(2572,13080902530100),(2573,16454885153966),(2576,27417975433),(2577,1173121465285885465),(2578,1750498317336067606),(2580,3416945937627673),(2581,17556400856738),(2582,22962928639502),(2583,16448965138603),(2584,16448965925035),(2585,3427665659994854924),(2586,59093200),(2588,3068228997557279244),(2589,11979107934351),(2591,6555502685743661),(2593,4087445900257821),(2594,66945711),(2595,2994457515145753),(2596,3418735999990297),(2597,3418735597337113),(2599,3418735590519318),(2600,7048441742037636),(2601,46226083),(2602,32927468164),(2603,31328406153),(2604,109252),(2605,16860746704530),(2606,10280714513697293),(2607,14321487269511),(2608,10280714513697289),(2609,17486879227569),(2610,7258857692533897),(2611,55323175504),(2613,7258857692535430),(2614,62766766),(2615,10351839440555529),(2616,3284542377976165928),(2617,20218434833935),(2618,14037734197265),(2619,16447352950406),(2620,2346201817042747686455),(2621,4512232880379357354),(2622,8952246238990364),(2623,5279768801946375172),(2624,34288009915),(2625,16035036089990),(2626,12530342776457),(2627,15828877659785),(2628,12530342776463),(2629,16448428265639),(2632,2346092744527199895056),(2633,8385998717784711),(2634,16036109831814),(2635,15418974878869),(2636,4204719950711295108),(2637,13217933890093),(2638,665327331016819347974),(2639,5280754788997532676),(2640,15691170269833),(2641,19662107328025),(2642,16036111405223),(2644,12871922950798),(2646,16034767653517),(2648,5922471102452356),(2649,33603536538),(2651,14179607584389),(2652,29976239749),(2653,4583551327031819807),(2654,55860046416),(2656,4530145099213014178),(2657,59060881),(2658,1206513730503195504684046),(2659,34288008375),(2664,16864779537037),(2665,595841864647957296680346758),(2666,5921439236297348),(2667,12113438595601),(2668,2106899606564699736713),(2669,4006810749039628455),(2671,30645766805),(2672,28507738309),(2673,6132957785691273),(2675,2051487103507484191878),(2676,16860475116173),(2677,4583551739885551135),(2680,16383071298190),(2682,1206513730503194569358874),(2683,5174431337616544794),(2685,137993),(2687,15489718126728),(2688,3464897048527253521),(2692,17553177796269),(2694,27836897937),(2695,9997661137811994),(2696,11704364718605),(2697,3098358543817736),(2700,49903267),(2701,4583128694715855381),(2702,3100492473055769),(2703,3158617650145859720),(2704,16930540701334),(2705,8949346196012572),(2706,17548612034221),(2708,7191381596742208),(2710,2994733466794521),(2712,7261191864614940),(2714,1774244235685871770653),(2715,1903479960779104483869),(2716,19662106279453),(2717,1750391595587616281),(2718,7442766773364734481),(2719,3027142627265470812689),(2720,4582425417591062586),(2721,7895069034315793),(2723,8950048834748468),(2724,28367743155),(2727,66968763),(2728,4583128826527383071),(2729,17480554693136),(2731,13216057163830),(2732,8950049103183926),(2735,109243),(2736,2671062639776643596),(2737,10488934797694479),(2742,9293627406424585),(2743,19661703626254),(2744,16861284100275),(2746,16035841395332),(2748,28507685469),(2749,1995605454032688198280),(2751,9998206727893516),(2754,30256738961),(2755,30256763537),(2756,19662106279438),(2762,3876132708717076),(2764,105147),(2766,11406962991569417),(2768,3608941878620525188)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32100,get4 s32100 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32100 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4c9e3e2282a2614c3cfc28fb52f70af91254b6e8fa66352d7431902a3b29f26aba813200c92cb1248f2e59c52bf3b284a54aacfde91352a73f38fd691552a337b92f54a7cbb202f528f724850149cceda3415247024a96148fd0c620291d1478d94e34996d1474e55237390c6433a9d24d851c7423905e22845f388f8ada4e6413319485f1035c13204e8d4603551bfa2a90c5004cb7e004401b3b5908a00651b7186a4552b3c0d2022828a2b3517b0e8a28d1b2c6ca4fc50bf2aa808542eca9e2a99f72911509f12490ba3cc5093424a3f23e7a3f5424cfce3eea45d374c08a0a1838d1cec6ae1ce8dd29008eda9c7506718e86ae3cb90ed402caf64024c93161877e2848c91414c6ae3cb902d40fc0b608e81ed40bc63e9ea501b1628ed61a8a90d402caf23df813a41e80d5159ceca15994fd401caf23a146ef1bb842650c50030188146ab6a9f60664ffb0e884753e6c06aa3f89252bbc8563414acf0e381322b38aee4af4f7f022828aa4c4f6f1468f4f38991ea12a4e873b2857e4744e1b0a88c55383d6ca5f780fa664401b41e8019375c14608a8195374cbae9cb4d9f7989e7628c9e51366d03e79f898a7754d97022a9a9258ea62692495b258a7be68c895a6814cb31798781258da1a6928972682494732c8d96251896268c4d97675894e67a4ce33388f563d699dd2ffde8a7a48bfe7a94d5730397b1354d6b663e80fe6124d2707481d66774d030bc8d122ba4cef28c9a1d338d9ea3d79a6d320cc82686897e6924cb36769a1a25e9a49325ca6e6ab4c83259894a68c4c0b2539701300d73e6fc4be32f89e662529e292f8c96625f9e052f2c3c6a7b4bbfa5d9b392ecce868a34617185a219077e28e077a2192e5c08aad04b6b2d398ad2d6dd7228c9d6d2d4c00606081925e94b3f8c4a0ee17fa3c12c9cb263db416f1cf816d2c5cf562c54aff2bf971e04097a12bfc0fa03d9bed2aecf5a3d59d192a8ea827824a934928e1d235d06642b85b62354a63208a4d912fc4be02f48d7406a4c1078c18207841630708dc6058459f427859e2354a5736c8db604f4a039f280bd27cd42240249e703e80fe61449a302889a1276cbbe2a449cf39f9411257c1462cf495709fa7dd254ccee4c949432f8aa79249c06a5a249134148ff920ccdb24e446e303686e11d9c3fa690474b028a1291cec6c609fa58d1cdcb32a04471b0e78d5518ccd129d2460f1ef96f9106cc2e98443bf3d395a608d99c90c4d27a20c4253950944d050c34210f83ce562411b1d980bd007ca2628a9e21001c11a09480060078882409905e34d89f2050a0ae02a92264e6908e1198c3e98f401f09480066aa801d07dc9568c5401f094800636e8c6634d8de204689f2483a6f6409a65aa2c8b92007846659280aa10e88a244f8c320a982ca2989c760688e3642b90be278a4a23e68fd63eea469007cdba34d89f2489939a2e4846644f82920a983124584007094811a00183be34d920e9bd905e21a888237089f21cd84662e4913e30c813e00781f6106892662e9daa7669d860cc8966967a70e9d6441b44383ba64f9daa7a683320baa68d07dc3ba8eba092428895e1ce81f69b48951007d82a6be82ea250a3ae82493726b69b3624f871a00743bf094811a0018632183a98649b83be106874a22481f51d2e9861d2926d106d0fe1d28926106474baa887420ee910e8c59df90efe98649b87420ee8dc237889f24de90a222483be1d289da71381f6349a31657d474b0ef90a25db874a249a5da3029ce11d2c7420ee874a8c59cf11d2ccc27aa460f250a98649b8742541950a27c937a9ba90a2349860e3d289da6b69246405a76a6dba18a7aa4633094a6f6370920e34d811a00189f21cd84662e4913e30c813e1d2a6f62f4910e18c89ceaa89dfa64f9e3e7a69eba0cf891234787a69b49c0e2239da9273e6ea55183be3d281f627398d6645992e929a70e9bf49cf0ee9ba29b491de761985a766463343f90ae273aaa264f863276a49cf0ee90560ef976e2548632257d91664b936662549537619d9a4d99ce11d2cd3627c920e119913e04fa6f630c8dc22e4982a6db874a250d10e6de474b6d68d1e9ba95463d29a5a993a6fd1cec94a2579d091cdcd9e36d8e0e38191be04f43bf24f894a255a71676e42530468006094911684983be220874a10e902621f83ba37289f24439dae6509c12249873a1cda4c2a75474b10e87490efd1168499da66dd89260ee910e7b0937a24f89ce74e871a0ef87374789ba1094c006046a126094911610ea65a27c874a40f8736aaf89e24439f4676b9dfe790878a0e5a2751cdc43a1d2903e27c846eaaf956e278a281094c9f20949ea21cd4253445a1264de893e2509da66dd9df624983ba8c5873a0944943445831e27c846e7699b7677d993a24983baa8ea3160ba8d1e3f588a27a58f0a861474b4439b7d1cdd10e7b0470f23da7c62404633249a6d10f9ca822bf411b001811a18c9c5a9bda62e49b83e671e886a9a08749) (ReplayFast.packedGroup 6 0x1cb8c4d1e5caf240e46eb3a8835f1baa949049c35e04990922c9879615392d51e5c1260d790922c9955a1e585621b48f911e5cee21b484a51e0c3a29e447631538af2024a8a10d7c35e15481251baced6a4180e624e435f049835e1a886ea3b88f9212946eb3c981260d786a21238ed6210901aa41a94a007802203980e241790c653596a61e0902641fa00a35b8d722b294b9110cf9e7ff438311ba28d0d7c1260d7865615083821ae8ee2140802246f435f1d8930e04985521d88442191a30e17981260e08ee240d86ba1409ffa1df88f20d78b321baa4562d8853242fa4450e0c3823c9478337396a51d8c0ce1d88fc2284a2891bacee214086ea2c78f8d110c12611086ba15487751d8c0ce1d882963f2476304984421cec6ba154877d1a2c0065b244430338f250d7c55a21086baa45a9060d780e6269829623c8442422a1a1110c8123e38c1e95d438304988420078ed612394d67c0967233990cd098c15e0a0a7d9070c15e1908795049d042049944e4b8412751381263f282a64a7412711081c2049826215a876247442631d88781049c1c251384423f28f2604981f31ce8f95049cf261ab877a18e85e64148fca14381f2049a45683aa15e8c3945201da8ba47e911e453826251641273c986ae1de863a17990523f2850e3f0a15a839a30a051978201d91fa447914e0989ff60e0812606743832cc8b423868ade9104263051822aab6819e2a78b3231541f33c982624b28eb607ca45683aa15e8c39452030a7fea2e41f33f0a15a839a30a030a7fe5e041271439f0e7c4a15a839939e257a28a08a868a912847611c9ff690d81260d083a63148ba63418eda43c84a5070c44251f944e11081c207c87621d596363f28bae3c941f307081560e0944e110850e07ca30e3f28f2650e8bae25592e69118c522cc85e643e415b19c815a90e41f3110944e0708fc205581f20e0c6461e541f314393868c28fca3c9943a2558bae48fa441070d44e110838285781c21d8937d070c50e8efa4563afa53248192b607c856e1919ffa0708b3238ba4464038fc907cc50e8efa4563afa532485929a484917248191ee19d80c28c394523f28ef68ef81523148c562e08b6207ca4460ff8bb212a4383110856a513844214383823f093868eea15a3e8a3090e0c50e5208ebe16083827f18f1a7d054831609ff551fc56a195545b1609ff9513c586110427709da28d504c2a68a353d790e9363056a28d4c3c28e8a352a73b28bae943523f2cc8c5243eca9e021507b5d580065b44fa338991ea3e8444311090430338b274a9930e8fc4ad341e908a0e38ad20354443110923e11093622c9876a43190fa41089b24208b014d8d0c6957844343e8b2611086564d8876a1d39412976ab3242a8f2a17893d62b7a059508c83e34154132c993621da90fa3158a120d594822bc9421474d1d202f5043954904288f50fb43e90c54d8c0be2c98442474ca120774f2b35e93612c9cf2a12290c63aa902a4749c4695484d618e80320248b2643e82a6420929f8a28fc28a34c4f749910a7484b271df90fa31394ea2d79f022c950fb4208fc93cad0c63ff90fa40a90263ca92da05e8dce4a780066fe9bf26fd9bc2301947d4a7d98e44599993cad0c642093660a69421374dd161379dc9110c4424148dd20a59459374c44218f87830708dce99f9ec5110c4420a387821da929d1e0c4420a1828e0a58782179864606b94824b690a243190ce3728fcaa6892da0a1828e08994d69baa5762a79f7e88da21a8a180baa4e47835048443536808a1e095061d39ac2374a9aa50c8a061104dd31e095061d38dd20d58a0e4de8f29374d50666890c65368782541874e19180ce3f28f26374907642197e2a368d065139eed536c78254186464f5d4da28483553cad3d63ca55071e0864643ed5061df950e03390f9541c77e541950f4b6950b9ba86c24de52db4b680066fe910a6ff550703393651e0c7824dfd37e02f4bb311c8bb143ecffa508493b03889393e4cee2970850200da0923e4506b3a8a5753c9cd8e9158f9e9164d8f3ea8fc291749a70e486eb3b886eaa458502269906a03990fa3638f2682854ff0a1808aa284f2b6a29bb10e4ceca3e38f862048f2a0e4a57553acc563be8b01536ca12520e2367df851688654672849c5d518c6768ef4fcb3f2a44e3f0a4493f2cfca3f4a455516d45a9148f9e913545b3ed8fca917528f38d928d2c7cb1ea2f53f38c486028f053d74fc93d5257e4568c2895e839545339d8e828c353874e1a455508d422886544f7bd851a7c3542388d851a8a254130a3929d4fcd3f284c867285053f31a2867e8cd43837e49ffa1809fc50c8c2c60e083214f5e1568db86768ec538f4178d82361812a04e8d3e4e3535f4d7a44d4f3e3b28c0860290e53bf35188a14d9d36654a539f91686928565393aa79fad4e1e30a180a3b94d9d36614685267e4537f2848bb14d9e30a7fd85168dc465719593bd4d7e3b6180a3054d4d0a6535a981)) (q (ReplayFast.packedGroup 6 0x37c80062a6c126246aa8d2a4e2420494403224814d0f3c40219641130d0843e0f38ede2ee842a0f28112050809a71f8a9a0ab4a7b10f956528dc20261748fba7490c521bd332193459f37ba912517a9b50fdc89a053418f416a34d053c59e0fd8df2053818e11d8a3629e83da21b8c1a23e4a7b16783f637c814e001818e11d8daa5ad83da6388ab610ea7e26418a7727d8c1aa5e4a371678df2053818e46648fb00190f2a14977d167c3f61678d1a37c814e001818e36a88fa2ec8a36aac48fb16783f637c814e06384764938bb2001910a30697ca785459f001818e52043f737c814e001818e11da1265da98aa0fda3960019d4a306a89210e9d790fde126001aa8e063d716063814e21d83f6167ab32aaf8daa0fe88ca0cea5fe9c248cb442978a5d39de90fdc18e1678876346814e8498daa0fd88ca23e8a37387924a4d287e923ecdaa44292a5232cdaa27d93461facc1a97743f70fda8524429789167e126053818e21d8392166889636a910a9db9bcd166d10a75643f7442979d0e4d10a5dd418f063814e84997160b0d10a5b098c2aaf83fa5d387e9063d7160b0818e37c94fd0b0d10a63d418f849971644298c1053c392327839210e8a928498392428805e0538c1e21b8df204880062fc9392301a8524b8aa1a773414f0e48c9e0018a928498392428805e632944650f8c1e36a8df204898e20f0891a1e28f1a573990630b8d0a6408bb6a86937a371988a63faa5224f98fa5cc930a4c5931e4a292ee47388ca23e859e0fd859a357909a063814e28d8fc29d98cce29d8a7a0b08e313c6c43a0e44c2f00198ca638878a24690a236a95ce6418d0a8a58f4a37198faaca8c2e63f4dc756b8d3e415908e3c288a130bd8ca638878a56ba5a1307ca92001a12662a8392428805e752843a75ea8922fc9d760808c123019d6e3079d712a4d7160e4486f34680064a097ca4d28a9276c4123001812213bc92e04943930e4800637c84ee346a1264429d820ba8c2e4a097ca4d29e16492aabe21b831e0d6a5ba493827a08093b63e38aba8804c2f4428c06371486f0019d823879dd90f9cc2e0f944ef3c68393259950621da12661c910a0e48d1a36a84ee080886e387a852492934a9778c123019e1e3079e2921bc4ee77097ca3048c065309de113bcd1a36a84ee387a8524929e364d28bf297744ef77094ea77c43934428daa75a9d5a0ce886e0808f5e7628c2e34fa6cea788c1e0e49d968008c0613b4f5f36a8c127f6950d21bd10a73a844a3e39da23d78bf24a0934627d886e577a26e1c4950f2259bcd541e12661c8df244298f663094ff246812553acbf25f252a7756a5b67704e5b3968431491d10a799486f247886d3c6c0065204a4f1c4a699259c9aa1128a4d1a6c71e1a6479b2598f191bacc761e6454f15386e9400c22a4004acf1578acd006c5620064377a6c837543ec6de4a947830a08781375c06237545f317c9259365c006a914cf70fe90f92dec55653f454b1529245097c25e365495333d8951244d0a62444a4b2de8a4949ac90a49a47a734787a52afc73e2af54db21d9921130c52613054c33079de952fcbf23019936a86992952ec91e049469b076869952ad10a6d55483442990d4e4d4823049e01371de663048bf24e49e5521bc3c236a886e0fba65e37154832fc8c06782a00e781545b530800659654537758006684544f65d80066d5539f6d4800665c53938039e714dfe1d29028c7a9074d173428d154c0e85e4e44dc71e883c259e43074658305294cdc62944ab33bc8ab1440c00660690fa6d2910242452e3295800675c98fe772813e7818d123879b9a96d52d775d976a0769cd1358c882119494b252a8452d2d3163588b494a6d29a38380fe5fe50e3438a5ed4b3c8829d79dc94b2c71e7474a3b03e8a39104c102104529f0b6a65aa8d4ab70b6a65a573441334784122ad523f347923d4a6c36603d8e0d48fcdae0bc8a3270f9549485c3c66864bf70cea7092e3d2ce4b492f293d8bf62e34c0b9288c0947fdc8a439a6a947ec98aa8e47930ee81d69dfa52e1e448e31c78f5e23851d3001910e6014d4f3bc9f692fbca7203e8bee5544bf73538c852dccbf62dc51bf590800652a50fb6d3800665b50f35e380065b750bf5c180065b150936d08006658507f5e880065b950430ee9b252aecaba6a84fcb0a58779302cc0aa3c9dd93e8d7b63c6cf1a5c14f976d3897e7834c0b47f8c093e4c97e2629a05302e0c66c249672598c0907fc1fea8f4c0f3038f425914f1b25f978d3bdc9e67004aef2aba93e24948532148aed3b6c7ee22849cf7e49f5a1f39fe901bc06e2734eb72d69d79313cc4e52f479b71a879a0bc97e5386c9b29214ce741593012ffde822ff4c57825a0e67cd8ba28374c5302484d5313c0065954bb3aa997b244397d51eac02a1ea4ba70098a652c9c006443911669e4b1f80fa0de31ea0f1269d016431495f3ba8b5d17fe30a83985fe8ee49578c0a3b217fa0d924eea22819472f) (ReplayFast.packedGroup 6 0x83430b38f87b10b0c60e8aa427f13f84fa393803a1ec42238c087ce90841fb16d93b223d83d698341670599389048c91a44d411700e95a102ac89a0fe80aa048974e0be87be0458e22089805e37c846a0c7887685e892e02fab3253688ca07e910a0c2992907ec05e4429b69048c89a04841cb2838649048c1ca0458e2202a82260fe805e37c846a21d8122265888a536831e07ea17e16680be262818221e98c107ece2202a82260fe82ee0b0412304580aa21d81ca38883fa222859a44298c273a898204841cb0458e2207241170fe81160be80aa4318ffe3069c99053d83260591ca60441172268116a2280aa222814e71081fa25b8876166414f017814d045c0aa0fe8116088937a24f8122226827d048c3ba34283320489ba109fc88a96280aa0fe8d0a720986e6284223226811602a888a71081fa21d961907ed10a44198c1048c12242c41170fe805e07281fa0d9888a0459ae907ec05e226888a60341cb017888a05341230bb91d647689f64928b7502ac1ca22280aa0fe8df2048812607e892e02f94da22690ae9768e2221d910a232830a5b041fb3888391048c05e07280aa3888121072c3fa072888a02a81fa42b8df2049892e02fa5da3888d0a5368876226910a088827e0c2c33e971898221ea49643d8b3a74c427f62794be4a542236379dea0cca89d07ed0ae9768e220178876226910a6da9b22a259831072c89a37c80aa222812621d8e22166805e07283fa0c7910a63091f6a239cea1d794da02f889621e9c461879d29072ce22053d10a6c041234429711044daf293e884d02ac122044888a0fe814e4de89ae24f90a299b889a0ee8d0a07282fa97198c6621833e97c88964a591362c691da6118fde3f487de48680a9072dd469dc98a5053c112428812299b83fa01797026c1889a01798160cea49643d8bf23018c1228b9b326cb9b2a3738d3e1064123226888a04483fa4de893e34281160489c960cf91d61ee89f69568c0661e81369dc98b1048c9ae428a66e36a8df2049891a73298a23b981363019d4d045c05e37c8116049891a603833a04da89e6bd4117428a66e0178df253f9ae5044c1122229c42226805e4429b3e0fe98f60cc9c6221e90f69258ffe05d8b3a28ba6ba78a41130fe888a22681124428d0a36a93e6045891a9f891ba94a9c9652c887663741174428112630a5fe96b4113442805e6c0889a0179832a1488766c8409b545a651017c09aaaf805d026c05e327805e026910a0fd800679e8c1a42b840276082fa7268ffe968974e79940ab1378539017d10a01783f60019e1602a843a78340ab01783f64428006785809a05388924289d5e0be974e7818c1a3738ec6726409b442805e0fd814e001809a04483d2a2ca65a0888c9e02a830a59781fa5ed4113001843a785409b0538d46442834201783f6001811232797b6026a95210f9e5e10d889e79c859e7769d266ff84de2fc9d263e38aba1c4a38a09fa355044c14e351910a0d0805e0fd8dee36a8df2001960e783978e785843e220889222790564dea6ea60d81ca76c9d5e6f7893e3d29cfe0be84de4e48112047893628daaf67828912048811678184263ff90821c68c62325442741590a23398f02a6f90c235c8aca8d8a38e1f4a2b5044c05e00183f64429e16053960e22496129ba8d46415834237b81123418d7205e43cb2279bf50cdc2fa2fe41ff03f933d07ec34210f81f9026de1610397b5017c05e12384960fd814e001aaae22495b21e28bb610e98365939ca655f82fa86a84de2279521017c09a10e805d026c14e0178df20fd80063298a99017c4020268336428805e0fd83c205383420018d464de905660d893e0f2889e6e5842624681fe77487a27e69bf61e2a692137a59a46e41ff24683c207f4427089877e7529cd26f0871e137a69e7bc84266e492d684b43cb0f08daa37c8006345aa8637e934627d83ca24697d29a487a10f2c0063458daa37caa8637e934693d9d7a04d8b5a97fa7890cdc09a10083c20fd80067a8aa8e24681ff29d97d1026c09a10090a2017876e37c83f622983c2053834236a80064de98369ba893e2279b963d2833610f8a36049a5da246a5e275e9d4a75c9cd213787123168c0607fa8cd0cdc8a6001926e5da977e5d5971e1df87120be878a40c41ff49e923a20986961e288c675c833675d411730e8dce06b8a4a2a19369026c14e1db8d4237c83f622984022a4834237b80062ec889e220843e24d811e4b68a7aaac811635f8d8a36483caa73809a0c985d207f80aa491872e277896a137a09a8e18b428df476f2ed8402428805e37c83f6229814e0d08dee001876e5728126976a9c22469d7a56d8b5a7529cd2351889e415a6ea6e5a5e204484de7be8d051dbcbb610090a201783f6053800649b976a41f977e351937a41598369ba893e5d58b2e968889e1b997a62db971e1db8a321c484de8d24b2f9ba8f4a0be80064ff8ffe408901661a8b2e4c297aa4a292f22f98d5e8054bb710083f6))) (q (q (ReplayFast.packedGroup 6 0xdc81fa0379c5a48383fa0c7a78e282845205382ee34483de6f39a8625c93a5053d83e0539851166c88a03781fa0c483725c6859a6faa2be6119bbe0ba9c5a48383fa1148d126a3898a4e9459b5c5937aa2281366a3893e6ea8cc26f843df4639cb66a6437322581fa0f7888a07e8312037998a8af97de66085d22ca920e344999e1148b8a651431322581fa0c483720f7c876661431307e83120dcc88a0d5c0de71680aa0d59be50c4c31207e96ca6668c1a2228d1a0ce99829ec85d10c4c8960c4436321d98410c4c1fa0c483f6226984d0d5d4fe6f2431322582b722697dd07ec88a037835621d889a71683fa0c781fa370920e2828a1211482b60c483620dc83de9f0a5fe9a243df0f08db224691ca3d896165bf437321d889a0d89096053961e5ab980e62891d62e6873e25f8c464ba98b687093263e78cea3cd83de2da98b1053c91a0be814e25fa1e50d8c3620dc9d5aa969b010dcc3c236c891a5858c6e5c443635b098c260c98de1cf891a25b93250c4c3120d883727519aea70d8d650dcc2ee0dc832a469a4f697f941d0dcd7025dea5c50d8d8c662996b26059c721cf898a870431314393e66cf979e63d83ba96b873e03d8d12a898ffe7d49c1e073940204ea4ce78d42b70d882b60dc859a0c496d692299510c4cd120dc82f20c4a1c1166c3725fa97ee5f6904e1e29cb10adda1660182b665d929e25ba1c10d8da325b799f25fc995a1cf82f23e4a1c107ec89a71683fa21d81fa02a81260d8891a755955662f436307e889a71680aa037835621d83620fe859a63c9dbe5e6874e34489b6743459b1438c7636c831e02a812663c9dbe5e69d660ba873e4d680f61f287de7d4a1ba864809261f43630d8853a0fddc5a02a43637909dc25e798f636aa76d07ec89a17488760d580de0fd81fa2818a121d3859a0d8842634485b65b599ee26d99cd16dcc760c782f285f41fb0d5887622683f6037859a07e8a0a1748c760c7842617082f216d873e870910a25c9a110fdda7a5bd9a16601a76e36885d107ec0de0d58876226859a28581fa26a84d60fd85c344299fd0fdc50e0fd83fa34a8dca409a8b2a0b99c10fdcc760c785c210982f285c83130fd8b8a0c444d769e9a1660199764a7935507ec0de21d889a14384d607e85d371683f907ecc760c781f9170cd0a3449801135c4fe13e8e3600884d621b45b744296f1166da324429a2d14ec1262469dad144c1262469afd11ac12624697710d5c50e037a58a4dea88a9e38a066e5889a10e920e0c783fa07e80aa11a8356049a17224682ee62f41fb07e850e85ca22e1ba8ca213782f25fb446b5e69dbe9a79d0d10fd21e46b43f71cf96d90dcc97e25c99550d8c21625e99d10c4c73e5b142b71cf96f50aae3464cca916a44a39e90186868534217085896a2619a31085d9d625c99e9037c87603741671188a15037c89a0378e222258216aaf888a61c94da4828165085c89a4318ffe037876a225ab3222294da0aa920a08542ab22294da03798724319076421889a1da8896a74a8aa024802200a836298396ce28282aa0ada96ea5c8baa3418d7299f4217aaf831e0fe9872388837202a81260c482160fda5ae96a9b1d0c4d89a96b9add085c2160be8312650843e1c48f5aa45a1d50c4e5ae5079b1e6df930a137833a0c44373109a6be0dc99fe65c9a7a4e59a1110fd8da62698be13787120b043730dc84374428c06698442f67f99e668482f20fcc7120fc4427600910a6014167059994a106d10a667437366a8d124d2924a0dc8403442929d0fdc98e60b40df22280dd0e4c80632b43571c4873e5d840df21d80dd085dcba6bf41fb1c4873e5b441670fe80aa6a5984e10b8d65037d0ae037899693681fa20840df42b80de2818a1243196ce3fb91aa0378a0643190aea3d96ce983802a00e883e22590ce35c8d6e420827e370863a171ab32a8c8a120d58e22059889a59c9022421907604a818e8b183f62c08a8e2ffa221037d0ae100913a0e483d22668902a5985c61068a2603782162a39671106c39226690ae0f488fe37b90c642190760fd440342b83920f4899a618a6e50e4c392225aabeacc889a0fe841a282920e65280aa34299465b2997e6658fa666143f7aa494210efca862a38c490e4d0ae0fd83d226688fe0e4802a0ef43932258392acc913a06e90c6a2a86590fdc8960e4913aa448e22a0083f6059a876037ab3206e8652171aabe226831e10d846a285840210990c510de876370a6f6930a58e109d08241d895d0e4d0ae0e483d2266a4ae23f83bf98390c50e4ce22225841a282ab32aaf889a483831e10984fea4284fa09f8e3600888f213583be88583925dc4427226841a282aabe0c78e224e28896109840219388fa1944403204a8daacc90ae12485c217188de1299b8e3b28ede10084d643190ce008802a4218d72a694403216a2169f6851210097e9109c31e0fe866a1baa18e3eea171106c89a285a68211a44035b5995267b99ce66d9a010fdd13a) (ReplayFast.packedGroup 6 0x2f849212381d2083a8324de83461d7a73208186f10d1d5da3988492395956a3e1859625e9c85083c0de02f849208395daa22899e55a95aa1c28596281a39a2479489083c1d2436920a10b41d303780be4f68732074956a7cc95aa0d194e20f1820e24f89ae576910a5748dc28af942a6e88b9a5718f3633a95ba5228a3a56f420f074956a7cc95aa4f680de02f849212284960834347074956a7cc95aa4f680de02f849212284960d3820f522a0e20d1891e060a86681d41d3074836a56a899aa0c41d319780de02f93da1cc8492012803e538820e07484da115836e84f859656a44db124a832165897685144574f694e2074803e197804a08380de02f8492283836e59d95a90dbc93e1978e62124848e3958e225768f863d693e10dac0de02f85960d1d3da03780be124948a838891e060a0a50b0ce36a0d4213673800673440ef42b85d5015c62a8b5404f5a381b500ccdc23cd401f712801e03b8c329bd401f00785da00c944a0019419010c2f20da40333978e6639a8e523908456007804200c804e52885da48384665408509013c2da28880060bb82ea594834656d40434f280064ff403300785da03b8a2200c80563948e42010804e04a82c251e80f60da924a4d28212380a9fe0c694a63c38d4d084d45a08487e90b0c04200c85da013812a0078e5e3998e6a3948e42001952603d84d9013c01e17680ee379803231a8a26010804e03a812e34f8f0a0b08bd230a945a0848d1a37e934a492836e0cb833a341905e524800657b404f0078e5e3998e6a3948e42013800650b84db115801e17680ee28880320158e02a7f831a58f9f62305a4f23089f65013c01e17680ee2888032015804e01084da11d84663808d36a7f9c520c68f3e529949203e8c160ce9f666a78c2252b44db17680ee2888032015804e01084da3808d36382a9fe0c68f3e52ba6c252944db00794a24459459007c0de00780de00c8e42136401f00c804e06d801d136d9ba136465b03780be431a1266e288b1176dc2a204889a1968471007c0be397804e195a07200785d9196c0ee28a8e5e289804e3948042196820e2f38f860e2a181196e6f637f87ba00c80560138042196801e195889e2249045196c7ba00c8056013804204c9ac243390c63568f3240a865a22790451eecd4603b803201381b606e80de1f787ba204ce661119c391f7c0320138d4606e80ee3829c491eee4e611c47ab428a6611e8c33a9eb476f10e80a91dac74249b45c357c94cd16de5e2170800616d474f7988006697471b0019a551bad5b200194891a7c4924c646973e78faa919466b8e48516807465375f891a784464f24b89162489a19183da920019945174dbae001997d170d98e242998916dc91a6f7459f3ee8fce91f459b166862e18aa069166e05618da22514ee07222c9b9e7b1451351988b113ec4fa184862e89a44fb884862288944d7818a066184a055128e07212888b1131ea22a1c8939007c6ae1aa801d11acef65c9444b93d89f6abf8b3620c442f576910a574442b10a83f60fc442b373a8a60fc441b1709a01076d1e234981da65a44033618d823b49f010fdc04a00b81ba2d543f37c090cd0f7c7ca209437b5bc846a5e64373aaf887627b43630758b150d5cdde2f2a9450b0ca262888af90add9ee2629951063cd3e0634217a1692421a741fb3619f023b792a1053e7a60de40df225814e482814e1da80de07e82b60d8888a21d889a71681260d583fa0c7821614e891a75598be25c82ee359851211289660b09ce637d8371085c89a21d98f276f82ee085844a25982c20fc9d0d085cbbe08543630fd81f90adc1fa10e80aa0fe937a24fa58a5c580de222889a04982162469d5662fa7726bf421776f9b3a9dc98f107ec87622281fa053876a085999a68482b665c844a22698021749c5a259831e0b0842d0adc0de68b99fe1e29a7a25c904e425814e08985e60f1833e20b927e4a19a7e95684c627f93aa236aade43a8f5622685d251b980202d9335085c1fa10681fa085910a6854217053821625981fa0ad889a44284d50adc0de0aa421707e814e1da80de085844a0ad882a28542b7037814e1da81fa0aa8216112889a716831e0b082b604942c313ea912038842a167908620842b71c484de86984020d842ab4429a31085d9a627b821613787120aa41fb053876a037a58aa229b9607e999a68499e61c484de8d0888a6849a2e67f878a0b041fba2281365c582b622281f90adc0de662994665f99963698c063b982b507ed37a24fa88a9629b969e381365c5814e1da80de07e889a1749c5a049859a0f799ee5fbaa76655459b5f9994e1ba9fd50f7c31e36883620fc82f267e929265443731c4a1a50d8c4de5fa878a1c482c30b0a33e0c4c7aa61f41fb6818a4e675414f225888a71683122ca83620f7a2be053837207e83fa0c782ee21d920e6f69bba2828452a38891a87943630c4a2be05381fa0d843df05381fa03788766f4414f225888a16683128af881a)) (q (ReplayFast.packedGroup 6 0xf3c3ce02f48db6e180bd037c0de02f41bf17981bd235c5e64c048cb1798e59231c5e62e548b3179a94110bc5e610b41631798161094c5e609443f70fd80bd21eca6202f487350980bd21bc5e643b439b0e680bd20fc5e66a0482f1799c6520ac5e67b148271799b89208c5e66e94813179a2491fac5e648c47df1798ecd1eec5e671147ab17991311dec5e64034777179a5411dcc5e64b9457317985711d7c5e63cc4753a8480bd1cac5e6a56470b179a0d11c1c5e6a1846f7179a4dd1bcc5e64b146eb179a7411a9c5e68f640171798015139c5e6139469f179a54912ec4ba02f464319080bd191c64602f41b306c80bd18ec63a02f463f18f80bd16fc5be02f45c717180bd06ac1aa02f44cf17984cd134c5e613444cb17984c919cc5e61dc46371798775189c5e61de46031d480bd177c5e617745eb376904e0ce938254e435b0d6906d176d0960d541af06b80bd175c9421a98ff60759176188a61d166c0de02f8caa0fe8597165859a187862283ea10a31ea051170c0de95790c5166d37e18d9475004e55600445978f98b1e189a1ee9118c7a918450b6bf9dae2629d55136e44e8c1861a8fa4403a4f84ad007c01e10043f300783f1130c01e1a741fb00781f9123c01e8a84457007935110bc01e427442b00792a10fdc01e235414300781410f1c01e59c43b70079b8d0d4c01e0d4436f007a9810dac01e3c14347007a7050c5c01ea1542eb007a7690adc01e7c0420f0078b5d081c01e39b405b007805907dc1f68ca85fa8f441f718b860a8b541df077a30a46da3ed077c1de184862e90441df8ca86228bb41d30ad9a01071db46001996506de2de18aa0b9063c0de02f816716681dd04bcaaa130404f156835d012c01e0638b5d00fc04e012803e04b816653c412f012804e527804a01381c657a833e04b960e06d95b200f891a08191360be964d04bc04a01381c657a95b200f848a014802e125949e01794f20cf81d2081964e0c98d0a0be81f6083965e4de893e04b8b19083d49e0be805e53c9c56acc9641081c1d2013804a56c848a125902617041f701794f20cf848a1238496996a17685aa16659387d22078d0a2c641d3013804a527803e01794f207195ea56c8df2014802e12384960c58ab611b834685d881e85a41c7013804a56c803e37c848a014802e12588825278316017846e88541b724f897e4de965d059c05e527412f3ff95f1012d11600fc04e313804a014803e00b812e00181d22d1804e1ba81b6505831607190a271e920e824937251c949624f81f618c820e52d870605941d300b805206d8316122849601386ea04b8006505a1963ff81c64288e620128e5600f833a4de8d368a5893ea1aa65a3cf92c29c2947236b89d646f8c223e241b704b800607190a2483844651c81f6220948ea6193c237081b607441f712484960ed83c62419495074c01e04b804e1ba80060718e56391849607d892224280be525842aa92927506dcdc21c1872a06d80bd04bc1c6013965656c81d2527820604b94f237082ea583aaae24683ba25ba5f247589f61ea97d259342eb12484966b0a591081c04e56c848a014802e1258316885812e11941d301396560ba804e5958492125a9860d181d224f88f658341d301395b2527891a124805200b849651083165618345071c04e08181d207182eb53c812f01395b2014802e48384460c5949e122802e125803e11384464fd94420ba836a931963a04b80fa2739f4e1f09f550dac48a00b804a12591be06e818680ca03a1f0a03d071c04e08195b207181d2122805200b84960d1836a7c195f233c436b01382060718346aab833e52795b20748ffe409920e593845a0be8b1a4fd8d0e619963a93196410d1c04e52795b2014802e0c59442971a65a59342074438205083c90a25242070138205071c04e0718207597800653141c7124849624f88f601381c6583897225f95ea53c835a417aa41071c492125893e23d80062539495059c16600b804a7cb81c5074c04e31341c74e681c60a483f506dc01e3958e46ac28429059c4921228b56557404f0138a0603780be124848a22c404f124849623d81d203780be059a87e124849623d937a58c8e62395804e3e195720838f5a8f0404f124849623d937a03780be122802e12381b69cc86f21bd9fe608181be2eb93ee17a804e306962506dc1b6124849623d80de02f848a00b848e00f875e1d593ee546849e8c0a2ae20795e221c943604a80f67e4420f124849623d9632398848e3958f8655c8f5a90f86728de41b7124849623d80de02f848a123a4228eaa35e8bd8672083849e55c8756546416707480de02f84921228496245816606d83468bd860222a404f037802e012804d0d1c1b607480de02f8916122805200b88be8c08a121f3812633ca1e506dc1d203780be2458492122805200b84968eaa2ca1f3a1b62848cf2049416703780be124848a00b804a7f9816606d420f1228496570416703780be07489160598125074c0de) (ReplayFast.packedGroup 6 0x26189d5136c4da1858622184a3250fdc9c2a8c90b61d4983a2408d920fd497b00c97b647c8979273cffe2fd49833ff8d011a9e92604a418b2d48189132c98224384ca41f80060408e0d182c6a6273860a18ba2dd1e6c79aa488fa1279d0ce1d7d0ae1d7446b11a89e604084c9062d6e20629a3927bc5268a949db276a33a1459fcd276c5321469fa5261c9868e08516801498714c898517ec62e17e86a219a85321469fbd17ec62e17e849a07d85327f449d78c6a2b21499f95273d3f21a949b700c97b526bc2f20ca49ab00c97b600196f5266ce7e39e8e7691e493b3f08939263e4562e8a44524ecfaa1a9459b166893a7b787da7ba493b1f187c27b448ef2278465167cc7e3f5859d232c3be3ba46070e88465164c4c618187a275ea5aa75242634588266098859120ad10207147cf1dd984a63f98fa2ac99011e4cf2e099459b7c29eee1f39ee1132c4ca00c96c22ca96be1db96a1132d6b600196a1016c0ca016403307890da2eca126078910e13296b6580859a3ff81e2370910e13296b694e90be5b8976a716926e9bd8bd20cfa75e26291de2c692fe32d8d0e41f803293197aa9de97a5166c1e244384ca5ad96e25da9c5a49b922a22090ae5df91ca43c44cb078910e5da9c5a49b8d125b8a68243ca5fea2144c334d80de2258a1245884ca1a78812166437b0cca5c629c90e25f441e3849889a03790c6442902649b831e0de90ae99fa5da37099b20788792ab096f10dec89617080de130837a284920d1e4d10a5dc421f087882a22693f9087c792087940e4f180061db93f9087c7924ee91124fe87922328d1a3178a1e4f1887608793e9232d3d21e4805e4f147931e493fa20ac0064f147931e488764fa479350193c62ca940e376904e8af93ba1e48d12716926d1e4c33a2868c5e287918a335a4f6435883249b9aa638793dd118c4620494083209864501bca1a020806e40492b11dad26e1da92c9084c006a9a82111ddc3fa64180065ff46071e898a917fc6068b3862a17f47376c0910a6bf4607255860617f41e30789a5e06296f117fc95682a85fa81f44a71ab84a506dcb3e06d860617ea08d0d3c34e4f345d74d785d6182862e8b445d78f385fa8c9405717f805618185d51a9e3d691785fa8cc464b841a45e18aa331175c5fa8214433370843107dc1f64e144cb037889617944c71e899f50f4d59683a4057015a0b10c2c4ca133802a0c2434f0d3860a17ea31d0d3e2ce18ba3c5096c1ce9234253037a67e20a9161058c1625d288ca73987a24829cd1072d7327278b4d058c1620378211058c22626381626b282120d38452285889618d41631cc87a2734898e0588176072a4c65349cd66208c1603e8332096897645f9cde492a4e654e8d2271a41cb058822666c4163673864a736818a08488ee7398162733891e0729882117a065072c21223b9ce60589cce247864a7368db60629ac681991ba114a52a6b29c9695f9cca9628939058c21223b9ce607283d20589aca264a82613182521dd9ce1131c64a73683d26b285d673781ca0848162264a8260ee88ee739818a0899ca2131845e3cd988273583320df8d1e03e9ce227c873657e9f29192c1ca08986a673383d26b288ca739899a192862667384c6117a4c66209cd60cc8c161e4966a3089cdd266c6a673383d26b288ca7398dbe0949ce267382121dde2be9308bd662046a72cc822626a863626689ae1a985721dd8542315818267349af072865526ac1ca04c499b24799cd263c8ca73941cb6738182089898e73699b20728f42733891e83a498f08488ee7398dbe10cc0ee43341cb08488ee9a09ce5058c3d26b29cca0cf821223b9ce605890aea3d9229058c21223b9ce637899ce06083d26b283ba089893e9d691d627da2be42b9882abf9ce23489226094816207243d30f499ce084805e0d39ce641284529fc8431232c8ee08444332328b0e10c48ef23b9cce0378df252e99cd23bce224429ce91e8c0061e8800644391f268047a344599fd0d1ce3a0d1465b1968131076c22607641ff30581fd1e0cd121e8455f15787810a2c28a402458f1638ad11e9cbea1e9481733b9a2905cc17223b45ef35e85ed0c6c31a20549871469fb1260c22624380064a6490f2bf8d51187c892760411793481162764617903862e8ba44d724384d61878615243c4d6898862a884464f1938922247890e67d497b5ec805e5b849772dc917694a92f24dd49736c2a0926c9496f220aae125ad3be423435b37b8359259c0063e6427f20e827d257ea025ad4563158835d253e5de54587a1252d11668e46ff379a7511bec6fa1bf48473018d551c6cc062fc871a3018bf2796474700187451bec8461be4943001980517dcd0a17d8bd924ec976709492367c80067574913784800668b490722585c1050cd460504653001805e19481250d1ce4a2c8834523fd05a0ad90d1179c5e695748df1798cf903bc5e603b453b1798fc9130c5e614e40bf13080bd128c5e6128448f12380bd)))) (q (q (q (ReplayFast.packedGroup 6 0x9308c0a0489e1505dc00605b80c67169e75047ca2e0f940c700180c605b81826429e7e05d8192220945206d8cb60479e6e3d58bde6ab9306479a75d047c006031816e060990a06d8d0e79481760648882514833e3668db279f889275f82fa61989b6047904e0eea75e0f991d64768a2e27da4f669fa7ea32241b7001816e0609e7e031990a22094529d88006031816e060990a06d889275f41b705b818200180c66429e7e2209452413833e3668db20be8c8604987ca6e0a75d060c17606480c60ee816e0018c06342910a66a990e4d0934694a89f693d8182220aab2725929697c9e161cb893e21eaa1e24b861d060c0063ff902a2ba82fa760417700190c63ff902a05d8d0a4429d82a21ab32785417705b90c6031800679f990a05d8882775417740a800675f8a7e0be8ffe36c83ba46e930a3228a2e6ae83bd031c16e060819243183fe0d9846e0cc82ee36c83ba0018ffe50780c6497930a4c789b603aa52a473a6da95faafe07381760ab8bd2726ab32a75419305b8006491874d060cd120bb980a0cc83ba377816e001a57e06089f693d844aabf88324378b3a9259e7d060cd120bb826105fcc1607591863ee8faa5218b7105bdc5a34d800637081b6849818298bab0a26d817e05b82fa7609d6e6bb81ca0649d71072c006939ab3275d92fa24841932af889e6f0416f0019e7a0019e4e75ea62e6d38d3606491de46081ca783ab3204f816e0f241cb47589f60ee80062468b9a9a48cca79a4193001a62e0729b4d05fc0063708182ac289b698ba12606da6f62f49c5a34d8192096817e6d39e7a04fa4e679a81d63d5a6b64c191e6acc8f962e7417f98b800636c8d0e05f90ae48a8ffe321930a94aab3279992ce6d1417f3438db20ca91c246c817d0cacdb298b80060ca9aee9f89b250cacd0e36ca6f62f483ba0fa83ee05d90c63ff8c864c2931694aa51e0ca889e16d432b3bc80fe07fa5ca28ba75a0ef8be1096cd367168dc29bd81b6849818298b8006ac289b60648bd27959e4e791909275b8db29399e4a47f91ba9f8ab3278041932f480060649e5642483ba33191ba94aa75e2209dc5064c0060649b4e79e83ba33191ba94a81cb9d7888277441930618db6407973228c8b49060e12606d8dc271680060cb819226d8182072877663e901e0f0a67e63841cb370a67e060832a001819226d9c5a849832e0c781b60729e560d29e4d072c1862cc800603e81ca783891a29741830ca920e064846600189b6716a1260cb831e06d8d36060990679e813e79380fa347a4e6acc9e6a7839ac22388f564639d1e461825a774418300181827959e4663eab320d2de02463834a771887e132418300f8d360018d0e060990e63fa4e66408f56acc98e22468fe2a21a1f26328ffe417922a115908d060cdc234d800603e8182939834a99f9e050d2cdb25d141839bd8bd203e81823438006312ab324318ffea218aa2782803e97690aa0f1905a431902203e920e1198d362fb8a2e0ef81aa06c835a07e887e4e39f6d060c1821cc8c250cad20e064846600189b6716a1260cb81b634d9d8275b98aa75e8d1e03e8c5a0729d729399d762388f5629c9cd246185ea0739d4a6b0a48d072c1860df8fce0724193064a6f648382a60a49161098d1a69944193716a1260cb831e06d920e9bd8d36001919e098882e027832a44f844e30c882a37783ba0d2819275c9e6604f9e4679698fe24b8c5a34483790d2c006811a03e24b8eb50cae12609887ba20b809e716832e0c7800626d81821cc856a80d426371681b6467849a849832e0c7920e9bd80060d289b609888fa40e84ca7c881860ef9e4663f9bf2300832a3bc843e14f43bf3caa5d90cbc0062ad95e5098d20e119919e0c7803e9bd8dc234d800612e84be15a887e15e85460d68a5631282623ff907616483f257388ca0ef8f7a4338ffe706832e558895e3d187690d6c03e3708d36976ab3236190aa0ad8f2a9fd83b606a82d610a8a96123434b00f920e9bd8dc234d913e1138c3220a835a12f887e15e834a3ff88fe423434b00185920d29e4e96b98f90d2c006573841e6438776640834a63f441f0018d1e96b9e7a47e9dd10d6e6f630c8d3644f920e113882a00190c63ff87ce96b833279a9bf61e99e4d098d40248aa6f64838d3630c846642a82b60ed8a8e4239c1a3b2841e2f341b771681b60d6a1269bda4c648387de370ab0e34d8986431803e23c90220fc8a863be8b060e8808a1579efe3a28261261c03e3708d36431a9d212f898638683f10d6dc5a06d835a4318dc234d89863868dc2408848a0fc4987408848a3be83f10d6cdc20d68f023bea12600f83f10d6dc5a06d835a8498dc243185e300f90220fc435b370920e34da48643183a240a8b92433916236185820d688a106dcdc2ac3a4c69bda23e95e9f8e2b6802600b80a2433865645890aa42b82b617886ae0ed86a2232405706d8faa01544431109ff9255e4c629a8c224e6a72517fc5fe255475312284920994617) (ReplayFast.packedGroup 6 0x5da45614ba28e09da15e08982820a49ffa91380b60cb417704ba376099916213981ae1b4a30e8fc827685782267c69f1e1599ffa02d852a8a3829291390baa4ea4463a7856104be28e04b8eca09da15e8fc866603082260fb82920a7a0ea45881327fe81463cb851e09e82aa450a55645984e207b8b823e286da90e881e90a87ee05d42ab04b83ee0a4916283a829e7fe80628fc851e09d82aa857427b0fb829283a829e7fe80628fc851e09da15e458812e199822609e82ab27a8a9e15e906909ed146453915a494874637542631ef82aa098a1ed04be28e915812e7fea3f20a7827904be3f209da15e515921245c914e1488666030822603aa28e103a0ea0ac9162051aada04b810607a8a9e91183660ff925a30f82d9103c29209ecfda913427709e82760fbd2aa8fc427b09ea28d0fac53614aa4561caa30d083d25a88f820e8ae43d326c88065a5a4610ecd39a049429b0a6a28d0e0c51e14da3761b3a4550b6c382078c0de0498b2a48282da07896f60ec99b20f443b30498b2a48282da078818e93194d25ef888604e846a7fe42db03787328fc8a128a34213222818d050c09a4288126415937a8a5902a10e9022405893e00f82ea0ec8136abc82120d291166769a3e0b681424eb995d0b6c09a40a803e428a29640590220ba8126415937a24f83b210e8136abc82124459a3e6769a1a1d984c60d28ffe08088b666a9c9a04493420b695ce68d923a24d83e9050d02a049809a42890564de893e00fa29640590220ba83b210e8136abc8212131911668689d2ab89a3e676834a3ff876666a9c9a17d93420b695ce22e923a0b581420fac69a5b84213001805e08482020f283e66c9891a6bb43e70c3a9e90f2c006a9b43c3301894d0dfc2f2859405b022815601642870a18cb10dbc576314434f03780990cbc06a2bb425315a8671083ccde9ce41f7874a1be18ba191015c18e00f8dc2716920e269a6f601590ce0f0843243190ae42a80260579022083882e0ed91620cb82a632c86a20da8eea2328a860db40579bd920e06380560a481f64318826099887e32c41f701581f6099882643141f79a0a6f648380560a489a600f91f20638cb214e99b2193a5da431804a42a895a209836a0d381f61b08d8d015c132063920e9bd82a632c887e06391f2094804a04c920e9bd82a61898cb2256858615a80561b085fd094c18e483a6f604c82a632c862626990ae21f870e26f88ed077c56a32c418f48282525ce81de03799b206341df03781de0df43c337089e5094c1de03782520dfc896133425328482510decdc20fc436f19590ce1d78ba63ca425348280de458826666c8dbe09441df0778eaa43141df5358e3a2ca80de482837e66c8e360de89563e0836e117a4c623188229408ea60f08a1207743c30378fd63ea8fc23638c7e182a476882a332809902e2aa85fa1f687566f1437f0df836d0dec36e3ac837a0dfca12458437b48280de02899b2128a5122d885d63f481f50dbce3648280de0db8eb20de99b22d98b62384437b0de80dd0dbce36037836e0dedf3e19591622ca80de1298faa3f086490dbce3a38d8b2a48280de66c8dbe2558f8299f88de24e81f50d6da4a682898a657434b252874d0d0ce9a0db432f2378706458432b1f4a4290c2e3f29158fb291742ef3f18fda8fc42ab1f887e68c342630e5a53d096c67604b40fb03780fa68b888a67c8896662849e1c985c20aa937a9e38a0688440fb47c80de48296de09687325cea4c633a84521179a1e689995a5fc833203e8975096c26268980de48299b25e49a2268c825a3d08f568418f8e1c1888a1d587ba1954263037920a66c9a225b7826230a8c0d098d20a09880de66c979268888163d0a9c283e426303799b21309225096d6de0379a2266ca9ad080c2020f09041080d21665741cb4e78c0607141b768284de67641934018eca1e48f81061cdd26fc4183060861a188a311060e45e184a33105dc57a1fa412320e85460c240c73e78faa8ca409b2c9809a442804a69240bf00e8c720b1a9cd026da46012c16e031804a00190c640a84ee75f404b031816e00190c640a9d7e4099e760be8ffe026939e012990a344941e4c2931e4bc90d619490ae21cab32748819202f974251440bf493a5ba11d81ce080a85a79b404b220809a05b80c64e783423518006431902a75f902679d82fa408901637b8c4e79f86526b090ae21cab3299f9d220648d723d6804a3e3840e26d884606180be9648802a2d8122011802a3f0966281440bf3cb80be0ed8929048c786200a8b6011802a06ea04e81290721bf404b99f8d76acc90ae6b081223f0804a9648f3a20083c6705a205012cd72408902640585c602f804a705a746367a471048cd72409a20a200a50617ba476171804a36740c7026800601794a9026c006031817636a9ea2442a65a0b681226438d1a0268dfa3048c067958a46064409b3468099048c0c605d9ea299682da372902644283fe0018d2e2209d82aac833e)) (q (ReplayFast.packedGroup 6 0x420a46101de15e8c39162195807602340e7119a28d01dc0ce19591628c3800e9158076143851a043a37501dc0e6911a4568c38e8283a8076195916200381067fe822a02d8aaaab68402a4e91421efa556040a8e68dd86a2189410719591620038106155810f1a881e21df41078c3a4563a0a0ea01d9162003a376a39a11a48187be47ba6a6040a935039e456458800e0399ffa2b78582544a28d039e30e83a8076458800e14c80e6450914695591eea3984ea249a3761ef855232c81030638125039c00e83a822a087a30e14c80b63a08076051916204381062a78366040a1ee8a38a12048a3761548cb2039412301d814611ea8e684692060b79121040e30e14ca0ea08a80b601d810e2a7a61a43140e7259890d029ca9e986408f3d2a2e20299ffa003a15e83aa44e08c821e2e1849201d814611e8f4a162901a8dd80c21a481ee45b916a4ae912645680e691187fa2ce97c2290819a04582e6023a1ed039c3b2a2b40a7857a44e2e1a0ea08c81463d28fae91580a6857a0ea9138232003a4461fe949a2cea4d25f040a79139f1a7c78e9e029850e145a3761a88ed6a52a906254885600883b22b1a1e1029e15e7c69f1e048a37615686a20d7404f154a375003c00e915812e8a382a63f4a44d009ce16049400f04b9f1a7c780260138e36003a37615684fe14080e64228851003c12e09da15e0b6a0ea003a30e01d80260138e723a7a4460589ffa14583ee2a98b3a454aad901bcfb6913402704b802609da15e0b6800e195812e1a8a3761aba45e8c3a0ea051822614580a5013c12e00982768579f1e7c6812e013a376003a30e0b6a0ea0518226145806e91780a704883ed01bc00e0b686564af91f2049400f7c69f1e029800e3a8854e040a375003c0a601ba1ee04ba456067827685781627fe800e0b6a0ea04b8eae9118aaaab691464adab3a0fb40a705d82da83a81627fe806209da15e02d806e87b80a6003814604b822619786021d681ee134869e45b8ea2911914a9158aaa043417704b82768578b8205da45e2e183ed05dc06e87b812e05d82c2067c1028dd8542a6f410304b810201ba1ee029812e15a84d105dc1627fe806e87b80a60b6a0ea04b82768578226180875a1ab86ba1a784d28efa3769118ea2096a455048c0c21a488e501bc12e05d806e04882a240da2e1048c12e05d854201ba4560b6a0ea01c800e09da15e05182267c79ffa048a28e11882a619ca44e3eb8aae917aadaa3b914603880e645692b6067ab3a2cc820e91141237fe812e05d85421ff806e915a3be09da15e048860105dc12e0fba3760b6827604b8bd20589ffa0ab846205d8252040c11a04042530589ffa04b82760b68bd20ab846209481772f4800e0b6a0ea04b827685786021d6869e91187fa2ce8aa66fc800640041630a6812d040c1e2003812e09da15e19c85d218e9461003c12e00380270a69ff9003c50e09da15e0b6a0ea051812e02d8062003a4563a881028ef863a1ff90661a78572134a376917a44600980a611f8ec2286a1ee17987ee918a42a3a382be3f98e3244b8f12499879e1774103003a4563a882da83a806209da15e02d850e051822601ba37619d966e87b810231d90829188c7a911a55288f87ee2cca42a0af869e120840d040c00e915850e040908201ba3763a8966e87b8176954a44604b860209da15e19d81620b6a0ea01880b605182269188e8e0aa82e2065915e4ae908a9608a3e32a99ad0aaca1a120827685782da83a8146446912e4ac923628f88662a7906a917417704b8602037827685786760b6a0ea01882267c587be1fba42a0af817638a958216b80060c1922d05dc2be120806202d8146446912244b9156464916a48d819e375830207b81ea16a85a22c483e23c888be0d54103003a4563a8850e59ba1ee12082da83a806209da15e02d814604b869e15c85e691187be1fba462286a42a0af911a46492b20c08102502406f3a8848a05d400f0b6a0ea018850e09da15e051812e149a3761ffa3be0aa8122180827e90a806e95481629118a1a39f8aaa0038a3e4ac8b7e404878e168400f954a446286812e180827685787fe8ef82aa0589f1e7c6800e09fa42a12082da83a806202d81460898c760cba1ee0e7928ea6f432f0af82fa4e8406f04b827685787fe8ef8122180827e90a82aa12082da83a806202d81460898806202a1ee91882be01ba4460cb8c7688f8b32103c19e45791564498b7e53b432f04b860209da15e0cb83ef504a44d0cbe3be0aa9f1e2ab8fae91786e6a3ba91623d88aa03888567408a8a742406f31e806d09fc7ee09f41231a785e6204a446918a1ee31e806e0afa42a1fb81210b6d30e04b42b3a39a3750aac68619d867e917a3761b9a4390a7c72a190412f04ba45e09ecfba8fc41773b5828104bc75204ba3763b8817609e8ea20a0c37a049427b05d812e8dda3f209da4568a3827a10382b204c8ae230c812509ecee20a094f61b4813105dc12e8dda3f28c3826645884e6) (ReplayFast.packedGroup 6 0x49ffa002a376000a45e0038b321898772197a15e263823a2d8a44d009c52624991ea9558e264ca815a857402315a8cb219140138a3800a8dd800ea4d8126022800e00485823a283a25448036069a665006e30e0988329004c6468c3800291790528ef800e7c69f1e004a15e160801a81689a2911810e3d3401b2bc8ade9158f6e911401303286c62eba80d002c1e2000a45e0038739000c06e09e8012000863a00381e20774003004a3be15aa28e000800e0498dfe0069ffa002803205e9725006c0128a381e20038cb23c78002006a3763b0a1f653ea15d006c0123d2800e1d88d8e915400b00481e20038cb2191a0ea002822a8dda15e1ad8075002c002004864623a814a83a4003006a15e004850e0028022009a0ea0008232913a28e01380621118faa1e5a455018c1e20038ff9013c0228a3800e0788605000e28e143800e00280220788cb2006a15e004863a8ef886648d91721a1802683a81461228f4a7c69f1e00081ea0ff84721198d3a0e18d8e9158ea23b48281000c01a8578012002850e00380220788cb218ea3be1a1907a8a3886648d911e009a0ea05180923d29f1a7c780b200080c204a81968dd83860e980061aca9cea6389b5008c00a004804e008863a8ef4023004800a143801a857802201380de7fea0ea018822a02d800e0548686219946e48b92362e08b86452911e45ca44e9e081ea2cc83fe3128a9e0428366039404f143800e05d40230038176191400b006a15e1438012003a3f2008800a7fe80b608d85360fa821e91586420e68ea259ba3be1fba1ee1208152219a42a019807d002c012008809e8fc801a857850e1228f4a003800a152813a8dd8522915829e2bc86a6913811651a400b004802200381c20eb850e0038012008809e0e3a3f20068f4a7c69f1e013a456148a376034800a1bea9cd013c00e00480220279f1a7c7858d008c0120089ffa024801a857a3f283a822e143800e01380de01a836ea6f87be1fba1ee90a8072001897a181a28d01cc2be121807208b821e051a5e6457919644982fe02c836604a406b0048f4a3a88309013c9b283aa3f2143800e22c88121a7872220f859649b8a520788189008c01a857a3f283a822e04c866e14380123d2800e02d85361478062915a3763a88ed61b285ba59b804e13484ce1c8842e008a92a2188cfe26d404f87b850e006a15e83a8146004848a3d2800e037907a60e85be081804e1fb883a0c4404f90e800e087a42a12182be448916a07a83fe1e68fea7fc401b14380120069ffa01a804e8fc838204c404f004801a7fe806a83a850e003808e210a3760788cb2013863a8ef8f1e052867a16a922e4ae8ea259ba1ee4208f0e9188a9e5028126911a4c617c404f00380120788cb27fe88428dd80ba013a0ea39380da19786aa1afa3be90e8f1e05285aa48b912a13c881a207a42a1fba42653240db39280123a89ffa210a37602ea0ea01880f28ef8f1e052867a4d880d903cc86e18e40db3a8966e87b88428dd847e00380da1fb81021df40db8efa42a23d88aa0af85b255da56d023c01a7fe801201aa0ea018850e003a456149a3761ad87fe2f086e209fa3be38da43a90a88f622a84823c7814aa6f86825d485b255da1ee03c807f4bd922d01ac50e003806a8fc8122191406b1438536147a4568dd9f26036886aa4a40270788286191401b004850e003809245ea9a9004e30e0068026004850e01a9ffa032807e458865607886aa01d407f1439f1a7c78f7e915851a058406b14c852a145812d004c27a01a801200381e2189404f3b08eba023401301a800e0048c92915401303780127fea30e24991ea955801a01a800e1df804e4ca868e4f54077003877d01ae30e19780127fe801a1ada376a37920647b806a00380261aa865604180769118e9612b87be0408faa91585861ea40772d880a206f40130788026006a30e0039f1a7c7826e160a93687b807e1df86b61aaa3768ef8656004828a47aa6a691540270068f4a01d9ffa05a8582009a2e105ae44e3efa3f1009c00e0328af605a86560228e8a009416b032800e05a86aa5a4a9c60498cd25eb813904be3f2023e456210a37501dcd4a04b80768fc801a8c388428dd8516023819a8ef408f145801247a808ea30419b16180de913800e18fa0ea091868a5c741770788cb104bc0768fc8d4a0038586048ccb20848125006c01a09e410724984aa915874a91140773efa44d006c076857a30e7c69f1e0069ffa041863e8ef886648b912a3eda44e04b8122058cace8dd412f14385560ac41237c69f1ea39810f146828a91541070069ffa00381e2a4d401b01da15e8c3800e078801a32c99b21438b3204185861dea4569118e2e4aca556a39804d041e15e3d2800e9138bc608e8b865ea80065ba401b18fa3be0548686219922e48da54645c8926915801a12aa4461d2a44e2e1903d006c63e8ef886648ba546249a45601a801a12c808f3a4808d006c5168dd9f1a7c7801a20ea42a1f4808f))) (q (q (ReplayFast.packedGroup 6 0xe9c7a11b813621f803500ec136004937a24f812610e801aabc8d0a013891a017803a5db805a63f981a632933a622405b004805e342a5c625c81ca253404f0048d0a68e9a0a0f097f500ec012342aaf21ef891a4b89db20f098e100dc012445801a04987be4de803624f88a226ea396008820218c97f624698e100dc012445801a03387be00fa6ea415888225a8ffe40890160c582ea1c699aa72681424d082fa0f6a52a68299da657871668f4027004a6ea40890160c582ea67681b668f81e6085401f47591da93d9a7e0f79869006c12610e937a24f8766abc813e3018012246805e33d9e0e5dba0927479dd2a9c8012476a52a69f93424a08dfa32e8776227a5d26fd401704487e22fe401324180160848012037801a0a382967179052866401b08480120378a12059401300480de0498a0a13e4013004801e00696ce1fd90c5007e806005401b00680de009801226584ee007889a10983720c783fa0bc826645881f61c28fba060401b00980122658992007889a049841a0dc8019009d37a21d802603784ee00d9a7a65c9a12262a2e500dc0de009801213b8a1600580de4588292136ab3210d402721d802600d80aa1064037aaf8011009c0122269afe67f850a75598be9dcaabe0fe40170058a12241916208480de004ab3266c4017483803600989060378012049899617285ce28586f6005a90280a888a2268876aaf803a0fe831e006862a106837e109403b00480362658a1600980de17286f6a4085ce005a02a21d889a2228126241aabe26983fa0c7801a106842688582f21ec882280b401b0fe80de24b80aa1cd801a35998bd00dc0de0098036241889618d84d500dc0ee97699b1009c90614480dd007cb2a2678011006c1d202a8509004c12600680fa037892e004a1261db9d65006c1260378916247801a2228419004c0de431a126004401ba22937a03788d62818659003c2b697640038498002003801a0158099006c18e003800297690ae43181260068013063841a40994ba02a9d65003c00e4de8a060038012000401b13b891603e40139e39ee5003c2660009c5e00480020069c22003401b004800211b950a2278671004c056000400f1938125002c00a088a1e5002c00a86787c68be400b1f6a6d5000c012acc800e19581b206a81ae09980de3738b3204d90ce6b090c63618d8242a90a60029f2e93189569c9804a34da126408803e13182060ed801a0bd80d6000895a0d4888213d801e34184ca082844216d89fa258932d000c03e00d80260008fc2420a43500de31e3e78fc28c883428c640271f687c27d7a1de25b84c9006c26619580de1df8f8e2518ce20daa3ca8c8a46e009a43d004eb320378dce04d800a004a53a22089e1004c26604d800a19590c6255a8c600380de37390ce42990aa3608d86acc81ae4838d368499022119803e10882060ed801e004848e00682d5009c2ba4dba546141a20687e892612a9f6e1468b7a86c40236c9891a657401b20daae1004ca9634180e23ba400f431865600381b220390260c9400f195800a0038956431400f0b280de0b382c6099865606b800e004801a35889ca92386b6417885d006c012037865606b88c2099401300380de00291f20b282ce964865606b801227786d6981401309982f6002800e37380de19581ae0b282ce96491f20148c7237883460048446716a1260c7401337882c60b28c7200e8466a3589e234e80be1c08f820829271003d20e002c1360d34003049800200381e247c89a9000c126004800a8fc8752000a45e003801a7fe8236090a15e83a8bae50e826a8dd80222cc80261ba8036190a3be198898e3b28ea20de4037002a3f20069ffa090a0ea0038236857800291780122eb802200986ea2cc826a8dd851e50ea4468c3826602190fa2aaa455009c09e06c86f2099402305581ba66f809e1b78265006c012002800e006808a0098c2230a8021009c012002a3f2000a45e3f5a45647c8191008d9b224c85760f3401b004800a8fc8002917a0ea04c822e09ca15d004c126000a45e002a3f2913824a83a823e857824e7fea28e1bb8752016808a0038822a108b321cf82ee305a456004841655ea7220978ae615fa446021a30d004c15650ca8ca1b78a6a0998ae63a1400b078800a0069ff9002c002917800a85786c6004a0ea0038246913877e07c947d006c00a857800291786c61608075002c01a004a0ea002a376000a45e0038232030822a913a28e7fe802218e856e401a3be1dfa45619d86c23af83a254489b25378a9e2b7899a00ea44601e80264aca5562df84f2ab1881a3b688a9009c9b2918940a28fa1ee31d83d25ae4023000a45e00386561ab85821df401b0048002917800e32c801a7fe856e19586ae189401b004a0ea000a45e003822a1dca15d004c0127fea28e000a45e414a3be002a37600380228c38026145858632c877e1b19082857a46200687f1009c0127fe800e008a30e8a3800291790528ef800a8dda45600999b2) (ReplayFast.packedGroup 6 0x378813e00383960ea8882224907637f80d6378a196aa483aa3fc87b21eb804600aa8ea05c8655034c9da7e289ee8b540af22480d5025c00e2368095006c2f600640ab02a8031028c0a2000e12600040a37e39c5a055409745882660288095003c00e00080d1003c016003a23e36e80ed003c4b602b8eae0058dbe003810a0548169042e8aaa6f9fc9037c11603740d704580d5030c11607640bb045929d02dc11603040b304580b902ac11602d40a704580b1026c116a8d409304592ad021c11602a4083045808501cc11601c40770459a7501ac1161d940670458069017c116019405b045805d00cc116016400f0388d22054400b04587421c7805d000c10e05881164318ffe035800a00780022f4873e00581360418c223bc9026420ab3201280322428f260038f8d00cc11648380fe02180c21d98a72343802205f8b8e4ab80c9003cf261aba3ed002c116431902205d902604d8032035800200dab320038efe227831e21f80ba00280620bd86da1674033058803600086420ef803612e90c63aa807600ca65a0544033041889e00c407700d84ba4318eaa32680a604a817a97640330268111000d0c60008032a74a5520ef403301d80023aa9c5a060803612e815200c803612e8eaa00fa5da003889e0ef8efe41681aa020859e07e809100cc03600c810a04c4183041801505ec03e0ad808a4168322706417700590c60418de2373803eacca5da9fd8d3671690221ed92560ad905e21f802a0b48ed234199c60548ede00083be00d863e167415f03ea595052d0fe0124093024811101bc11601b4097057a8e901dcd36005405707583629c3ab1100bc14a025802d012c04a0098055012d0da443804a01d416f03e920d058c162005416b0388106381409f089809d026c22602640930898091059c226086403306b8031058cc3e00c415b30c8031046c44e00c410b0468031003c10a00341572a78a59054ca9e299402f2c2802d052cafa00b41472b6802d050cade00b413f2b0802d04ecefa00b412f2bc802d04acad600b408b2a1802d001c08a0019a61049c94201e408f02380066854057015800668c412325f85d9047c02e3108031045c026012410730d802d034dc5a88f4097025a57a37290c63a98c8e0dd939a00540374318036041902a0344107041a67d044d20e005410f9bd8015042c48a1248001041cdc2005410330a802d03ec45a00c40bf338800602f40f32c1802d00dc12600d90c503bc80a0e440e73ff80433408f1601040db2a0802d00cc03200591f20364033001801600c91f25bd40e334c802d01fda6e001807d004c01208040df0048359012c01201240db00489b5035c01213140d3004864d033c01251340cb0048ab5030c01225840bf0048ab902ec01225640b70048c8102cc01225140ab004949d027c0121df409b0048475024c012119408f0049dd9022c01279940870049a3d01fc01279c407b004990d01dc01268640730049a0901bc01268e406b00497f5019c012692406300489dd017c012676405b004995d015c012785405342d89c260e89020f58a0223383f6418404f0bd801d00ec88e007402f00e802e0018026694403b443802d00dd02a015402f0049a36012802747c8015008cef2305aa7d007c016004801e00890da05b4023004801e00191f26ff401f004998e47c910e667401b00491c5005c0120058dce05e8099005c012005801e0018126026834a008801a68b890a84987a1006c0129ba90564288c9e824976e65c94520cf801a65c9a6a72f8bdea62401f4458017004809a0078012005809a6919e620499e6e0098c9e244891a8499d7d009c0122f7905669190a26d483ba00993ae7484027004843a79d937a24f9a46049976e244891a3599d7e2249909005c012026802600880163dd8f6a0f14023428849600b8052122803e224902a92e8319005c012026801e004809a0059a3a30199da68f8036327802100dc01210e8766342905630190a24d3995d005c012026805e007937a24f905636a90a21c6801679681c674583ba0f9401f849801d005cc0600da126004805e02680166bb4037004809a4de893e10e905636a80263d290a20ee90b200d877674788920f9801e79a40370048daa4de893e0ee830e42c99aa35a93420cf92f26ab803677398ca224801d00dc012049a09221a801e0f24027004a6ea026401f00fa6ea006cf663dc83c5005c012049804e4de893e00581360068d0a0079a3a301802305090c5007c012246805e7819db20088c065d6401700780125db937a271803a22787be428893e3519056013803e049998e682995e676843a0cf8766342813600d9a3a0e28016009a84a68d90ca37a9a3d007c136004976e4de89c6229803a22790a28a586e624f804e0498036a4b83a2006801211c90a20be801e25c860e6b381ca137871286b82a6869401f00482fa41583ba0079cee7728f523018336773a3520479dc5007c0120ee82fa97c9682061801d013c88200ec012)) (q (ReplayFast.packedGroup 5 0x1f587e2234400b0448006002802e4368066005804a03e809234ea86a0529aaa035806a227801e1cf888201c80de015801a0408081002c0160018dc200a802e43680660168d3a00c800a806a86a43281a298b80923ff806a102a4f6227884e0278102009403300b816e019402f00181120d990da005a6f6716806a3168dae00b811a056811e00c80b6020ab2a2c480ca04880a100bc0060058086716806a36b802e01c803e052802a03589ce48a403f02180164369c5a01a802e01c904e013803e007888e035972a9e6878100fd0da0218016716806a00b804e4258072413833a3448c5a9bd8bd2376873e03d9caa46891ae01e93124c891821e290ea29b82560358f4a02d81ce40a94e500bc00634d8dc221f886a417801e03580f626ba2fe469809693d8982423400700b806d000c0062278001009c0be3e380c2059a151001c01647c801e0008d3a00d874237088926aaa6f6483803e0358bd2003844600b910e01d80ce0068102001807e22080ea3659f49006cef203f8d0e28c9ab248081fe1f992de488853d001c09601480f1000c08e0118eee00580361d080264438faa0018d36370a6f6716800e01d808a000805203c80ea026a12601d800600d80d602e831e010890a87c8ffe8f9801a3e3409b00a814a48a80e6035408b00b8ef25d7801e22380d5014ccda022902a17840030388102000404701480163708045023c0264744053005910e029801e00d91f204980063709c5a9bd888e21f807600380d6026831e023805236b890a49a878a49840a7443801647c812603d9c5a9bda12601d800604980d6026831e5d7890a7d6812e87a40030368001028c14a035402f0288015000c00200b406f000806d001c00200140a300091f24438005025d4d604e83f101ec33a053406322980a9004c8a60044053229a7f5013c8a602c404b1698049011e67e012402b42b8049003c04600a80a2005811e0408146050800e013806202580a61ac86a23c9805201e8fc280985328cc407b91aa02227e80f601940533ea8f9e1a5a01e8f489fa43988ae03d804a0148079029d32e3ea8f9e19a80c5025c0621ae86c21ab936618580d222b9c2e012406316782662b88859013c0460288016047804e02540470288016051813e04aa01a0408dfe01191f202f90ce99f80a6018a46a3f0a46d018c84a018404747c8f8d00ac016028812a80680a20058106003802a3199f8e61d888222480aeaa4859900ac016028811e0408106) (ReplayFast.packedGroup 3 0x10e0018016000811d001c0120058022002802600da6f647c800e033807ea2c833201d801e00680d60018039002c0020028015009c016000811a48340230058002370815e008400b056810d000c00200240230238009001c412001401f48f8005006ca320014013443800b005800a47c805d002c01600b806600290da34e80324838446024806200492fa0208026723840601c8cbe333a86a006887e04092d2008801d009d1d6006c00693da55a00c800a483802e01980924be80821118012436806234e9096a1a9c5a224810201a80d65cc884e)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z462:=zu 9 0 [8,11,25] (by decide)
  have Z465:=zu 9 0 [8,13,25] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z689:=zu 13 0 [9,5,45] (by decide)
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
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1479:=zu 28 0 [30,24,60] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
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
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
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
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2452:=zu 47 0 [43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2789:=zu 54 0 [55,52,62] (by decide)
  have Z2792:=zu 54 0 [55,50,62] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  intro h16 h56 h64 h78 h92 h94 h118 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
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
  have good : Claims4 f s32100 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zu 57 0 [49,41,25] (by decide)),(zp false [3,30,39] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R Z746 u16 16),(zp true [7,37] [32] 0 1 (by decide)),(R (zp false [23,30,53] [] 0 0 (by decide)) u118 118),(R Z746 u16 16)⟩,⟨Z1343,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z1343,Z1343⟩,⟨Z2062,(zp true [19,35,62] [] 0 0 (by decide)),Z2062,Z2062⟩⟩,⟨⟨Z161,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128),(R (zp false [5,51,53] [] 0 0 (by decide)) u118 118),Z161⟩,⟨Z985,(zp true [14,38] [32] 0 1 (by decide)),Z985,Z985⟩,⟨(R Z1516 u94 94),(zp true [11,31,38] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk107.2.1.1.2.1.2,(zp true [22,28,35] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z335,(zb 18 0 (by decide)),(zp false [9,39,54] [] 0 0 (by decide)),Z335⟩,⟨Z1102,(zp true [26,47] [32] 0 1 (by decide)),Z1102,Z1102⟩,⟨(R (R Z1646 u16 16) u28 28),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨Z2479,(zp true [28,31,35] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z483,(zb 38 4 (by decide)),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z483⟩,⟨Z1200,(zp true [7,14,28] [] 0 0 (by decide)),Z1200,Z1200⟩,⟨Z1886,(zp true [14,25,62] [] 0 0 (by decide)),Z1886,Z1886⟩,⟨(R u124 Z2668 124),(zp false [23,39] [40] 1 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(R u126 (zu 57 1 [61,41,25] (by decide)) 126),(zp false [5,9,30] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z809,(zp true [11,31] [16] 1 0 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z809⟩,⟨(R u92 Z1390 92),(zp true [11,19,26] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2093,(zp true [21,25,35] [] 0 0 (by decide)),Z2093,Z2093⟩⟩,⟨⟨Z194,(zb 3 0 (by decide)),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z194⟩,⟨Z1016,(zp true [21,26] [32] 0 1 (by decide)),Z1016,Z1016⟩,⟨Z1573,(zp true [11,47,62] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk107.2.1.1.2.2.1,(zp true [22,47,62] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z365,(zb 22 5 (by decide)),(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z365⟩,⟨Z1127,(zp true [31,37] [16] 1 0 (by decide)),Z1127,Z1127⟩,⟨Z1756,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1756,Z1756⟩,⟨bk113.1.1.1.1.2.2,(zp true [28,47,62] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 47 0 (by decide)),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk107.1.1.1.1.1⟩,⟨(R u56 Z1221 56),(zp true [7,21,41] [] 0 0 (by decide)),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1962,(zp true [14,31,35] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨(R u56 Z2750 56),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R u124 (R u92 (zu 59 1 [57,51,27] (by decide)) 92) 124),(zp false [5,17,39] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u124 (R u92 Z1449 92) 124),(zp true [11,22,25] [] 0 0 (by decide)),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨Z2177,(zp true [21,28,47] [] 0 0 (by decide)),Z2177,Z2177⟩⟩,⟨⟨Z261,(zb 7 3 (by decide)),(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z261⟩,⟨(R u92 Z1032 92),(zp true [22,31] [32] 0 0 (by decide)),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1589,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1589,Z1589⟩,⟨bk109.2.1.1.2.2.2,(zp true [25,31,62] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z390,(zb 26 2 (by decide)),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z390⟩,⟨Z1163,(zp true [37,62] [32] 0 1 (by decide)),Z1163,Z1163⟩,⟨bk107.1.1.2.1.2.2,(zp true [14,19,22] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.1,(zp true [35,37,38] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨(R u92 Z594 92),(zb 57 3 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),(R u92 Z594 92)⟩,⟨(R Z1253 u120 120),(zp true [7,26,41] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1996,(zp true [19,21,25] [] 0 0 (by decide)),Z1996,Z1996⟩,⟨(R Z2834 u120 120),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (R u126 (R (zl 61 1 [60,63,57,53,45] (by decide)) u118 118) 126) u128 128),(zp false [5,23,33] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z926,(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),Z926,Z926⟩,⟨Z1479,(zp true [11,25,62] [] 0 0 (by decide)),Z1479,Z1479⟩,⟨bk43.1.2.2.1.2.1,(zp true [21,41,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 13 2 (by decide)),(zp false [9,23,30] [] 0 0 (by decide)),(R Z297 u78 78)⟩,⟨Z1076,(zp true [25,37] [32] 0 1 (by decide)),Z1076,Z1076⟩,⟨Z1613,(R (zp true [13,21,41] [] 0 0 (by decide)) u78 78),Z1613,Z1613⟩,⟨(R u126 bk109.2.2.1.1.2 126),(zp true [26,28,62] [] 0 0 (by decide)),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩⟩,⟨⟨Z429,(zb 33 4 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),Z429⟩,⟨Z1183,(zp true [7,11,62] [] 0 0 (by decide)),Z1183,Z1183⟩,⟨Z1864,(zp true [14,21,47] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨bk49.2.1.1.1.2.1,(zp true [41,47,62] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [7,13] [16] 1 0 (by decide)) u78 78),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk45.1.1.1.1.2.1⟩,⟨Z1312,(zp true [7,37,38] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2044,(zp true [19,25,31] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨(R u64 (R u56 Z2851 56) 64),(zp false [3,18,54] [] 0 0 (by decide)),(R u64 (R u56 Z2851 56) 64),(R u64 (R u56 Z2851 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R (R (zl 57 0 [59,61,49,41,25] (by decide)) u60 60) u62 62),(R (zp false [3,39,53] [] 0 0 (by decide)) u118 118),bk1.1.1.2.1.2.1⟩,⟨Z750,(zp true [7,62] [32] 0 1 (by decide)),(R (zp false [23,51,53] [] 0 0 (by decide)) u118 118),Z750⟩,⟨Z1353,(zp true [11,14,26] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨(R u56 Z2066 56),(zp true [19,47,62] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩⟩,⟨⟨Z172,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),(zp false [6,9,23] [] 0 0 (by decide)),Z172⟩,⟨Z990,(zp true [14,62] [32] 0 1 (by decide)),Z990,Z990⟩,⟨Z1522,(zp true [11,35,38] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk43.2.1.2.1.1,(zp true [22,28,62] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z348,(zb 18 4 (by decide)),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z348⟩,⟨Z1106,(zp true [28,31] [32] 0 1 (by decide)),Z1106,Z1106⟩,⟨(R u92 Z1668 92),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R Z2485 u128 128),(zp true [28,31,47] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z501,(zb 41 2 (by decide)),(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z501⟩,⟨(R u56 Z1208 56),(zp true [7,14,62] [] 0 0 (by decide)),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨bk45.1.1.2.2.1,(zp true [14,26,37] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2681,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2681,Z2681⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R u124 bk107.2.2.2.2.1.1 124),(R (zp false [5,9,53] [] 0 0 (by decide)) u118 118),bk65.1.1.2.2.2.2⟩,⟨Z813,(zp true [11,37] [32] 0 1 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z813⟩,⟨(R u92 Z1394 92),(zp true [11,19,62] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R Z2100 u120 120),(zp true [21,25,47] [] 0 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 3 5 (by decide)),(zp false [6,23,54] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨(R u92 Z1020 92),(zp true [21,41] [16] 1 0 (by decide)),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1577,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1577,Z1577⟩,⟨bk45.2.1.1.1.1,(zp true [25,26,41] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨(R Z377 u16 16),(zb 23 4 (by decide)),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R Z377 u16 16)⟩,⟨(R (R Z1145 u94 94) u118 118),(zp true [31,41] [32] 0 1 (by decide)),(R (R Z1145 u94 94) u118 118),(R (R Z1145 u94 94) u118 118)⟩,⟨Z1774,(R (zp true [13,35,62] [] 0 0 (by decide)) u78 78),Z1774,Z1774⟩,⟨bk113.1.1.2.1.2.1,(zp true [31,35,47] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(m.conC 10 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),bk107.1.1.2.1.2.1⟩,⟨Z1230,(zp true [7,22,28] [] 0 0 (by decide)),Z1230,Z1230⟩,⟨Z1967,(zp true [14,31,47] [] 0 0 (by decide)),Z1967,Z1967⟩,⟨(R u56 Z2792 56),(zp false [3,9,23] [] 0 0 (by decide)),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.sepC 60 (by decide)),(zp false [5,18,23] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u124 (R u92 Z1455 92) 124),(zp true [11,22,37] [] 0 0 (by decide)),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨Z2196,(zp true [21,31,38] [] 0 0 (by decide)),Z2196,Z2196⟩⟩,⟨⟨Z267,(zb 9 0 (by decide)),(zp false [9,17,23] [] 0 0 (by decide)),Z267⟩,⟨Z1038,(zp true [22,41] [32] 0 1 (by decide)),Z1038,Z1038⟩,⟨Z1599,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1599,Z1599⟩,⟨bk109.1.2.1.1.2,(zp true [25,37,47] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z394,(zb 28 4 (by decide)),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),Z394⟩,⟨Z1167,(zp true [41,47] [32] 0 1 (by decide)),Z1167,Z1167⟩,⟨bk107.1.1.2.2.2.1,(zp true [14,19,31] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.2.2.2.1,(zp true [35,38,47] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z602,(m.conC 0 (by decide)),(R (zp false [18,51,53] [] 0 0 (by decide)) u118 118),Z602⟩,⟨Z1266,(zp true [7,28,37] [] 0 0 (by decide)),Z1266,Z1266⟩,⟨Z2018,(zp true [19,21,35] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R Z2838 u120 120),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R u126 (R (R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94) u118 118) 126),(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),bk65.2.1.2.1.1⟩,⟨Z932,(zp true [14,21] [16] 1 0 (by decide)),Z932,Z932⟩,⟨Z1489,(zp true [11,26,37] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk43.2.1.1.2.1.2,(zp true [22,25,31] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨Z308,(zb 14 0 (by decide)),(R (zp false [9,23,53] [] 0 0 (by decide)) u118 118),Z308⟩,⟨Z1089,(zp true [25,47] [16] 1 0 (by decide)),Z1089,Z1089⟩,⟨Z1617,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1617,Z1617⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp true [26,31,41] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 35 1 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1187,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨Z1873,(zp true [14,22,35] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.1.2.1.2.1,(zp false [9,17] [40] 1 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,14] [32] 0 0 (by decide)),(R (zp false [20,51,53] [] 0 0 (by decide)) u118 118),bk109.1.1.1.1.1⟩,⟨Z1316,(zp true [7,41,62] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2049,(zp true [19,26,28] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (zp false [3,20,53] [] 0 0 (by decide)) u118 118),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u126 (R u124 (zu 57 1 [59,61,49] (by decide)) 124) 126),(zp false [3,51,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z756,(zp true [11,21] [16] 1 0 (by decide)),(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z756⟩,⟨Z1378,(zp true [11,14,37] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨Z2077,(zp true [21,22,37] [] 0 0 (by decide)),Z2077,Z2077⟩⟩,⟨⟨Z186,(zb 0 1 (by decide)),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z186⟩,⟨Z996,(zp true [19,31] [16] 1 0 (by decide)),Z996,Z996⟩,⟨Z1530,(zp true [11,37,41] [] 0 0 (by decide)),Z1530,Z1530⟩,⟨bk107.2.1.2.1.2.2,(zp true [22,31,47] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z352,(zb 19 5 (by decide)),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z352⟩,⟨Z1110,(zp true [28,41] [32] 0 1 (by decide)),Z1110,Z1110⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [13,28,37] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.1.2.2.1,(zp true [28,37,41] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z509,(zb 42 0 (by decide)),(zp false [17,30,54] [] 0 0 (by decide)),Z509⟩,⟨Z1212,(zp true [7,19,41] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨bk109.1.1.2.2.1,(zp true [14,26,62] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.1.2.2.2.1,(zp false [3,5,9] [] 0 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,bk107.2.2.2.1.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.2⟩,⟨Z823,(zp true [11,47] [16] 0 0 (by decide)),(R (R (zp false [29,53,57] [] 0 0 (by decide)) u94 94) u118 118),Z823⟩,⟨(R u92 Z1440 92),(zp true [11,21,28] [] 0 0 (by decide)),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp true [21,26,37] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 5 4 (by decide)),(zp false [6,30,54] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨(R u92 Z1024 92),(zp true [21,62] [16] 1 0 (by decide)),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1581,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1581,Z1581⟩,⟨bk45.1.2.1.2.1,(zp true [25,28,41] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z381,(zb 24 3 (by decide)),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),Z381⟩,⟨Z1149,(zp true [31,62] [32] 0 1 (by decide)),Z1149,Z1149⟩,⟨Z1780,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1780,Z1780⟩,⟨bk113.1.1.2.2.2.1,(zp true [31,37,47] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z559,(zb 51 1 (by decide)),(zp false [18,24,39] [] 0 0 (by decide)),Z559⟩,⟨Z1238,(zp true [7,22,47] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨Z1982,(zp true [14,37,41] [] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2807,(zp false [3,9,33] [] 0 0 (by decide)),Z2807,Z2807⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R u126 bk109.2.2.2.1.2.2 126),(zp false [5,20,24] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z898,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z898,Z898⟩,⟨(R u92 Z1460 92),(zp true [11,25,26] [] 0 0 (by decide)),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨Z2203,(zp true [21,35,41] [] 0 0 (by decide)),Z2203,Z2203⟩⟩,⟨⟨Z272,(zb 11 0 (by decide)),(zp false [9,17,57] [] 0 0 (by decide)),Z272⟩,⟨Z1063,(zp true [22,62] [32] 0 1 (by decide)),Z1063,Z1063⟩,⟨Z1604,(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),Z1604,Z1604⟩,⟨bk45.2.2.1.1.2.1,(zp true [25,38,62] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z398,(zb 31 1 (by decide)),(R (R (zp false [15,53,54] [] 0 0 (by decide)) u16 16) u118 118),Z398⟩,⟨Z1175,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z1175,Z1175⟩,⟨Z1841,(zp true [14,21,25] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.1.2.1.2.2.1,(zp true [37,38,41] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R u92 Z608 92),(m.conC 6 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),(R u92 Z608 92)⟩,⟨Z1281,(zp true [7,31,35] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨Z2026,(zp true [19,21,62] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨(R u56 Z2843 56),(zp false [3,17,54] [] 0 0 (by decide)),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R u64 (zu 62 0 [63,58,30] (by decide)) 64),(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.1⟩,⟨Z957,(zp true [14,25] [16] 1 0 (by decide)),Z957,Z957⟩,⟨Z1504,(zp true [11,28,31] [] 0 0 (by decide)),Z1504,Z1504⟩,⟨bk107.1.2.2.2.1.1,(zp true [22,25,41] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z318,(zb 14 4 (by decide)),(zp false [9,24,57] [] 0 0 (by decide)),Z318⟩,⟨Z1094,(zp true [26,28] [16] 1 0 (by decide)),Z1094,Z1094⟩,⟨Z1621,(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),Z1621,Z1621⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp true [26,35,62] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z465,(zb 36 2 (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z465⟩,⟨Z1191,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨Z1877,(zp true [14,22,62] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z689,(zp true [7,25] [32] 0 1 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z689⟩,⟨Z1326,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z1326,Z1326⟩,⟨Z2053,(zp true [19,28,37] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2893,(zp false [3,23,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R u124 (zu 57 1 [59,49,25] (by decide)) 124),(zp false [5,9,17] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z774,(zp true [11,26] [32] 0 1 (by decide)),(R (zp false [24,30,53] [] 0 0 (by decide)) u118 118),Z774⟩,⟨(R Z1385 u28 28),(zp true [11,14,62] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2084,(zp true [21,22,62] [] 0 0 (by decide)),Z2084,Z2084⟩⟩,⟨⟨Z190,(m.conC 4 (by decide)),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z190⟩,⟨Z1005,(zp true [19,62] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨(R Z1541 u62 62),(zp true [11,38,47] [] 0 0 (by decide)),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk107.2.1.2.2.2.1,(zp true [22,37,62] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z357,(zb 20 3 (by decide)),(R (zp false [15,18,24] [] 0 0 (by decide)) u16 16),Z357⟩,⟨Z1114,(zp true [28,62] [16] 1 0 (by decide)),Z1114,Z1114⟩,⟨Z1742,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(zp true [28,38,47] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 44 0 (by decide)),(R (zp false [17,53,54] [] 0 0 (by decide)) u118 118),bk43.1.1.1.1.1⟩,⟨(R u56 Z1217 56),(zp true [7,21,26] [] 0 0 (by decide)),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z1943,(zp true [14,28,38] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,5,23] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R u124 (zu 59 1 [58,57,51] (by decide)) 124),(zp false [5,17,23] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R Z827 u78 78),(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(zp false [33,51,54] [] 0 0 (by decide)),(R Z827 u78 78)⟩,⟨(R u92 Z1445 92),(zp true [11,21,38] [] 0 0 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [21,26,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 6 4 (by decide)),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk65.2.2.1.1.1⟩,⟨Z1028,(zp true [22,28] [16] 1 0 (by decide)),Z1028,Z1028⟩,⟨Z1585,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1585,Z1585⟩,⟨bk109.1.2.2.2.2.1,(zp true [25,31,37] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z386,(zb 25 2 (by decide)),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),Z386⟩,⟨Z1159,(zp true [37,38] [32] 0 1 (by decide)),Z1159,Z1159⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2522,(zp true [31,38,62] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(m.conC 3 (by decide)),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1249 u120 120),(zp true [7,25,47] [] 0 0 (by decide)),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R Z1992 u118 118),(zp true [14,38,62] [] 0 0 (by decide)),(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2830,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),Z2830,Z2830⟩⟩⟩,⟨⟨⟨Z88,bk109.2.2.2.2.2.2,(zp false [5,20,51] [] 0 0 (by decide)),Z88⟩,⟨Z908,(R (zp true [13,38] [32] 0 1 (by decide)) u78 78),Z908,Z908⟩,⟨Z1471,(zp true [11,25,37] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk43.1.2.2.2.2.2,(zp true [21,37,62] [] 0 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩⟩,⟨⟨Z292,(zb 11 4 (by decide)),(zp false [9,18,54] [] 0 0 (by decide)),Z292⟩,⟨Z1068,(zp true [25,31] [16] 1 0 (by decide)),Z1068,Z1068⟩,⟨Z1608,(R (zp true [13,21,31] [] 0 0 (by decide)) u78 78),Z1608,Z1608⟩,⟨bk45.2.1.2.1.2.2,(zp true [26,28,31] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z402,(zb 33 0 (by decide)),(zp false [17,18,30] [] 0 0 (by decide)),Z402⟩,⟨Z1179,(zp true [7,11,28] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨Z1858,(zp true [14,21,35] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨(R Z2574 u118 118),(zp true [37,47,62] [] 0 0 (by decide)),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z613,(zb 62 4 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z613⟩,⟨Z1304,(zp true [7,31,47] [] 0 0 (by decide)),Z1304,Z1304⟩,⟨Z2035,(zp true [19,22,47] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨(R u56 Z2847 56),(zp false [3,18,30] [] 0 0 (by decide)),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩⟩,⟨⟨⟨Z147,(zu 62 1 [58,54,30] (by decide)),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),Z147⟩,⟨Z962,(zp true [14,31] [16] 1 0 (by decide)),Z962,Z962⟩,⟨Z1510,(zp true [11,28,47] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk107.2.1.1.2.1.1,(zp true [22,26,41] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩⟩,⟨⟨Z326,(zb 17 2 (by decide)),(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),Z326⟩,⟨Z1098,(zp true [26,38] [32] 0 1 (by decide)),Z1098,Z1098⟩,⟨Z1625,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1625,Z1625⟩,⟨Z2435,(zp true [26,38,62] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z475,(zb 38 0 (by decide)),(R (zp false [17,23,53] [] 0 0 (by decide)) u118 118),Z475⟩,⟨Z1195,(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),Z1195,Z1195⟩,⟨Z1882,(zp true [14,25,35] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨(R u56 Z2647 56),(zp false [18,23] [40] 1 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z695 u16 16),(zp true [7,28] [32] 0 1 (by decide)),(R (R (zp false [23,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R Z695 u16 16)⟩,⟨(R u92 Z1336 92),(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u56 Z2057 56),(zp true [19,31,37] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R (R (zl 57 0 [56,59,61,49,25] (by decide)) u60 60) u62 62),(zp false [3,30,51] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R Z747 u16 16),(zp true [7,47] [32] 0 0 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),(R Z747 u16 16)⟩,⟨(R u92 Z1347 92),(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u56 Z2063 56),(zp true [19,37,41] [] 0 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩⟩,⟨⟨Z162,(zl 62 1 [60,58,54,46,30] (by decide)),(R (zp false [5,53,54] [] 0 0 (by decide)) u118 118),Z162⟩,⟨Z986,(zp true [14,41] [16] 1 0 (by decide)),Z986,Z986⟩,⟨(R Z1517 u94 94),(zp true [11,31,41] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2241 107),(zp true [22,28,37] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z336,(zb 18 1 (by decide)),(zp false [9,51,54] [] 0 0 (by decide)),Z336⟩,⟨Z1103,(zp true [26,62] [16] 1 0 (by decide)),Z1103,Z1103⟩,⟨(R u92 Z1656 92),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R Z2482 u128 128),(zp true [28,31,37] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z484,(zb 38 5 (by decide)),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z484⟩,⟨Z1201,(zp true [7,14,31] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z1887,(zp true [14,26,28] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨(R u124 Z2669 124),(zp false [23,51] [40] 1 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zu 57 1 [49,41,25] (by decide)),(zp false [5,9,33] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z810,(zp true [11,31] [32] 0 0 (by decide)),(R (R (zp false [29,33,53] [] 0 0 (by decide)) u94 94) u118 118),Z810⟩,⟨(R u92 Z1391 92),(zp true [11,19,28] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2097,(zp true [21,25,37] [] 0 0 (by decide)),Z2097,Z2097⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 3 1 (by decide)),(zp false [6,20,30] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨(R u92 Z1017 92),(zp true [21,28] [16] 1 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1574,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1574,Z1574⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp true [25,26,28] [] 0 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩⟩,⟨⟨Z366,(zb 23 0 (by decide)),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),Z366⟩,⟨Z1133,(zp true [31,37] [32] 0 1 (by decide)),Z1133,Z1133⟩,⟨Z1768,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1768,Z1768⟩,⟨bk113.1.1.1.1.2.1,(zp true [31,35,37] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 47 1 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1222,(zp true [7,21,62] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z1964,(zp true [14,31,37] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨(R Z2759 u62 62),(zp false [3,6,39] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R u124 (R u92 (zu 59 1 [57,43,27] (by decide)) 92) 124),(zp false [5,17,51] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [13,22] [32] 0 1 (by decide)) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u92 Z1450 92),(zp true [11,22,28] [] 0 0 (by decide)),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨Z2178,(zp true [21,28,62] [] 0 0 (by decide)),Z2178,Z2178⟩⟩,⟨⟨Z262,(zb 7 5 (by decide)),(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z262⟩,⟨(R u92 Z1033 92),(zp true [22,31] [32] 0 1 (by decide)),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1590,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1590,Z1590⟩,⟨bk109.1.2.2.1.1,(zp true [25,35,41] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z391,(zb 26 4 (by decide)),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),Z391⟩,⟨Z1164,(zp true [38,41] [32] 0 1 (by decide)),Z1164,Z1164⟩,⟨bk107.1.1.2.2.1.2,(zp true [14,19,25] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.2.2,(zp true [35,37,41] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z596,(zb 57 4 (by decide)),(R (zp false [18,30,53] [] 0 0 (by decide)) u118 118),Z596⟩,⟨Z1254,(zp true [7,26,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2006,(zp true [19,21,26] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R Z2835 u120 120),(zp false [3,17,18] [] 0 0 (by decide)),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(R (R u126 (R (R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94) u118 118) 126) u128 128),(zp false [5,23,51] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z929,(R (zp true [13,62] [16] 1 0 (by decide)) u78 78),Z929,Z929⟩,⟨Z1484,(zp true [11,26,28] [] 0 0 (by decide)),Z1484,Z1484⟩,⟨bk43.1.2.2.1.2.2,(zp true [21,47,62] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩⟩,⟨⟨(R Z298 u78 78),(zb 13 3 (by decide)),(zp false [9,23,33] [] 0 0 (by decide)),(R Z298 u78 78)⟩,⟨Z1077,(zp true [25,38] [16] 1 0 (by decide)),Z1077,Z1077⟩,⟨Z1614,(R (zp true [13,21,47] [] 0 0 (by decide)) u78 78),Z1614,Z1614⟩,⟨bk109.2.1.2.2.1,(zp true [26,31,35] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 33 5 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1184,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),Z1184,Z1184⟩,⟨Z1866,(zp true [14,21,62] [] 0 0 (by decide)),Z1866,Z1866⟩,⟨bk49.2.1.1.1.1,(zp false [3,39] [40] 1 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,13] [32] 0 0 (by decide)) u78 78),(R (zp false [20,30,53] [] 0 0 (by decide)) u118 118),bk45.1.1.1.2.2.1⟩,⟨Z1313,(zp true [7,37,47] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2046,(zp true [19,25,35] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨(R u56 Z2852 56),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(R u126 (R u124 (zu 57 1 [56,59,61] (by decide)) 124) 126),(zp false [3,39,54] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z752,(R (zp true [11,13] [16] 1 0 (by decide)) u78 78),(zp false [23,51,54] [] 0 0 (by decide)),Z752⟩,⟨(R Z1358 u94 94),(zp true [11,14,28] [] 0 0 (by decide)),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u56 Z2068 56),(zp true [21,22,25] [] 0 0 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩⟩,⟨⟨Z176,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64),(zp false [6,9,30] [] 0 0 (by decide)),Z176⟩,⟨Z992,(zp true [19,21] [16] 1 0 (by decide)),Z992,Z992⟩,⟨Z1524,(zp true [11,35,41] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk43.2.1.2.2.2.1,(zp true [22,31,37] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨Z349,(zb 18 5 (by decide)),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z349⟩,⟨Z1107,(zp true [28,35] [32] 0 1 (by decide)),Z1107,Z1107⟩,⟨(R (R Z1675 u94 94) u128 128),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R Z2486 u128 128),(zp true [28,31,62] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R Z506 u78 78),(zb 41 3 (by decide)),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R Z506 u78 78)⟩,⟨Z1209,(zp true [7,19,21] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨bk45.1.2.1.1.1,(zp true [14,26,38] [] 0 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [29,53] [40] 0 0 (by decide)) u94 94) u118 118),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R u124 bk107.2.2.2.2.1.2 124),(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.1⟩,⟨Z820,(zp true [11,38] [32] 0 1 (by decide)),(R (R (zp false [29,51,53] [] 0 0 (by decide)) u94 94) u118 118),Z820⟩,⟨(R u92 Z1395 92),(zp true [11,21,22] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R Z2101 u120 120),(zp true [21,25,62] [] 0 0 (by decide)),(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 5 0 (by decide)),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.1.2⟩,⟨Z1021,(zp true [21,41] [32] 0 1 (by decide)),Z1021,Z1021⟩,⟨Z1578,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1578,Z1578⟩,⟨bk45.1.2.2.1.2.2,(zp true [25,26,47] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨(R Z378 u16 16),(zb 24 0 (by decide)),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1146 u94 94) u118 118),(zp true [31,47] [16] 1 0 (by decide)),(R (R Z1146 u94 94) u118 118),(R (R Z1146 u94 94) u118 118)⟩,⟨Z1775,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),Z1775,Z1775⟩,⟨bk113.1.1.2.1.1,(zp true [31,35,62] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 48 0 (by decide)),(zp false [18,23,54] [] 0 0 (by decide)),bk107.1.1.1.2.1.2⟩,⟨Z1232,(zp true [7,22,31] [] 0 0 (by decide)),Z1232,Z1232⟩,⟨Z1969,(zp true [14,31,62] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨(R u56 Z2795 56),(zp false [3,9,24] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,bk45.2.2.2.2.1.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [13,28] [16] 1 0 (by decide)) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u124 (R u92 Z1457 92) 124),(zp true [11,22,41] [] 0 0 (by decide)),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨Z2199,(zp true [21,31,41] [] 0 0 (by decide)),Z2199,Z2199⟩⟩,⟨⟨Z268,(zb 9 2 (by decide)),(zp false [9,17,24] [] 0 0 (by decide)),Z268⟩,⟨Z1044,(zp true [22,47] [16] 1 0 (by decide)),Z1044,Z1044⟩,⟨Z1600,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1600,Z1600⟩,⟨bk109.2.1.2.1.1,(zp true [25,37,62] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z395,(zb 29 2 (by decide)),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),Z395⟩,⟨Z1170,(zp true [41,62] [32] 0 1 (by decide)),Z1170,Z1170⟩,⟨bk107.1.2.1.1.1,(zp true [14,19,47] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.1.2.1.1.2.2,(zp true [35,41,47] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R u92 Z603 92),(m.conC 1 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),(R u92 Z603 92)⟩,⟨Z1267,(zp true [7,28,41] [] 0 0 (by decide)),Z1267,Z1267⟩,⟨Z2020,(zp true [19,21,37] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨Z2839,(zp false [3,17,30] [] 0 0 (by decide)),Z2839,Z2839⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R u126 (R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u118 118) 126) u128 128),(zp false [5,24,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z933,(zp true [14,21] [32] 0 0 (by decide)),Z933,Z933⟩,⟨Z1490,(zp true [11,26,41] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R u43 Z2225 43),(zp true [22,25,35] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z309,(zb 14 1 (by decide)),(zp false [9,23,54] [] 0 0 (by decide)),Z309⟩,⟨Z1090,(zp true [25,47] [32] 0 1 (by decide)),Z1090,Z1090⟩,⟨Z1618,(R (zp true [13,22,28] [] 0 0 (by decide)) u78 78),Z1618,Z1618⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp true [26,31,47] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z455,(zb 35 2 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),Z455⟩,⟨Z1188,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z1188,Z1188⟩,⟨Z1874,(zp true [14,22,38] [] 0 0 (by decide)),Z1874,Z1874⟩,⟨bk113.2.1.2.1.1,(zp false [9,23] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,14] [32] 0 1 (by decide)),(R (zp false [20,53,54] [] 0 0 (by decide)) u118 118),bk109.1.1.1.2.2.2⟩,⟨Z1317,(zp true [7,47,62] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2050,(zp true [19,26,47] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨(R u64 (R u56 Z2858 56) 64),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u126 (R u124 (zu 57 1 [59,61,41] (by decide)) 124) 126),(R (zp false [3,53,54] [] 0 0 (by decide)) u118 118),bk65.1.1.1.2.1⟩,⟨Z758,(zp true [11,21] [32] 0 1 (by decide)),(R (zp false [24,29,33] [] 0 0 (by decide)) u94 94),Z758⟩,⟨(R Z1381 u28 28),(zp true [11,14,38] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2079,(zp true [21,22,38] [] 0 0 (by decide)),Z2079,Z2079⟩⟩,⟨⟨Z187,(zb 0 2 (by decide)),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),Z187⟩,⟨Z999,(zp true [19,31] [32] 0 1 (by decide)),Z999,Z999⟩,⟨Z1531,(zp true [11,37,47] [] 0 0 (by decide)),Z1531,Z1531⟩,⟨bk107.2.1.2.1.2.1,(zp true [22,31,62] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z353,(zb 20 0 (by decide)),(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u118 118),Z353⟩,⟨Z1111,(zp true [28,47] [16] 1 0 (by decide)),Z1111,Z1111⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [13,28,38] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.2.1.2.1,(zp true [28,37,47] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R Z510 u78 78),(zb 42 1 (by decide)),(R (zp false [17,39,53] [] 0 0 (by decide)) u118 118),(R Z510 u78 78)⟩,⟨(R u56 Z1214 56),(zp true [7,19,62] [] 0 0 (by decide)),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨bk109.1.1.2.2.2.2,(zp true [14,28,31] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.2.2.1.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,bk107.2.2.2.2.2.2,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk1.1.2.1.2.2.1⟩,⟨(R Z824 u78 78),(zp true [11,47] [32] 0 0 (by decide)),(R (zp false [30,51,53] [] 0 0 (by decide)) u118 118),(R Z824 u78 78)⟩,⟨(R u92 Z1441 92),(zp true [11,21,31] [] 0 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [21,26,38] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 6 0 (by decide)),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.2.1⟩,⟨Z1025,(zp true [21,62] [32] 0 1 (by decide)),Z1025,Z1025⟩,⟨Z1582,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1582,Z1582⟩,⟨bk45.2.1.1.2.2.2,(zp true [25,28,47] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z382,(zb 24 4 (by decide)),(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z382⟩,⟨Z1154,(zp true [35,41] [16] 1 0 (by decide)),Z1154,Z1154⟩,⟨Z1781,(R (zp true [13,38,41] [] 0 0 (by decide)) u78 78),Z1781,Z1781⟩,⟨bk113.1.2.1.1.2.2,(zp true [31,37,62] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z565,(zb 51 5 (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),Z565⟩,⟨Z1239,(zp true [7,22,62] [] 0 0 (by decide)),Z1239,Z1239⟩,⟨Z1987,(zp true [14,37,47] [] 0 0 (by decide)),Z1987,Z1987⟩,⟨Z2827,(zp false [3,9,39] [] 0 0 (by decide)),Z2827,Z2827⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R u126 bk109.2.2.2.1.2.1 126),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨Z905,(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),Z905,Z905⟩,⟨Z1466,(zp true [11,25,28] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨Z2204,(zp true [21,35,47] [] 0 0 (by decide)),Z2204,Z2204⟩⟩,⟨⟨Z273,(zb 11 1 (by decide)),(zp false [9,18,23] [] 0 0 (by decide)),Z273⟩,⟨Z1064,(zp true [25,26] [32] 0 1 (by decide)),Z1064,Z1064⟩,⟨Z1605,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1605,Z1605⟩,⟨bk45.2.2.1.1.1,(zp true [25,41,47] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z399,(zb 31 2 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),Z399⟩,⟨Z1176,(zp true [7,11,21] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨Z1850,(zp true [14,21,26] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.1.1,(zp true [37,38,47] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z609,(zb 62 1 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u118 118),Z609⟩,⟨Z1292,(zp true [7,31,37] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2028,(zp true [19,22,26] [] 0 0 (by decide)),Z2028,Z2028⟩,⟨(R u56 Z2844 56),(zp false [3,18,20] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R u64 (zu 62 0 [63,54,30] (by decide)) 64),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.2⟩,⟨Z958,(zp true [14,25] [32] 0 1 (by decide)),Z958,Z958⟩,⟨Z1506,(zp true [11,28,35] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk107.1.2.2.1.2.1,(zp true [22,25,47] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z320,(zb 14 5 (by decide)),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z320⟩,⟨Z1095,(zp true [26,28] [32] 0 1 (by decide)),Z1095,Z1095⟩,⟨Z1622,(R (zp true [13,22,47] [] 0 0 (by decide)) u78 78),Z1622,Z1622⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp true [26,37,41] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z466,(zb 37 0 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),Z466⟩,⟨Z1192,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z1192,Z1192⟩,⟨Z1879,(zp true [14,25,26] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R Z692 u16 16),(zp true [7,26] [16] 1 0 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R Z692 u16 16)⟩,⟨Z1327,(R (zp true [11,13,22] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨Z2054,(zp true [19,28,47] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨bk49.2.2.2.1.1,(zp false [3,23,54] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R u124 (zu 57 1 [59,41,25] (by decide)) 124),(zp false [5,9,23] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z775,(zp true [11,28] [16] 1 0 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z775⟩,⟨(R u92 Z1387 92),(zp true [11,19,21] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2086,(zp true [21,25,26] [] 0 0 (by decide)),Z2086,Z2086⟩⟩,⟨⟨Z191,(zb 0 5 (by decide)),(zp false [6,18,30] [] 0 0 (by decide)),Z191⟩,⟨Z1008,(zp true [21,25] [16] 1 0 (by decide)),Z1008,Z1008⟩,⟨(R Z1544 u62 62),(zp true [11,38,62] [] 0 0 (by decide)),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(zp true [22,38,62] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩⟩,⟨⟨Z359,(zb 20 4 (by decide)),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),Z359⟩,⟨Z1115,(zp true [28,62] [32] 0 1 (by decide)),Z1115,Z1115⟩,⟨Z1743,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1743,Z1743⟩,⟨bk113.1.1.1.2.1,(zp true [28,38,62] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zb 44 1 (by decide)),(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk43.1.1.1.1.2.1⟩,⟨Z1218,(zp true [7,21,28] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨Z1950,(zp true [14,28,41] [] 0 0 (by decide)),Z1950,Z1950⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R u124 (R u92 (zu 59 1 [58,57,27] (by decide)) 92) 124),(zp false [5,17,24] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R Z829 u78 78),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R (zp false [33,53,54] [] 0 0 (by decide)) u118 118),(R Z829 u78 78)⟩,⟨(R u124 (R u92 Z1446 92) 124),(zp true [11,21,41] [] 0 0 (by decide)),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨Z2155,(zp true [21,28,31] [] 0 0 (by decide)),Z2155,Z2155⟩⟩,⟨⟨Z247,(zb 7 0 (by decide)),(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z247⟩,⟨(R u92 Z1029 92),(zp true [22,28] [32] 0 0 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1586,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1586,Z1586⟩,⟨bk109.1.2.2.2.1,(zp true [25,31,38] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z387,(zb 25 4 (by decide)),(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z387⟩,⟨Z1160,(zp true [37,41] [16] 1 0 (by decide)),Z1160,Z1160⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [13,41,62] [] 0 0 (by decide)) u78 78),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.1.2.1.2.2.2,(zp true [31,41,47] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨(R Z589 u28 28),(m.conC 9 (by decide)),(R (R (zp false [18,29,53] [] 0 0 (by decide)) u94 94) u118 118),(R Z589 u28 28)⟩,⟨(R Z1250 u120 120),(zp true [7,25,62] [] 0 0 (by decide)),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R Z1993 u118 118),(zp true [14,41,47] [] 0 0 (by decide)),(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨Z2831,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),Z2831,Z2831⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,bk109.2.2.2.2.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u118 118),bk1.2.1.2.1.2.2⟩,⟨Z920,(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),Z920,Z920⟩,⟨Z1474,(zp true [11,25,38] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨bk43.1.2.2.2.1.2,(zp true [21,38,41] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩⟩,⟨⟨(R Z294 u78 78),(zb 11 5 (by decide)),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R Z294 u78 78)⟩,⟨Z1070,(zp true [25,31] [32] 0 1 (by decide)),Z1070,Z1070⟩,⟨Z1610,(R (zp true [13,21,35] [] 0 0 (by decide)) u78 78),Z1610,Z1610⟩,⟨bk45.2.1.2.1.1,(zp true [26,28,37] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z405,(zb 33 1 (by decide)),(zp false [17,18,39] [] 0 0 (by decide)),Z405⟩,⟨Z1180,(zp true [7,11,31] [] 0 0 (by decide)),Z1180,Z1180⟩,⟨Z1859,(zp true [14,21,37] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨Z2575,(zp true [38,41,47] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨Z618,(zb 62 5 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z618⟩,⟨Z1305,(zp true [7,31,62] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨Z2038,(zp true [19,22,62] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [3,18,39] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨Z158,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),(zp false [5,30,39] [] 0 0 (by decide)),Z158⟩,⟨Z980,(zp true [14,31] [32] 0 1 (by decide)),Z980,Z980⟩,⟨(R Z1513 u94 94),(zp true [11,28,62] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk107.2.1.1.1.2.1,(zp true [22,26,47] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩⟩,⟨⟨Z328,(zb 17 3 (by decide)),(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),Z328⟩,⟨Z1099,(zp true [26,41] [16] 1 0 (by decide)),Z1099,Z1099⟩,⟨Z1627,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1627,Z1627⟩,⟨(R u64 Z2452 64),(zp true [26,41,47] [] 0 0 (by decide)),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z477,(zb 38 1 (by decide)),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z477⟩,⟨Z1196,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z1196,Z1196⟩,⟨Z1883,(zp true [14,25,37] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨(R Z2652 u60 60),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z696,(zp true [7,31] [16] 1 0 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z696⟩,⟨(R u92 Z1337 92),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u56 Z2059 56),(zp true [19,31,41] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R (zl 57 0 [56,59,49,41,25] (by decide)) u60 60),(zp false [3,33,39] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R Z748 u16 16),(zp true [7,47] [32] 0 1 (by decide)),(R (zp false [23,33,53] [] 0 0 (by decide)) u118 118),(R Z748 u16 16)⟩,⟨(R u92 Z1348 92),(zp true [11,14,21] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2064,(zp true [19,41,47] [] 0 0 (by decide)),Z2064,Z2064⟩⟩,⟨⟨Z163,(R u64 (R u56 (zu 63 0 [62,55,47] (by decide)) 56) 64),(R (zp false [5,53,57] [] 0 0 (by decide)) u118 118),Z163⟩,⟨Z988,(zp true [14,41] [32] 0 1 (by decide)),Z988,Z988⟩,⟨Z1520,(zp true [11,31,47] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk43.2.1.2.1.2.2,(zp true [22,28,41] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z346,(zb 18 2 (by decide)),(R (zp false [9,53,54] [] 0 0 (by decide)) u118 118),Z346⟩,⟨Z1104,(zp true [26,62] [32] 0 1 (by decide)),Z1104,Z1104⟩,⟨(R u92 Z1657 92),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨Z2483,(zp true [28,31,38] [] 0 0 (by decide)),Z2483,Z2483⟩⟩,⟨⟨Z489,(zb 41 0 (by decide)),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z489⟩,⟨(R u56 Z1205 56),(zp true [7,14,41] [] 0 0 (by decide)),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1888,(zp true [14,26,31] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨(R u124 Z2674 124),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(m.sepC 58 (by decide)),(zp false [5,9,39] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z811,(zp true [11,31] [32] 0 1 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z811⟩,⟨(R u92 Z1392 92),(zp true [11,19,31] [] 0 0 (by decide)),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R Z2098 u120 120),(zp true [21,25,38] [] 0 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 3 2 (by decide)),(zp false [6,20,54] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1018,(zp true [21,28] [32] 0 1 (by decide)),Z1018,Z1018⟩,⟨Z1575,(R (zp true [13,14,21] [] 0 0 (by decide)) u78 78),Z1575,Z1575⟩,⟨bk45.1.2.2.2.2.2,(zp true [25,26,31] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨Z369,(zb 23 1 (by decide)),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),Z369⟩,⟨(R Z1142 u94 94),(zp true [31,38] [32] 0 1 (by decide)),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1769,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1769,Z1769⟩,⟨bk113.1.1.2.1.2.2,(zp true [31,35,38] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 47 2 (by decide)),(zp false [18,23,33] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1228,(zp true [7,22,25] [] 0 0 (by decide)),Z1228,Z1228⟩,⟨Z1965,(zp true [14,31,38] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨Z2787,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R u124 (R u92 (zu 59 1 [51,43,27] (by decide)) 92) 124),(R (zp false [5,17,53] [] 0 0 (by decide)) u118 118),bk65.1.2.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R u124 (R u92 Z1452 92) 124),(zp true [11,22,31] [] 0 0 (by decide)),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨Z2180,(zp true [21,31,35] [] 0 0 (by decide)),Z2180,Z2180⟩⟩,⟨⟨Z263,(zb 8 0 (by decide)),(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u118 118),Z263⟩,⟨Z1034,(zp true [22,35] [32] 0 1 (by decide)),Z1034,Z1034⟩,⟨Z1591,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1591,Z1591⟩,⟨bk109.1.2.1.2.2.1,(zp true [25,35,62] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z392,(zb 28 0 (by decide)),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),Z392⟩,⟨Z1165,(zp true [38,47] [32] 0 1 (by decide)),Z1165,Z1165⟩,⟨bk107.1.1.2.2.1.1,(zp true [14,19,26] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.1.2.1,(zp true [35,37,47] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u92 Z597 92),(m.conC 2 (by decide)),(zp false [18,39,54] [] 0 0 (by decide)),(R u92 Z597 92)⟩,⟨Z1255,(zp true [7,26,62] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2015,(zp true [19,21,28] [] 0 0 (by decide)),Z2015,Z2015⟩,⟨(R Z2836 u120 120),(zp false [3,17,20] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R u126 (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) 126) u128 128),(R (zp false [5,23,53] [] 0 0 (by decide)) u118 118),bk65.2.1.2.1.2.2⟩,⟨Z930,(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),Z930,Z930⟩,⟨Z1487,(zp true [11,26,31] [] 0 0 (by decide)),Z1487,Z1487⟩,⟨bk43.1.2.1.2.2.2,(zp true [22,25,26] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩⟩,⟨⟨(R Z299 u78 78),(zb 13 4 (by decide)),(zp false [9,23,39] [] 0 0 (by decide)),(R Z299 u78 78)⟩,⟨Z1082,(zp true [25,38] [32] 0 1 (by decide)),Z1082,Z1082⟩,⟨Z1615,(R (zp true [13,21,62] [] 0 0 (by decide)) u78 78),Z1615,Z1615⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(zp true [26,31,37] [] 0 0 (by decide)),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 34 2 (by decide)),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk65.2.2.2.2.2.2⟩,⟨Z1185,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Z1185,Z1185⟩,⟨Z1869,(zp true [14,22,25] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,39] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),(zp false [20,30,54] [] 0 0 (by decide)),bk109.1.1.1.2.1⟩,⟨Z1314,(zp true [7,37,62] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2047,(zp true [19,25,47] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨(R u64 (R u56 Z2854 56) 64),(zp false [3,20,39] [] 0 0 (by decide)),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.1.1,(R u124 (zu 57 1 [56,59,25] (by decide)) 124),(zp false [3,39,57] [] 0 0 (by decide)),bk1.1.2.1.1.1⟩,⟨Z753,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),(R (zp false [23,53,54] [] 0 0 (by decide)) u118 118),Z753⟩,⟨Z1360,(zp true [11,14,31] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u56 Z2069 56),(zp true [21,22,31] [] 0 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩⟩,⟨⟨Z178,(zb 0 0 (by decide)),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),Z178⟩,⟨Z993,(zp true [19,28] [16] 1 0 (by decide)),Z993,Z993⟩,⟨Z1525,(zp true [11,35,62] [] 0 0 (by decide)),Z1525,Z1525⟩,⟨bk43.2.1.2.2.1.2,(zp true [22,31,38] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z350,(zb 19 2 (by decide)),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),Z350⟩,⟨Z1108,(zp true [28,37] [32] 0 1 (by decide)),Z1108,Z1108⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.1.1.2.2,(zp true [28,35,41] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R Z507 u78 78),(zb 41 4 (by decide)),(zp false [17,30,51] [] 0 0 (by decide)),(R Z507 u78 78)⟩,⟨(R u56 Z1210 56),(zp true [7,19,28] [] 0 0 (by decide)),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1913,(zp true [14,26,41] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨bk49.2.1.2.2.2.2,(R (R (zp false [29,53] [40] 1 0 (by decide)) u94 94) u118 118),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u124 bk107.2.2.2.1.2.2 124),(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),(R u65 Z34 65)⟩,⟨Z821,(zp true [11,41] [16] 1 0 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z821⟩,⟨Z1403,(zp true [11,21,25] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [21,26,31] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 5 1 (by decide)),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk65.2.2.1.1.2.1⟩,⟨Z1022,(zp true [21,47] [16] 1 0 (by decide)),Z1022,Z1022⟩,⟨Z1579,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1579,Z1579⟩,⟨bk45.1.2.1.2.2.2,(zp true [25,26,62] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨(R Z379 u16 16),(zb 24 1 (by decide)),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u118 118),(R Z379 u16 16)⟩,⟨(R (R Z1147 u94 94) u118 118),(zp true [31,47] [32] 0 1 (by decide)),(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,⟨Z1778,(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),Z1778,Z1778⟩,⟨bk113.1.2.1.1.1,(zp true [31,37,38] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 48 2 (by decide)),(zp false [18,23,57] [] 0 0 (by decide)),bk107.1.1.1.2.2.1⟩,⟨Z1233,(zp true [7,22,38] [] 0 0 (by decide)),Z1233,Z1233⟩,⟨Z1973,(zp true [14,35,41] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨(R u56 Z2796 56),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,bk45.2.2.1.2.2.2,(zp false [5,18,30] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z883,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z883,Z883⟩,⟨(R u124 (R u92 Z1458 92) 124),(zp true [11,22,47] [] 0 0 (by decide)),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨Z2201,(zp true [21,31,47] [] 0 0 (by decide)),Z2201,Z2201⟩⟩,⟨⟨Z269,(zb 9 3 (by decide)),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),Z269⟩,⟨Z1056,(zp true [22,47] [32] 0 1 (by decide)),Z1056,Z1056⟩,⟨Z1601,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1601,Z1601⟩,⟨(R u109 Z2328 109),(zp true [25,38,41] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z396,(m.conC 5 (by decide)),(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u118 118),Z396⟩,⟨Z1172,(zp true [47,62] [16] 1 0 (by decide)),Z1172,Z1172⟩,⟨Z1833,(zp true [14,19,62] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk113.1.2.2.1.2.1,(zp true [35,41,62] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u92 Z605 92),(m.conC 7 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u92 Z605 92)⟩,⟨Z1276,(zp true [7,28,47] [] 0 0 (by decide)),Z1276,Z1276⟩,⟨Z2021,(zp true [19,21,41] [] 0 0 (by decide)),Z2021,Z2021⟩,⟨(R u56 Z2841 56),(zp false [3,17,39] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.sepC 62 (by decide)),(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.1.2⟩,⟨Z934,(zp true [14,21] [32] 0 1 (by decide)),Z934,Z934⟩,⟨Z1492,(zp true [11,26,47] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk107.1.2.2.2.1.2,(zp true [22,25,37] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z310,(zb 14 2 (by decide)),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),Z310⟩,⟨Z1091,(zp true [25,62] [16] 1 0 (by decide)),Z1091,Z1091⟩,⟨Z1619,(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),Z1619,Z1619⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp true [26,31,62] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z459,(zb 35 3 (by decide)),(R (zp false [17,20,53] [] 0 0 (by decide)) u118 118),Z459⟩,⟨Z1189,(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),Z1189,Z1189⟩,⟨Z1875,(zp true [14,22,41] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.1.2.2.1,(zp false [9,23] [46] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z665 u78 78),(zp true [7,25] [16] 1 0 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),(R Z665 u78 78)⟩,⟨Z1324,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z1324,Z1324⟩,⟨Z2051,(zp true [19,26,62] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨(R u56 Z2859 56),(zp false [3,23,30] [] 0 0 (by decide)),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u126 (R u124 (zu 57 1 [59,61,25] (by decide)) 124) 126),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.2.1⟩,⟨Z772,(zp true [11,25] [16] 1 0 (by decide)),(R (R (zp false [24,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z772⟩,⟨(R Z1382 u28 28),(zp true [11,14,41] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2080,(zp true [21,22,41] [] 0 0 (by decide)),Z2080,Z2080⟩⟩,⟨⟨Z188,(m.conC 2 (by decide)),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z188⟩,⟨Z1001,(zp true [19,47] [32] 0 1 (by decide)),Z1001,Z1001⟩,⟨Z1533,(zp true [11,37,62] [] 0 0 (by decide)),Z1533,Z1533⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(zp true [22,35,62] [] 0 0 (by decide)),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩⟩,⟨⟨Z354,(zb 20 1 (by decide)),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z354⟩,⟨Z1112,(zp true [28,47] [32] 0 1 (by decide)),Z1112,Z1112⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.1.2.2.2.1,(zp true [28,37,62] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨(R Z511 u78 78),(zb 42 2 (by decide)),(R (zp false [17,51,53] [] 0 0 (by decide)) u118 118),(R Z511 u78 78)⟩,⟨Z1215,(zp true [7,21,22] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨bk109.1.1.2.2.2.1,(zp true [14,28,35] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,5,17] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,bk107.2.2.2.2.2.1,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u118 118),bk1.1.2.1.1.2.2⟩,⟨(R Z825 u78 78),(zp true [11,47] [32] 0 1 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),(R Z825 u78 78)⟩,⟨(R u124 (R u92 Z1443 92) 124),(zp true [11,21,35] [] 0 0 (by decide)),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [21,26,41] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 6 1 (by decide)),(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),bk65.2.2.1.2.2.2⟩,⟨(R u92 Z1026 92),(zp true [22,25] [16] 1 0 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1583,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1583,Z1583⟩,⟨(R u45 Z2312 45),(zp true [25,28,62] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z383,(zb 25 0 (by decide)),(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u118 118),Z383⟩,⟨Z1155,(zp true [35,47] [32] 0 1 (by decide)),Z1155,Z1155⟩,⟨Z1782,(R (zp true [13,38,47] [] 0 0 (by decide)) u78 78),Z1782,Z1782⟩,⟨bk113.1.1.1.1.1,(zp true [31,38,41] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(zb 53 0 (by decide)),(R (zp false [18,24,53] [] 0 0 (by decide)) u118 118),(R (R Z586 u16 16) u28 28)⟩,⟨Z1241,(zp true [7,25,31] [] 0 0 (by decide)),Z1241,Z1241⟩,⟨(R Z1990 u118 118),(zp true [14,37,62] [] 0 0 (by decide)),(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨Z2828,(zp false [3,9,51] [] 0 0 (by decide)),Z2828,Z2828⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R u126 bk109.2.2.2.1.1 126),(zp false [5,20,30] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z906,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z906,Z906⟩,⟨Z1467,(zp true [11,25,31] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨Z2205,(zp true [21,35,62] [] 0 0 (by decide)),Z2205,Z2205⟩⟩,⟨⟨Z283,(zb 11 2 (by decide)),(zp false [9,18,24] [] 0 0 (by decide)),Z283⟩,⟨Z1065,(zp true [25,28] [16] 1 0 (by decide)),Z1065,Z1065⟩,⟨Z1606,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1606,Z1606⟩,⟨bk45.2.1.2.2.2.2,(zp true [25,41,62] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨Z400,(zb 31 4 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),Z400⟩,⟨Z1177,(zp true [7,11,22] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨Z1853,(zp true [14,21,28] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.1.2.2.2.2.2,(zp true [37,41,47] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨(R u92 Z610 92),(zb 62 2 (by decide)),(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),(R u92 Z610 92)⟩,⟨Z1301,(zp true [7,31,38] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨Z2029,(zp true [19,22,28] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨(R u64 (R u56 Z2845 56) 64),(zp false [3,18,23] [] 0 0 (by decide)),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩,⟨⟨⟨Z141,(zl 62 0 [60,58,54,46,30] (by decide)),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z141⟩,⟨Z959,(zp true [14,28] [16] 1 0 (by decide)),Z959,Z959⟩,⟨Z1507,(zp true [11,28,37] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk107.1.2.2.1.2.2,(zp true [22,25,62] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z321,(zb 17 0 (by decide)),(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z321⟩,⟨Z1096,(zp true [26,31] [16] 1 0 (by decide)),Z1096,Z1096⟩,⟨Z1623,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1623,Z1623⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp true [26,37,62] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z471,(zb 37 1 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),Z471⟩,⟨Z1193,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨Z1880,(zp true [14,25,28] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2626,(zp false [17,24] [40] 1 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R Z693 u16 16),(zp true [7,26] [32] 0 0 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R Z693 u16 16)⟩,⟨(R Z1330 u28 28),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u56 Z2055 56),(zp true [19,28,62] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u126 (zu 57 1 [61,49,41] (by decide)) 126),(zp false [5,9,24] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z776,(zp true [11,28] [32] 0 1 (by decide)),(R (R (zp false [29,30,53] [] 0 0 (by decide)) u94 94) u118 118),Z776⟩,⟨(R u92 Z1388 92),(zp true [11,19,22] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2088,(zp true [21,25,28] [] 0 0 (by decide)),Z2088,Z2088⟩⟩,⟨⟨Z192,(m.conC 10 (by decide)),(zp false [6,18,54] [] 0 0 (by decide)),Z192⟩,⟨(R Z1011 u28 28),(zp true [21,25] [32] 0 1 (by decide)),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R Z1545 u62 62),(zp true [11,41,47] [] 0 0 (by decide)),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨bk107.2.1.2.2.1.2,(zp true [22,41,47] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z360,(zb 22 0 (by decide)),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),Z360⟩,⟨Z1122,(zp true [31,35] [16] 1 0 (by decide)),Z1122,Z1122⟩,⟨Z1754,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z1754,Z1754⟩,⟨bk113.1.1.1.2.2.1,(zp true [28,41,47] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 44 5 (by decide)),(zp false [18,20,51] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨(R u56 Z1219 56),(zp true [7,21,31] [] 0 0 (by decide)),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1956,(zp true [14,28,47] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨(R Z2731 u118 118),(zp false [3,5,39] [] 0 0 (by decide)),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R u124 (R u92 (zu 59 1 [58,51,27] (by decide)) 92) 124),(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R (zp false [33,53,57] [] 0 0 (by decide)) u118 118),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u92 Z1447 92),(zp true [11,21,47] [] 0 0 (by decide)),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨Z2175,(zp true [21,28,35] [] 0 0 (by decide)),Z2175,Z2175⟩⟩,⟨⟨Z249,(zb 7 1 (by decide)),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z249⟩,⟨(R u92 Z1030 92),(zp true [22,28] [32] 0 1 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1587,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1587,Z1587⟩,⟨bk109.2.1.1.1.1,(zp true [25,31,41] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z388,(zb 26 0 (by decide)),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z388⟩,⟨Z1161,(zp true [37,41] [32] 0 1 (by decide)),Z1161,Z1161⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [13,47,62] [] 0 0 (by decide)) u78 78),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.1.2.2.1.1,(zp true [31,41,62] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(zb 57 0 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1251 u120 120),(zp true [7,26,28] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z1994 u118 118),(zp true [14,41,62] [] 0 0 (by decide)),(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨Z2832,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),Z2832,Z2832⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,bk109.2.2.1.2.2.1,(zp false [5,20,54] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z921,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z921,Z921⟩,⟨Z1475,(zp true [11,25,41] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk43.2.1.1.1.1,(zp true [21,38,62] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 13 0 (by decide)),(zp false [9,23,24] [] 0 0 (by decide)),(R Z295 u78 78)⟩,⟨Z1071,(zp true [25,35] [16] 1 0 (by decide)),Z1071,Z1071⟩,⟨Z1611,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1611,Z1611⟩,⟨bk109.2.2.1.1.1,(zp true [26,28,41] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z406,(zb 33 2 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),Z406⟩,⟨Z1181,(zp true [7,11,41] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨Z1862,(zp true [14,21,38] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.2.1.2.1,(zp true [38,41,62] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [7,11] [32] 0 0 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),bk45.1.1.1.1.1⟩,⟨Z1306,(zp true [7,35,37] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2041,(zp true [19,25,26] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [3,18,51] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨Z159,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128),(R (zp false [5,33,53] [] 0 0 (by decide)) u118 118),Z159⟩,⟨Z983,(zp true [14,35] [32] 0 1 (by decide)),Z983,Z983⟩,⟨(R Z1514 u94 94),(zp true [11,31,35] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk107.1.2.1.2.2.2,(zp true [22,26,62] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z331,(zb 17 4 (by decide)),(zp false [9,33,54] [] 0 0 (by decide)),Z331⟩,⟨Z1100,(zp true [26,41] [32] 0 1 (by decide)),Z1100,Z1100⟩,⟨(R u64 Z1629 64),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2457 u16 16),(zp true [26,41,62] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z478,(zb 38 2 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),Z478⟩,⟨Z1197,(zp true [7,14,21] [] 0 0 (by decide)),Z1197,Z1197⟩,⟨Z1884,(zp true [14,25,41] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨(R u124 Z2662 124),(zp false [18,33] [40] 1 0 (by decide)),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z697 u16 16),(zp true [7,31] [32] 0 0 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R Z697 u16 16)⟩,⟨Z1341,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z1341,Z1341⟩,⟨Z2060,(zp true [19,31,47] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2942,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z2942,Z2942⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62),(zp false [3,39,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨(R Z749 u16 16),(zp true [7,62] [32] 0 0 (by decide)),(R (zp false [23,39,53] [] 0 0 (by decide)) u118 118),(R Z749 u16 16)⟩,⟨(R u92 Z1349 92),(zp true [11,14,25] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u56 Z2065 56),(zp true [19,41,62] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩⟩,⟨⟨Z164,(R u64 (R u56 (zu 63 0 [62,55,31] (by decide)) 56) 64),(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),Z164⟩,⟨Z989,(zp true [14,47] [32] 0 1 (by decide)),Z989,Z989⟩,⟨Z1521,(zp true [11,31,62] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk43.2.1.2.1.2.1,(zp true [22,28,47] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z347,(zb 18 3 (by decide)),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z347⟩,⟨Z1105,(zp true [28,31] [16] 1 0 (by decide)),Z1105,Z1105⟩,⟨Z1659,(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),Z1659,Z1659⟩,⟨(R Z2484 u128 128),(zp true [28,31,41] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z500,(zb 41 1 (by decide)),(R (R (zp false [17,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z500⟩,⟨Z1207,(zp true [7,14,47] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z1889,(zp true [14,26,35] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨(R Z2677 u120 120),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,bk43.2.2.2.2.2.1,(zp false [5,9,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z812,(zp true [11,35] [32] 0 1 (by decide)),(R (R (zp false [29,39,53] [] 0 0 (by decide)) u94 94) u118 118),Z812⟩,⟨(R u92 Z1393 92),(zp true [11,19,47] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R Z2099 u120 120),(zp true [21,25,41] [] 0 0 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 3 4 (by decide)),(zp false [6,23,30] [] 0 0 (by decide)),bk1.2.2.1.2.1.1⟩,⟨Z1019,(zp true [21,31] [16] 1 0 (by decide)),Z1019,Z1019⟩,⟨Z1576,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1576,Z1576⟩,⟨bk45.1.2.2.2.1,(zp true [25,26,37] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z372,(zb 23 2 (by decide)),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z372⟩,⟨(R (R Z1143 u94 94) u118 118),(zp true [31,41] [16] 1 0 (by decide)),(R (R Z1143 u94 94) u118 118),(R (R Z1143 u94 94) u118 118)⟩,⟨Z1771,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1771,Z1771⟩,⟨bk113.1.1.2.2.1,(zp true [31,35,41] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 47 3 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1229,(zp true [7,22,26] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨Z1966,(zp true [14,31,41] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨(R u56 Z2789 56),(zp false [3,9,17] [] 0 0 (by decide)),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (R u124 (zl 59 1 [58,57,63,51,43] (by decide)) 124) u128 128),(zp false [5,17,54] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u124 (R u92 Z1454 92) 124),(zp true [11,22,35] [] 0 0 (by decide)),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨Z2195,(zp true [21,31,37] [] 0 0 (by decide)),Z2195,Z2195⟩⟩,⟨⟨Z265,(zb 8 1 (by decide)),(R (zp false [9,15,54] [] 0 0 (by decide)) u16 16),Z265⟩,⟨(R u92 Z1035 92),(zp true [22,37] [32] 0 1 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1592,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1592,Z1592⟩,⟨bk109.1.2.1.2.1,(zp true [25,37,41] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z393,(zb 28 1 (by decide)),(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94) u118 118),Z393⟩,⟨Z1166,(zp true [38,62] [32] 0 1 (by decide)),Z1166,Z1166⟩,⟨bk107.1.1.2.2.2.2,(zp true [14,19,28] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.2.2.2.2,(zp true [35,38,41] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u92 Z599 92),(m.conC 8 (by decide)),(zp false [18,39,57] [] 0 0 (by decide)),(R u92 Z599 92)⟩,⟨Z1260,(zp true [7,28,31] [] 0 0 (by decide)),Z1260,Z1260⟩,⟨Z2017,(zp true [19,21,31] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2837 u120 120),(zp false [3,17,23] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R u126 (R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u118 118) 126) u128 128),(zp false [5,23,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z931,(zp true [14,21] [16] 0 0 (by decide)),Z931,Z931⟩,⟨Z1488,(zp true [11,26,35] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk43.1.2.1.2.2.1,(zp true [22,25,28] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨Z300,(zb 13 5 (by decide)),(zp false [9,23,51] [] 0 0 (by decide)),Z300⟩,⟨Z1083,(zp true [25,41] [32] 0 1 (by decide)),Z1083,Z1083⟩,⟨Z1616,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1616,Z1616⟩,⟨(R u126 bk109.2.1.2.1.2 126),(zp true [26,31,38] [] 0 0 (by decide)),(R u126 bk109.2.1.2.1.2 126),(R u126 bk109.2.1.2.1.2 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 35 0 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1186,(R (zp true [7,13,21] [] 0 0 (by decide)) u78 78),Z1186,Z1186⟩,⟨Z1870,(zp true [14,22,31] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨bk113.2.1.2.2.1,(zp false [6,9] [40] 1 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,14] [16] 1 0 (by decide)),(R (zp false [20,39,53] [] 0 0 (by decide)) u118 118),bk109.1.1.1.1.2⟩,⟨Z1315,(zp true [7,41,47] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2048,(zp true [19,25,62] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨(R u64 (R u56 Z2855 56) 64),(zp false [3,20,51] [] 0 0 (by decide)),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 (zu 57 1 [56,61,25] (by decide)) 126),(R (zp false [3,51,53] [] 0 0 (by decide)) u118 118),(R u1 Z18 1)⟩,⟨Z755,(zp true [11,14] [32] 0 1 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u118 118),Z755⟩,⟨Z1371,(zp true [11,14,35] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2076,(zp true [21,22,35] [] 0 0 (by decide)),Z2076,Z2076⟩⟩,⟨⟨Z185,(m.conC 0 (by decide)),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),Z185⟩,⟨Z995,(zp true [19,28] [32] 0 1 (by decide)),Z995,Z995⟩,⟨Z1527,(zp true [11,37,38] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk43.2.1.1.2.2.1,(zp true [22,31,41] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z351,(zb 19 3 (by decide)),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z351⟩,⟨Z1109,(zp true [28,38] [32] 0 1 (by decide)),Z1109,Z1109⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [13,28,35] [] 0 0 (by decide)) u78 78),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.1.1.2.1,(zp true [28,35,62] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R Z508 u78 78),(zb 41 5 (by decide)),(R (zp false [17,30,53] [] 0 0 (by decide)) u118 118),(R Z508 u78 78)⟩,⟨(R u56 Z1211 56),(zp true [7,19,31] [] 0 0 (by decide)),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨bk109.1.1.2.1.1,(zp true [14,26,47] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [29,53] [46] 0 1 (by decide)) u94 94) u118 118),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z35,(R u124 bk107.2.2.2.1.2.1 124),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),Z35⟩,⟨Z822,(zp true [11,41] [32] 0 1 (by decide)),(R (R (zp false [29,53,54] [] 0 0 (by decide)) u94 94) u118 118),Z822⟩,⟨Z1412,(zp true [11,21,26] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨(R u45 bk43.1.2.1.1.2.2 45),(zp true [21,26,35] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.2 45),(R u45 bk43.1.2.1.1.2.2 45)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 5 2 (by decide)),(R (R (zp false [6,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk65.2.2.1.1.2.2⟩,⟨(R u92 Z1023 92),(zp true [21,47] [32] 0 1 (by decide)),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1580,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1580,Z1580⟩,⟨bk45.1.2.1.2.2.1,(zp true [25,28,31] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z380,(zb 24 2 (by decide)),(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z380⟩,⟨Z1148,(zp true [31,62] [16] 1 0 (by decide)),Z1148,Z1148⟩,⟨Z1779,(R (zp true [13,37,47] [] 0 0 (by decide)) u78 78),Z1779,Z1779⟩,⟨bk113.1.1.2.2.2.2,(zp true [31,37,41] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 48 4 (by decide)),(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),bk107.1.1.1.2.2.2⟩,⟨Z1235,(zp true [7,22,41] [] 0 0 (by decide)),Z1235,Z1235⟩,⟨Z1976,(zp true [14,35,62] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨(R u56 Z2797 56),(zp false [3,9,30] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,bk45.2.2.1.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z894,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Z894,Z894⟩,⟨(R u124 (R u92 Z1459 92) 124),(zp true [11,22,62] [] 0 0 (by decide)),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨Z2202,(zp true [21,31,62] [] 0 0 (by decide)),Z2202,Z2202⟩⟩,⟨⟨Z270,(zb 9 4 (by decide)),(zp false [9,17,30] [] 0 0 (by decide)),Z270⟩,⟨Z1057,(zp true [22,62] [16] 1 0 (by decide)),Z1057,Z1057⟩,⟨Z1602,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1602,Z1602⟩,⟨Z2329,(zp true [25,38,47] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z397,(zb 31 0 (by decide)),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),Z397⟩,⟨Z1173,(zp true [47,62] [32] 0 1 (by decide)),Z1173,Z1173⟩,⟨Z1837,(zp true [14,21,22] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk113.1.2.1.2.2.2,(zp true [35,47,62] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R u92 Z607 92),(zb 62 0 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),(R u92 Z607 92)⟩,⟨Z1279,(zp true [7,28,62] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2022,(zp true [19,21,47] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u64 (R u56 Z2842 56) 64),(zp false [3,17,51] [] 0 0 (by decide)),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R u64 (zu 62 0 [63,60,30] (by decide)) 64),(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.1⟩,⟨Z941,(zp true [14,22] [32] 0 1 (by decide)),Z941,Z941⟩,⟨Z1503,(zp true [11,26,62] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk107.2.1.1.1.1,(zp true [22,25,38] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z315,(zb 14 3 (by decide)),(zp false [9,24,30] [] 0 0 (by decide)),Z315⟩,⟨Z1093,(zp true [25,62] [32] 0 1 (by decide)),Z1093,Z1093⟩,⟨Z1620,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1620,Z1620⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp true [26,35,47] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z462,(zb 35 5 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),Z462⟩,⟨Z1190,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z1876,(zp true [14,22,47] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.2.1,(zp false [9,24] [40] 1 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z688,(zp true [7,25] [32] 0 0 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),Z688⟩,⟨Z1325,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨(R u56 Z2052 56),(zp true [19,28,31] [] 0 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2860 56) 64),(zp false [3,23,39] [] 0 0 (by decide)),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u124 (zu 57 1 [59,49,41] (by decide)) 124),(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk65.1.1.1.1.1⟩,⟨Z773,(zp true [11,25] [32] 0 1 (by decide)),(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z773⟩,⟨(R Z1383 u28 28),(zp true [11,14,47] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2082,(zp true [21,22,47] [] 0 0 (by decide)),Z2082,Z2082⟩⟩,⟨⟨Z189,(zb 0 4 (by decide)),(zp false [6,18,23] [] 0 0 (by decide)),Z189⟩,⟨Z1002,(zp true [19,62] [16] 1 0 (by decide)),Z1002,Z1002⟩,⟨Z1536,(zp true [11,38,41] [] 0 0 (by decide)),Z1536,Z1536⟩,⟨bk107.2.1.2.1.1,(zp true [22,37,41] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z356,(zb 20 2 (by decide)),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z356⟩,⟨Z1113,(zp true [28,62] [16] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1731,(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),Z1731,Z1731⟩,⟨bk49.1.2.1.1.1,(zp true [28,38,41] [] 0 0 (by decide)),bk49.1.2.1.1.1,bk49.1.2.1.1.1⟩⟩,⟨⟨Z512,(zb 42 5 (by decide)),(zp false [17,51,54] [] 0 0 (by decide)),Z512⟩,⟨(R u56 Z1216 56),(zp true [7,21,25] [] 0 0 (by decide)),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1939,(zp true [14,28,37] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,5,20] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,bk107.2.2.1.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R Z826 u78 78),(zp true [11,62] [32] 0 1 (by decide)),(R (zp false [30,53,54] [] 0 0 (by decide)) u118 118),(R Z826 u78 78)⟩,⟨(R u92 Z1444 92),(zp true [11,21,37] [] 0 0 (by decide)),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp true [21,26,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 6 2 (by decide)),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk65.2.2.2.1.1⟩,⟨Z1027,(zp true [22,25] [32] 0 1 (by decide)),Z1027,Z1027⟩,⟨Z1584,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1584,Z1584⟩,⟨bk109.1.2.2.2.2.2,(zp true [25,31,35] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨Z385,(zb 25 1 (by decide)),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z385⟩,⟨Z1158,(zp true [35,62] [32] 0 1 (by decide)),Z1158,Z1158⟩,⟨Z1784,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1784,Z1784⟩,⟨(R u113 Z2521 113),(zp true [31,38,47] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z587 u16 16),(zb 53 2 (by decide)),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R Z587 u16 16)⟩,⟨Z1248,(zp true [7,25,41] [] 0 0 (by decide)),Z1248,Z1248⟩,⟨Z1991,(zp true [14,38,41] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨Z2829,(zp false [3,9,54] [] 0 0 (by decide)),Z2829,Z2829⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R u126 bk109.2.2.1.2.2.2 126),(zp false [5,20,39] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z907,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z907,Z907⟩,⟨Z1468,(zp true [11,25,35] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨Z2206,(zp true [21,37,41] [] 0 0 (by decide)),Z2206,Z2206⟩⟩,⟨⟨Z289,(zb 11 3 (by decide)),(zp false [9,18,39] [] 0 0 (by decide)),Z289⟩,⟨Z1067,(zp true [25,28] [32] 0 1 (by decide)),Z1067,Z1067⟩,⟨Z1607,(R (zp true [13,21,28] [] 0 0 (by decide)) u78 78),Z1607,Z1607⟩,⟨bk45.2.1.2.2.1,(zp true [25,47,62] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z401,(m.conC 11 (by decide)),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z401⟩,⟨Z1178,(zp true [7,11,25] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨Z1856,(zp true [14,21,31] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.1.2.1.2.1,(zp true [37,41,62] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u92 Z611 92),(zb 62 3 (by decide)),(R (zp false [20,24,53] [] 0 0 (by decide)) u118 118),(R u92 Z611 92)⟩,⟨Z1302,(zp true [7,31,41] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨Z2032,(zp true [19,22,31] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u56 Z2846 56),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩⟩,⟨⟨⟨Z146,(zu 62 1 [60,58,30] (by decide)),(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z146⟩,⟨Z960,(zp true [14,28] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1509,(zp true [11,28,41] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk107.1.2.2.1.1,(zp true [22,26,31] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z323,(zb 17 1 (by decide)),(R (R (zp false [9,29,53] [] 0 0 (by decide)) u94 94) u118 118),Z323⟩,⟨Z1097,(zp true [26,31] [32] 0 1 (by decide)),Z1097,Z1097⟩,⟨Z1624,(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),Z1624,Z1624⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp true [26,38,47] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z472,(zb 37 3 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),Z472⟩,⟨Z1194,(R (zp true [7,13,41] [] 0 0 (by decide)) u78 78),Z1194,Z1194⟩,⟨Z1881,(zp true [14,25,31] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2628,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2628,Z2628⟩⟩,⟨⟨(R Z694 u16 16),(zp true [7,28] [16] 1 0 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),(R Z694 u16 16)⟩,⟨(R u92 Z1335 92),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2056,(zp true [19,31,35] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R u126 (zu 57 1 [61,49,25] (by decide)) 126),(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.2.2⟩,⟨Z808,(zp true [11,31] [16] 0 0 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z808⟩,⟨(R u92 Z1389 92),(zp true [11,19,25] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2090,(zp true [21,25,31] [] 0 0 (by decide)),Z2090,Z2090⟩⟩,⟨⟨Z193,(m.conC 11 (by decide)),(zp false [6,20,23] [] 0 0 (by decide)),Z193⟩,⟨(R Z1015 u28 28),(zp true [21,26] [16] 1 0 (by decide)),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨Z1572,(zp true [11,41,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(zp true [22,41,62] [] 0 0 (by decide)),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩⟩,⟨⟨Z363,(zb 22 4 (by decide)),(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Z363⟩,⟨Z1124,(zp true [31,35] [32] 0 1 (by decide)),Z1124,Z1124⟩,⟨Z1755,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1755,Z1755⟩,⟨bk113.1.1.1.2.2.2,(zp true [28,41,62] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(m.conC 4 (by decide)),(zp false [18,23,24] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨(R u56 Z1220 56),(zp true [7,21,38] [] 0 0 (by decide)),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1959,(zp true [14,28,62] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨(R u56 Z2746 56),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R u124 (zu 59 1 [57,51,43] (by decide)) 124),(zp false [5,17,30] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [13,21] [16] 1 0 (by decide)) u78 78),(R (zp false [51,53,54] [] 0 0 (by decide)) u118 118),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u124 (R u92 Z1448 92) 124),(zp true [11,21,62] [] 0 0 (by decide)),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨Z2176,(zp true [21,28,41] [] 0 0 (by decide)),Z2176,Z2176⟩⟩,⟨⟨Z258,(zb 7 2 (by decide)),(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z258⟩,⟨Z1031,(zp true [22,31] [16] 1 0 (by decide)),Z1031,Z1031⟩,⟨Z1588,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1588,Z1588⟩,⟨bk109.1.2.2.1.2,(zp true [25,31,47] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z389,(zb 26 1 (by decide)),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z389⟩,⟨Z1162,(zp true [37,47] [32] 0 1 (by decide)),Z1162,Z1162⟩,⟨Z1807,(zp true [14,19,21] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk49.1.2.1.2.2.1,(zp true [31,47,62] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(zb 57 2 (by decide)),(zp false [18,30,33] [] 0 0 (by decide)),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1252 u120 120),(zp true [7,26,31] [] 0 0 (by decide)),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R Z1995 u118 118),(zp true [14,47,62] [] 0 0 (by decide)),(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨Z2833,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2833,Z2833⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,bk109.2.2.1.2.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk1.2.1.2.1.2.1⟩,⟨Z922,(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),Z922,Z922⟩,⟨Z1477,(zp true [11,25,47] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk43.1.2.2.2.1.1,(zp true [21,41,47] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨Z296,(zb 13 1 (by decide)),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z296⟩,⟨Z1072,(zp true [25,37] [16] 1 0 (by decide)),Z1072,Z1072⟩,⟨Z1612,(R (zp true [13,21,38] [] 0 0 (by decide)) u78 78),Z1612,Z1612⟩,⟨bk109.2.1.2.2.2.2,(zp true [26,28,47] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 33 3 (by decide)),(zp false [17,18,54] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1182,(zp true [7,11,47] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨Z1863,(zp true [14,21,41] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.1.1.2.2.2,(zp true [38,47,62] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk45.1.1.1.2.1,(zp true [7,11] [32] 0 1 (by decide)),(R (R (zp false [20,29,53] [] 0 0 (by decide)) u94 94) u118 118),bk45.1.1.1.2.1⟩,⟨Z1307,(zp true [7,35,62] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2043,(zp true [19,25,28] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨(R u56 Z2850 56),(R (zp false [3,18,53] [] 0 0 (by decide)) u118 118),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨Z160,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128),(R (zp false [5,39,53] [] 0 0 (by decide)) u118 118),Z160⟩,⟨Z984,(zp true [14,37] [32] 0 1 (by decide)),Z984,Z984⟩,⟨(R Z1515 u94 94),(zp true [11,31,37] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk107.1.2.1.2.2.1,(zp true [22,28,31] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z334,(zb 17 5 (by decide)),(zp false [9,39,51] [] 0 0 (by decide)),Z334⟩,⟨Z1101,(zp true [26,47] [16] 1 0 (by decide)),Z1101,Z1101⟩,⟨(R u64 Z1634 64),(R (zp true [13,25,47] [] 0 0 (by decide)) u78 78),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨Z2476,(zp true [26,47,62] [] 0 0 (by decide)),Z2476,Z2476⟩⟩,⟨⟨Z480,(zb 38 3 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),Z480⟩,⟨Z1198,(zp true [7,14,26] [] 0 0 (by decide)),Z1198,Z1198⟩,⟨Z1885,(zp true [14,25,47] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨(R u124 Z2663 124),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z724,(zp true [7,31] [32] 0 1 (by decide)),(zp false [23,30,51] [] 0 0 (by decide)),Z724⟩,⟨Z1342,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨(R u56 Z2061 56),(zp true [19,31,62] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2946,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
