import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s24008 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 878301993096364056) (lf 90119) (lf 90119)) (node (lf 123708011454617) (lf 7822230218754297856024) (lf 123708011454617) (lf 123708011454617)) (node (lf 33538661785629) (lf 7822284280641524072506) (lf 33538661785629) (lf 33538661785629)) (node (lf 15503777959) (lf 6567833605142233874452) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261177481) (lf 107214866432044) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342749833) (lf 1008906378532012060) (lf 11342749833) (lf 11342749833)) (node (lf 11953940565910645915652) (lf 116009483894820) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2056315) (lf 792724797909237798) (lf 2056315) (lf 2056315))) (node (node (lf 44531361898505) (lf 1008922877850550356) (lf 44531361898505) (lf 44531361898505)) (node (lf 131403384971407) (lf 810740295393443880) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436465225) (lf 8559955857719852957704) (lf 5436465225) (lf 5436465225)) (lf 3440925)) (node (node (lf 10671546515) (lf 7600869285471334072336) (lf 10671546515) (lf 10671546515)) (node (lf 134702322573477) (lf 1144024264971190316) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777865) (lf 7231889365801174908940) (lf 1777865) (lf 1777865)) (lf 3539273))) (node (node (node (lf 7158066364012550996100) (lf 89620801110044) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 9371810764144247308312) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576148511) (lf 9371873836529263165504) (lf 34638576148511) (lf 34638576148511)) (node (lf 69826438094895) (lf 792723705108496420) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11476787339) (lf 1144021519413788718) (lf 11476787339) (lf 11476787339)) (node (lf 102266058326154) (lf 1144027563506122780) (lf 102266058326154) (lf 102266058326154)) (node (lf 44535120437257) (lf 1044951123033391140) (lf 44535120437257) (lf 44535120437257)) (node (lf 140204578824383) (lf 7674638261661448142890) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 114909770817679) (lf 711647907975233552) (lf 114909770817679) (lf 114909770817679)) (node (lf 3288719377) (lf 9371765736944066543656) (lf 3288719377) (lf 3288719377)) (node (lf 123709085524113) (lf 792708305234821128) (lf 123709085524113) (lf 123709085524113)) (lf 3227943)) (node (node (lf 88520954912905) (lf 8265006115321614434320) (lf 88520954912905) (lf 88520954912905)) (node (lf 16577454263) (lf 7600923345159537033262) (lf 16577454263) (lf 16577454263)) (node (lf 1728667) (lf 1071933684510588940) (lf 1728667) (lf 1728667)) (lf 3539291))) (node (node (node (lf 11074183301) (lf 116561319460892) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 92361929850908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200686117039) (lf 116007604027400) (lf 140200686117039) (lf 140200686117039)) (node (lf 1657385142991847472) (lf 104464342564924) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 79174300680324) (lf 927848737836482614) (lf 79174300680324) (lf 79174300680324)) (node (lf 34637904994347) (lf 954849988058644510) (lf 34637904994347) (lf 34637904994347)) (node (lf 7969930299079227113608) (lf 950373881993625642) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 3326211) (lf 936845484885508144) (lf 3326211) (lf 3326211))) (node (node (lf 7674638256168252833928) (lf 7084261372214724771856) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105564995960976) (lf 864786790262095916) (lf 105564995960976) (lf 105564995960976)) (node (lf 1098995421161226388) (lf 8560226073697495678984) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3277107)) (node (node (lf 12550660251) (lf 1008889885857382424) (lf 12550660251) (lf 12550660251)) (node (lf 1482905) (lf 9371783757939645825076) (lf 1482905) (lf 1482905)) (node (lf 6510288977) (lf 8781397854696597929998) (lf 6510288977) (lf 6510288977)) (lf 3449251))) (node (node (node (lf 11208417415) (lf 954852741804097566) (lf 11208417415) (lf 11208417415)) (node (lf 26940786647049) (lf 139646432804892) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 950349690858405902) (lf 1581121) (lf 1581121)) (node (lf 2023543) (lf 792723698397610020) (lf 2023543) (lf 2023543))) (node (node (lf 96217938927759) (lf 900825489529700416) (lf 96217938927759) (lf 96217938927759)) (node (lf 91277957943850287122169870) (lf 8264961087021922041886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114362766885004) (lf 130856849883196) (lf 114362766885004) (lf 114362766885004)) (lf 3244303)) (node (node (lf 117110136283269) (lf 810727101253910544) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 927841584031383596) (lf 1482805) (lf 1482805)) (node (lf 1826967) (lf 1098966279404814348) (lf 1826967) (lf 1826967)) (lf 3375425)) (node (node (lf 88521357615247) (lf 900803493190008856) (lf 88521357615247) (lf 88521357615247)) (node (lf 102816351084699) (lf 7084387493895012302902) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258149) (lf 87970862825492) (lf 7047258149) (lf 7047258149)) (lf 878300893047848976)))) (node (node (node (node (lf 1204357) (lf 878307490654584856) (lf 1204357) (lf 1204357)) (node (lf 1008911880453079192) (lf 7084369463003828371480) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 11658630518499183001628) (lf 9371846811632964010042) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 13282128667113555558440) (lf 8781442893991406600212) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7379454317793297612932) (lf 116561319460908) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 15637815465) (lf 927843783054671900) (lf 15637815465) (lf 15637815465)) (node (lf 954873085387358340) (lf 116012436684880) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 2089211) (lf 9002803832771928522790) (lf 2089211) (lf 2089211))) (node (node (lf 44533509398541) (lf 5829855753602429288464) (lf 44533509398541) (lf 44533509398541)) (node (lf 131404458745999) (lf 900812289283031080) (lf 131404458745999) (lf 131404458745999)) (node (lf 6510223433) (lf 6493992579054663139336) (lf 6510223433) (lf 6510223433)) (lf 3359007)) (node (node (lf 12282159239) (lf 7084369458605781860368) (lf 12282159239) (lf 12282159239)) (node (lf 1098977826827436180) (lf 1144030862041055276) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1007709) (lf 9002776796880513089548) (lf 1007709) (lf 1007709)) (lf 3457359))) (node (node (node (lf 4630585349) (lf 13086588956) (lf 4630585349) (lf 4630585349)) (node (lf 88255274414891845003001860) (lf 8265096191712208519192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705567) (lf 7822347338732888768584) (lf 69823216705567) (lf 69823216705567)) (node (lf 140203773255855) (lf 1098968479770247204) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1155085) (lf 927840490224205876) (lf 1155085) (lf 1155085)) (node (lf 26941055131661) (lf 756691601769955358) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135754527527676485877768) (lf 950356289538883622) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1148553160883421374) (lf 855777391849996330) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 114908697043081) (lf 864770297587531792) (lf 114908697043081) (lf 114908697043081)) (node (lf 3288702993) (lf 7379562412976084877352) (lf 3288702993) (lf 3288702993)) (node (lf 1728707) (lf 8781442887394336833544) (lf 1728707) (lf 1728707)) (lf 3162411)) (node (node (lf 10805780617) (lf 9371846788543219826704) (lf 10805780617) (lf 10805780617)) (node (lf 12953510069) (lf 8265069182209072152622) (lf 12953510069) (lf 12953510069)) (node (lf 6510321749) (lf 6493920524759159963662) (lf 6510321749) (lf 6510321749)) (lf 3440993))) (node (node (node (lf 1006706695) (lf 139651063988252) (lf 1006706695) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 900812289282998300) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551866551) (lf 1004384090159480844) (lf 140200551866551) (lf 140200551866551)) (node (lf 16577880243) (lf 130852622024764) (lf 16577880243) (lf 16577880243))) (node (node (lf 43433863553039) (lf 1144014371850010678) (lf 43433863553039) (lf 43433863553039)) (node (lf 26941189316623) (lf 7822203200455068467230) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443753096) (lf 116010288382000) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 3211529) (lf 855781789896507442) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 756683905188560912) (lf 12013723795) (lf 12013723795)) (node (lf 32439284441139) (lf 1008901980485435436) (lf 32439284441139) (lf 32439284441139)) (node (lf 974931) (lf 639588116927201292) (lf 974931) (lf 974931)) (lf 3522869)) (node (node (lf 33537050976269) (lf 7822131139562495524888) (lf 33537050976269) (lf 33537050976269)) (node (lf 864791196094234776) (lf 8265006135112823734324) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 1013431976446263456) (lf 8781415869095107444750) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3359103))) (node (node (node (lf 40133852274697) (lf 92369915838504) (lf 40133852274697) (lf 40133852274697)) (node (lf 10920940892388331929636) (lf 1144009971319816220) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12953575601) (lf 116008006680590) (lf 12953575601) (lf 12953575601)) (node (lf 2023655) (lf 8781442902787499622436) (lf 2023655) (lf 2023655))) (node (node (lf 113811198828687) (lf 954870336271843392) (lf 113811198828687) (lf 113811198828687)) (node (lf 97318524510351) (lf 7600896314765679738910) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644900102929465358) (lf 6493884492663606050824) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 3457297)) (node (node (lf 7822230218758660702340) (lf 954842291477250064) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 29140480991253) (lf 864793387331960876) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510288981) (lf 738667308729532428) (lf 6510288981) (lf 6510288981)) (lf 3506497)) (node (node (lf 105014031999119) (lf 1143997876691894296) (lf 105014031999119) (lf 105014031999119)) (node (lf 1126004372998078618) (lf 7379562420672666271798) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 6272631656766815633428) (lf 1892455) (lf 1892455)) (lf 878304191582781456)))) (node (node (node (node (lf 1204359) (lf 954852741401444376) (lf 1204359) (lf 1204359)) (node (lf 303139) (lf 7084387477402337886232) (lf 303139) (lf 303139)) (node (lf 35738356244511) (lf 9371900854828492554298) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108541313192) (lf 855765297222090772) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 2885787659) (lf 837765199141748782) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 900825483422728220) (lf 1400875) (lf 1400875)) (node (lf 13893181639) (lf 950352990869733412) (lf 13893181639) (lf 13893181639)) (node (lf 17114816699) (lf 936839987327369254) (lf 17114816699) (lf 17114816699))) (node (node (lf 10035389090457605734408) (lf 6715299469142098378768) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8781505959783715618958) (lf 1144006672784916520) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101206735) (lf 6494001586253917896712) (lf 15101206735) (lf 15101206735)) (lf 3490079)) (node (node (lf 10330573011789929414664) (lf 7084387473004291375120) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437260579116744491030) (lf 8264952088618760306734) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1007691) (lf 7674638245168773726220) (lf 1007691) (lf 1007691)) (lf 3391829))) (node (node (node (lf 4630683653) (lf 107214597963804) (lf 4630683653) (lf 4630683653)) (node (lf 98967322140834) (lf 86864371630108) (lf 98967322140834) (lf 98967322140834)) (node (lf 69823216607263) (lf 8265096221399022469198) (lf 69823216607263) (lf 69823216607263)) (node (lf 139654017433774) (lf 792727003643379754) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 24740957921293) (lf 1008905283517022260) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538393350181) (lf 9371702681051725103134) (lf 33538393350181) (lf 33538393350181)) (node (lf 128106595147913) (lf 950363986120392742) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523620417) (lf 1071950177185005610) (lf 8523620417) (lf 8523620417))) (node (node (lf 97317584773257) (lf 1008885487810871312) (lf 97317584773257) (lf 97317584773257)) (node (lf 4362477585) (lf 8265042157312772997160) (lf 4362477585) (lf 4362477585)) (node (lf 64327135043605) (lf 882780298319200264) (lf 64327135043605) (lf 64327135043605)) (lf 3457325)) (node (node (lf 7969714099905612644488) (lf 9371954874934276915216) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12953510057) (lf 6863008549512073887796) (lf 12953510057) (lf 12953510057)) (node (lf 778319) (lf 765699907113009166) (lf 778319) (lf 778319)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 107212987269150) (lf 4765048839) (lf 4765048839)) (node (lf 8486322024707295297670) (lf 95660598984732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015642808479) (lf 950352989259120652) (lf 105015642808479) (lf 105015642808479)) (node (lf 64328208916533) (lf 8560036937906308562980) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 81605370723237347941498886) (lf 900827140340645946) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770743847) (lf 6862999530218191224862) (lf 34637770743847) (lf 34637770743847)) (node (lf 1712331) (lf 1044951123838697520) (lf 1712331) (lf 1712331)) (node (lf 3178765) (lf 1071961172301299772) (lf 3178765) (lf 3178765))) (node (node (lf 46731190542357) (lf 6862945479326081286160) (lf 46731190542357) (lf 46731190542357)) (node (lf 92487031319405306755432466) (lf 900818886352863276) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038938879508502) (lf 6493920523659648335884) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3506487)) (node (node (lf 10478164998020038606860) (lf 7084306412609045069848) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 34638576115755) (lf 8265042163909842763828) (lf 34638576115755) (lf 34638576115755)) (node (lf 106994141370981130044981282) (lf 936826793187835918) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539327))) (node (node (node (lf 79791760605864921497911300) (lf 878307491728326696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318121824393) (lf 900818886352863260) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115624206496) (lf 1004392886789505044) (lf 106115624206496) (lf 106115624206496)) (node (lf 17114783975) (lf 855774093315112996) (lf 17114783975) (lf 17114783975))) (node (node (lf 7600842271574581174410) (lf 1144021520621748288) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 131403519221927) (lf 7379562407478526738462) (lf 131403519221927) (lf 131403519221927)) (node (lf 113813078204559) (lf 639585917903945736) (lf 113813078204559) (lf 113813078204559)) (lf 3293461)) (node (node (lf 2080579607) (lf 6862972500923845558288) (lf 2080579607) (lf 2080579607)) (node (lf 64325524299813) (lf 1144016568389681196) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973286937) (lf 8560027917512914272268) (lf 5973286937) (lf 5973286937)) (lf 3195205)) (node (node (lf 8191210140627843072142) (lf 7822203197156533583896) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222026797) (lf 9371846809433940754486) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040927463) (lf 7010501419716539875348) (lf 16040927463) (lf 16040927463)) (lf 1144021517400522768)))) (node (node (node (node (lf 1335435) (lf 1008895936929988632) (lf 1335435) (lf 1335435)) (node (lf 1351843) (lf 9371783742546483036184) (lf 1351843) (lf 1351843)) (node (lf 69823350956087) (lf 8265042170506912530496) (lf 69823350956087) (lf 69823350956087)) (node (lf 8523735143) (lf 1098959680723976212) (lf 8523735143) (lf 8523735143))) (node (node (lf 10403029131) (lf 954870335063883822) (lf 10403029131) (lf 10403029131)) (node (lf 102816082649227) (lf 1144019866924613660) (lf 102816082649227) (lf 102816082649227)) (node (lf 8486430125394151096454) (lf 90165524004900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2089087) (lf 8781587019075087368230) (lf 2089087) (lf 2089087))) (node (node (lf 88520417992841) (lf 7600743184681767469072) (lf 88520417992841) (lf 88520417992841)) (node (lf 26941189333009) (lf 7822230227550390878248) (lf 26941189333009) (lf 26941189333009)) (node (lf 123709085573265) (lf 765686707470549000) (lf 123709085573265) (lf 123709085573265)) (lf 3260709)) (node (node (lf 84122774184073) (lf 8264979093723850162192) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819292339) (lf 9371765740242601426990) (lf 12819292339) (lf 12819292339)) (node (lf 2056415) (lf 855760899175579660) (lf 2056415) (lf 2056415)) (lf 3539285))) (node (node (node (lf 11074084997) (lf 107215269134364) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 927828389891653660) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200686117051) (lf 950340894362599432) (lf 140200686117051) (lf 140200686117051)) (node (lf 909361) (lf 936845490254381104) (lf 909361) (lf 909361))) (node (node (lf 9887652990688889487364) (lf 837769597188259894) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11068316686594672508964) (lf 837756396002181150) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 128107668971721) (lf 116009885728810) (lf 128107668971721) (lf 128107668971721)) (node (lf 3252619) (lf 801737494722134064) (lf 3252619) (lf 3252619))) (node (node (lf 6493974569610265067656) (lf 6420178585559972954128) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 106114751783057) (lf 9371900844932887904296) (lf 106114751783057) (lf 106114751783057)) (node (lf 1098997070630109380) (lf 1098953083654209544) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3309873)) (node (node (lf 3959660571) (lf 837753097467166744) (lf 3959660571) (lf 3959660571)) (node (lf 1499289) (lf 9371765743541136310324) (lf 1499289) (lf 1499289)) (node (lf 1827023) (lf 738668408241160206) (lf 1827023) (lf 1827023)) (lf 3539313))) (node (node (node (lf 13355786375) (lf 864780749256523806) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 105557411594268) (lf 57727112241189) (lf 57727112241189)) (node (lf 7084410014100092207262) (lf 122604942229516) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 2007253) (lf 7010528450110397169700) (lf 2007253) (lf 2007253))) (node (node (lf 96216999387275) (lf 1008913531397734458) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026049810447) (lf 8264952079822667284510) (lf 61026049810447) (lf 61026049810447)) (node (lf 1712325) (lf 122608297689148) (lf 1712325) (lf 1712325)) (node (lf 3293453) (lf 1071971067906097212) (lf 3293453) (lf 3293453))) (node (node (lf 83417800140907063963435012) (lf 7822176171160722800656) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8929061901273753084066) (lf 1144013269854748716) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1728711) (lf 765699906978791436) (lf 1728711) (lf 1728711)) (lf 3244349)) (node (node (lf 10551960982613777399830) (lf 810731499300421656) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558541550600218) (lf 9371873829932193398836) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990851) (lf 738678309751390228) (lf 1990851) (lf 1990851)) (lf 107212047613968))) (node (node (node (lf 92918464454789) (lf 107214463729708) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447402121) (lf 1144013269854748700) (lf 128104447402121) (lf 128104447402121)) (node (lf 1630403) (lf 792714904653398036) (lf 1630403) (lf 1630403)) (node (lf 2007273) (lf 1071946878650122276) (lf 2007273) (lf 2007273))) (node (node (lf 9346855575561) (lf 954876383787122766) (lf 9346855575561) (lf 9346855575561)) (node (lf 96218744414351) (lf 7822347315643144585246) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297806) (lf 6493920521460625080328) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3473689)) (node (node (lf 10268893331) (lf 6715425569931664982032) (lf 10268893331) (lf 10268893331)) (node (lf 11363716796102272647188) (lf 1008911876090232876) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564368537) (lf 6494019602851450667020) (lf 14564368537) (lf 14564368537)) (lf 3227975)) (node (node (lf 106113677910161) (lf 6862999526919656341528) (lf 106113677910161) (lf 106113677910161)) (node (lf 33539064438813) (lf 9371900852629469298742) (lf 33539064438813) (lf 33539064438813)) (node (lf 16577847527) (lf 6567788569145960087572) (lf 16577847527) (lf 16577847527)) (lf 89620398571544))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 837759151089598488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 8264952076524132401176) (lf 123708011454609) (lf 123708011454609)) (node (lf 95507501207548606221221916) (lf 8265006138411358617658) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9076870068535266164902) (lf 792714902304587796) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 6198790635083801870468) (lf 105564055535660) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15637749925) (lf 1144014369366392860) (lf 15637749925) (lf 15637749925)) (node (lf 14295834821) (lf 116009618112550) (lf 14295834821) (lf 14295834821)) (node (lf 8523833403) (lf 7674638259462424887334) (lf 8523833403) (lf 8523833403))) (node (node (lf 44533509398543) (lf 1144030866671910996) (lf 44533509398543) (lf 44533509398543)) (node (lf 105015105872015) (lf 819747494782402600) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535523123217) (lf 8781316786604770230280) (lf 44535523123217) (lf 44535523123217)) (lf 3473693)) (node (node (lf 12282159251) (lf 7822230214356251344912) (lf 12282159251) (lf 12282159251)) (node (lf 12148056213) (lf 954876376337989676) (lf 12148056213) (lf 12148056213)) (node (lf 14564270233) (lf 7674611223571009454092) (lf 14564270233) (lf 14564270233)) (lf 3244363))) (node (node (node (lf 1089541) (lf 107212987154460) (lf 1089541) (lf 1089541)) (node (lf 55528357437477) (lf 7822320290746845429784) (lf 55528357437477) (lf 55528357437477)) (node (lf 69823216705591) (lf 8265096213702441074752) (lf 69823216705591) (lf 69823216705591)) (node (lf 140203773452495) (lf 801730904363253796) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 13624270987) (lf 837768497676632116) (lf 13624270987) (lf 13624270987)) (node (lf 837765199679471754) (lf 1008922871206674460) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 57729259970569) (lf 1071972720797663268) (lf 57729259970569) (lf 57729259970569)) (node (lf 1148555360443678942) (lf 8560081977201117233194) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 114910844559503) (lf 756683904920027152) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288703017) (lf 7084387486198430908456) (lf 3288703017) (lf 3288703017)) (node (lf 1008921229322158224) (lf 7010555456314998652936) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3309863)) (node (node (lf 10805780629) (lf 9371810759746200797200) (lf 10805780629) (lf 10805780629)) (node (lf 12282290327) (lf 7822284274044454305838) (lf 12282290327) (lf 12282290327)) (node (lf 2056395) (lf 1098955282677465100) (lf 2056395) (lf 2056395)) (lf 3318163))) (node (node (node (lf 13221666949) (lf 123156241842204) (lf 13221666949) (lf 13221666949)) (node (lf 127005338443943) (lf 810740295393411100) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200686117023) (lf 122604673794056) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990771) (lf 107762877497404) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 954863187500105782) (lf 1171471) (lf 1171471)) (node (lf 26941189349391) (lf 1008893184392396830) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560226109437932765320) (lf 1044951123436044330) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 3514795) (lf 1044931877553012784) (lf 3514795) (lf 3514795))) (node (node (lf 3422724115) (lf 7822131135164449013776) (lf 3422724115) (lf 3422724115)) (node (lf 864788446912512144) (lf 900815587817930796) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 729159) (lf 9002947931467330224136) (lf 729159) (lf 729159)) (lf 3375413)) (node (node (lf 12550627475) (lf 1143997876691763224) (lf 12550627475) (lf 12550627475)) (node (lf 1581225) (lf 7379562419573154644020) (lf 1581225) (lf 1581225)) (node (lf 12986944728738600517712) (lf 6494019603950962294798) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3187075))) (node (node (node (lf 13356032135) (lf 954870333990141982) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 810743593928343580) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356260913) (lf 950350790370050062) (lf 35738356260913) (lf 35738356260913)) (node (lf 8523800631) (lf 7010555471708161441828) (lf 8523800631) (lf 8523800631))) (node (node (lf 113810124972175) (lf 900827140743299136) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943850287122137102) (lf 9371765731446508404766) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 61028331806735) (lf 134154579509308) (lf 61028331806735) (lf 61028331806735)) (lf 3375377)) (node (node (lf 810731505810817156) (lf 819734300642869264) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33538661834789) (lf 954863182198259756) (lf 33538661834789) (lf 33538661834789)) (node (lf 1630359) (lf 6272631652368769122316) (lf 1630359) (lf 1630359)) (lf 3408193)) (node (node (lf 105014166282395) (lf 927825091356885016) (lf 105014166282395) (lf 105014166282395)) (node (lf 138001260109995) (lf 7822257256844736544822) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564549) (lf 855771900063236116) (lf 7852564549) (lf 7852564549)) (lf 819744752043212816)))) (node (node (node (node (lf 1335429) (lf 900827138058944536) (lf 1335429) (lf 1335429)) (node (lf 1008911880453079184) (lf 7822239225953552613400) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1564735) (lf 7822347331036307374138) (lf 1564735) (lf 1564735)) (node (lf 15638257865) (lf 801722101559345172) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454317793767399558) (lf 123156241842220) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104984289417) (lf 954865381221548060) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630279) (lf 127557510103144) (lf 1630279) (lf 1630279)) (node (lf 2056435) (lf 801731997163995174) (lf 2056435) (lf 2056435))) (node (node (lf 44533509398537) (lf 6198790635077291409424) (lf 44533509398537) (lf 44533509398537)) (node (lf 7010555477762724118670) (lf 927833887449907240) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436416017) (lf 738665109706276872) (lf 5436416017) (lf 5436416017)) (lf 3408159)) (node (node (lf 6715326495144419672198) (lf 7822239221555506102288) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 1144037459110920236) (lf 1499191) (lf 1499191)) (node (lf 761883) (lf 792710504258076684) (lf 761883) (lf 761883)) (lf 3490127))) (node (node (node (lf 1409392645) (lf 107214061027356) (lf 1409392645) (lf 1409392645)) (node (lf 88255274414894044026257412) (lf 9371900836136794882072) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638307647519) (lf 8265096218100487585864) (lf 34638307647519) (lf 34638307647519)) (node (lf 139654017630414) (lf 792724804620124198) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 15944059559947) (lf 927848737702264884) (lf 15944059559947) (lf 15944059559947)) (node (lf 33538124898341) (lf 6420223629252828135454) (lf 33538124898341) (lf 33538124898341)) (node (lf 128106595147973) (lf 950357389050527782) (lf 128106595147973) (lf 128106595147973)) (node (lf 9408965512754617893054) (lf 882798990016872490) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 97317584773261) (lf 900799095143366672) (lf 97317584773261) (lf 97317584773261)) (node (lf 35737416572945) (lf 8265006128515753967656) (lf 35737416572945) (lf 35737416572945)) (node (lf 1990867) (lf 801715504489578504) (lf 1990867) (lf 1990867)) (lf 3244331)) (node (node (lf 119307817394313) (lf 9371873810140984098832) (lf 119307817394313) (lf 119307817394313)) (node (lf 12282405033) (lf 8265096203806836424750) (lf 12282405033) (lf 12282405033)) (node (lf 6510321693) (lf 666610814203101198) (lf 6510321693) (lf 6510321693)) (lf 3514795))) (node (node (node (lf 2617319431) (lf 86864371671070) (lf 2617319431) (lf 2617319431)) (node (lf 8486322024707362447522) (lf 927833887449874460) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 105015911243935) (lf 116009215295500) (lf 105015911243935) (lf 105015911243935)) (node (lf 16846315699) (lf 134151156957244) (lf 16846315699) (lf 16846315699))) (node (node (lf 25840603750407) (lf 1144021519950659638) (lf 25840603750407) (lf 25840603750407)) (node (lf 61026184060967) (lf 8264925058224903012382) (lf 61026184060967) (lf 61026184060967)) (node (lf 12175328513094792527882) (lf 122607358148656) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3260681) (lf 1044932977064640562) (lf 3260681) (lf 3260681))) (node (node (lf 1220629) (lf 6420223621556246741008) (lf 1220629) (lf 1220629)) (node (lf 32439284424723) (lf 819754091852234796) (lf 32439284424723) (lf 32439284424723)) (node (lf 974919) (lf 720657313635139596) (lf 974919) (lf 974919)) (lf 3359031)) (node (node (lf 10478020865789331144716) (lf 8264852997332330070040) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1531963) (lf 9371810779537410097204) (lf 1531963) (lf 1531963)) (node (lf 123709958062240) (lf 792711603769704462) (lf 123709958062240) (lf 123709958062240)) (lf 3383707))) (node (node (node (lf 40134926016521) (lf 107213658357800) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318121824421) (lf 819754091852234780) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575585) (lf 950363984509779982) (lf 12953575585) (lf 12953575585)) (node (lf 2023607) (lf 801730897652367396) (lf 2023607) (lf 2023607))) (node (node (lf 6420178585566483398790) (lf 1008911880586788928) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221931) (lf 7822257243650597011486) (lf 131403519221931) (lf 131403519221931)) (node (lf 100949364644900102929432590) (lf 630578718649188360) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 3522833)) (node (node (lf 954862087049461892) (lf 1143993478645383184) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64324987412517) (lf 900822184887795756) (lf 64324987412517) (lf 64324987412517)) (node (lf 5973385289) (lf 7010501415318493364236) (lf 5973385289) (lf 5973385289)) (lf 3522881)) (node (node (lf 8191075032088930599054) (lf 6641611576436974796824) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1126004372998013082) (lf 7822284278442500816950) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047274535) (lf 6493992585651732906004) (lf 7047274535) (lf 7047274535)) (lf 864780748316999696)))) (node (node (node (node (lf 1335431) (lf 954846689523949592) (lf 1335431) (lf 1335431)) (node (lf 319523) (lf 7379535382582227583000) (lf 319523) (lf 319523)) (node (lf 69823350956091) (lf 9371954898024021098554) (lf 69823350956091) (lf 69823350956091)) (node (lf 7449960491) (lf 936830091722719252) (lf 7449960491) (lf 7449960491))) (node (node (lf 5033271307) (lf 878304193596047406) (lf 5033271307) (lf 5033271307)) (node (lf 32438747504683) (lf 927847081589604380) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503794375) (lf 950356289404665892) (lf 15503794375) (lf 15503794375)) (node (lf 16846315707) (lf 1044926379994873894) (lf 16846315707) (lf 16846315707))) (node (node (lf 79724190736521) (lf 6862873421732043227152) (lf 79724190736521) (lf 79724190736521)) (node (lf 8781505959233624260750) (lf 8264925063722461151272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14027448465) (lf 747672308961034248) (lf 14027448465) (lf 14027448465)) (lf 3522847)) (node (node (lf 1261056275853262868) (lf 7379535378184181071888) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 11437512784544503578662) (lf 9371756733043346669614) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 614427) (lf 8560081960708442816524) (lf 614427) (lf 614427)) (lf 3424597))) (node (node (node (lf 4630814725) (lf 102265520603164) (lf 4630814725) (lf 4630814725)) (node (lf 92370051022980) (lf 810734797835190300) (lf 92370051022980) (lf 92370051022980)) (node (lf 106115691405495) (lf 9371900865823608832078) (lf 106115691405495) (lf 106115691405495)) (node (lf 1144045712428351662) (lf 93469226270762) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 24740957888517) (lf 1008913530995081268) (lf 24740957888517) (lf 24740957888517)) (node (lf 26941055082509) (lf 783713199668428830) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035269) (lf 1044951123167608870) (lf 128107132035269) (lf 128107132035269)) (node (lf 794689) (lf 1098971775351881770) (lf 794689) (lf 794689))) (node (node (lf 114909770817673) (lf 1143993478645252112) (lf 114909770817673) (lf 114909770817673)) (node (lf 91880723694654925561987088) (lf 8265069178910537269288) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762089264516544363790356) (lf 936823494652952584) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3359023)) (node (node (lf 1269787) (lf 756688302966538264) (lf 1269787) (lf 1269787)) (node (lf 12953510041) (lf 7084369478396991160372) (lf 12953510041) (lf 12953510041)) (node (lf 1040479) (lf 792721504877281294) (lf 1040479) (lf 1040479)) (lf 3375473))) (node (node (node (lf 9597689991) (lf 810737553727979550) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 98959536521244) (lf 1384489) (lf 1384489)) (node (lf 140200551833775) (lf 950356287794053132) (lf 140200551833775) (lf 140200551833775)) (node (lf 13724904574675183108148) (lf 6494019616045590200356) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 81605370723245044590043146) (lf 927848738104918074) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 25841409253391) (lf 7084360459103108497438) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027415693) (lf 116010422599730) (lf 14027415693) (lf 14027415693)) (node (lf 3195149) (lf 936856480001851452) (lf 3195149) (lf 3195149))) (node (node (lf 46732801155093) (lf 7084306408210998558736) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816619602099) (lf 927840484519739436) (lf 102816619602099) (lf 102816619602099)) (node (lf 1777875) (lf 666609714691473420) (lf 1777875) (lf 1777875)) (lf 3359035)) (node (node (lf 10478164998020038557708) (lf 7822176175558769311768) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 94902964506261946789871642) (lf 9371846808334429126708) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1990887) (lf 1044913185855340558) (lf 1990887) (lf 1990887)) (lf 878285499884830736))) (node (node (node (lf 84122371432583) (lf 1008913530189774888) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289447) (lf 927840484519739420) (lf 128104984289447) (lf 128104984289447)) (node (lf 565315) (lf 950350790772703252) (lf 565315) (lf 565315)) (node (lf 17114783927) (lf 882795691481989156) (lf 17114783927) (lf 17114783927))) (node (node (lf 7600842271574581174406) (lf 954873083104755784) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 105015240155279) (lf 7600923336363444011038) (lf 105015240155279) (lf 105015240155279)) (node (lf 131405532684431) (lf 8781289765007005958152) (lf 131405532684431) (lf 131405532684431)) (lf 3375385)) (node (node (lf 1677910023) (lf 7822203192758487072784) (lf 1677910023) (lf 1677910023)) (node (lf 64325524299797) (lf 900825483422728236) (lf 64325524299797) (lf 64325524299797)) (node (lf 15101272277) (lf 8781388846397831544844) (lf 15101272277) (lf 15101272277)) (lf 3227973)) (node (node (lf 8191210140077751713934) (lf 8264925054926368129048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026781) (lf 8265069186607118663734) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577798375) (lf 8781388850795878055956) (lf 16577798375) (lf 16577798375)) (lf 89620398440472)))) (node (node (node (node (lf 1597579) (lf 1008889885857701912) (lf 1597579) (lf 1597579)) (node (lf 1368227) (lf 7379562404179991855128) (lf 1368227) (lf 1368227)) (node (lf 35738356146207) (lf 9371846814931498893376) (lf 35738356146207) (lf 35738356146207)) (node (lf 8523735119) (lf 8560226080294565445652) (lf 8523735119) (lf 8523735119))) (node (node (lf 11476770955) (lf 1008901984982138926) (lf 11476770955) (lf 11476770955)) (node (lf 837765199679471754) (lf 954873077803057180) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1646665) (lf 116009483075620) (lf 1646665) (lf 1646665)) (node (lf 8523800639) (lf 792726996932493354) (lf 8523800639) (lf 8523800639))) (node (node (lf 97316511015049) (lf 7822104113566684741648) (lf 97316511015049) (lf 97316511015049)) (node (lf 3288719401) (lf 8264952085320225423400) (lf 3288719401) (lf 3288719401)) (node (lf 15101206729) (lf 7010528434717234380808) (lf 15101206729) (lf 15101206729)) (lf 3309861)) (node (node (lf 88520954929289) (lf 9371783738148436525072) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282388647) (lf 7822257252446690033710) (lf 12282388647) (lf 12282388647)) (node (lf 1826971) (lf 882782497342455820) (lf 1826971) (lf 1826971)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 109964249595932) (lf 13221568645) (lf 13221568645)) (node (lf 56628540203047) (lf 954849988058529820) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691372703) (lf 116009215262728) (lf 106115691372703) (lf 106115691372703)) (node (lf 860241) (lf 97867272781874) (lf 860241) (lf 860241))) (node (node (lf 9887652997286160605188) (lf 878304194132918326) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11068316686594672459788) (lf 864777994169057310) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128107132035209) (lf 122606955495466) (lf 128107132035209) (lf 128107132035209)) (node (lf 3285391) (lf 7674647272159237783600) (lf 3285391) (lf 3285391))) (node (node (lf 7674566190327676371080) (lf 6641539514444890226704) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 106114751733905) (lf 9371954888128416448552) (lf 106114751733905) (lf 106114751733905)) (node (lf 972894631594852500) (lf 7674701293364533772296) (lf 972894631594852500) (lf 972894631594852500)) (lf 3162419)) (node (node (lf 3959676955) (lf 864774695634042904) (lf 3959676955) (lf 3959676955)) (node (lf 12953493673) (lf 7084387492795500675124) (lf 12953493673) (lf 12953493673)) (node (lf 2089183) (lf 6494001589552452780046) (lf 2089183) (lf 2089183)) (lf 3277173))) (node (node (node (lf 10134610055) (lf 878307491057238046) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663433) (lf 113254932512796) (lf 26940786663433) (lf 26940786663433)) (node (lf 9371810785588751548590) (lf 950363984375562252) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 2007221) (lf 7674611236765148987428) (lf 2007221) (lf 2007221))) (node (node (lf 87420906365063) (lf 1144016568389681187) (lf 87420906365063) (lf 87420906365063)) (node (lf 61027123585063) (lf 9371756724247253647390) (lf 61027123585063) (lf 61027123585063)) (node (lf 14027366541) (lf 116012436029500) (lf 14027366541) (lf 14027366541)) (node (lf 3326221) (lf 1071984262045827132) (lf 3326221) (lf 3326221))) (node (node (lf 83418980840614172431630340) (lf 8264898028930557345808) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8929043885775664726162) (lf 837769590141796396) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2023635) (lf 792721504743063564) (lf 2023635) (lf 2023635)) (lf 3277117)) (node (node (lf 10551960982613777399822) (lf 819738698689380376) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911276715) (lf 8265096207105371308084) (lf 105015911276715) (lf 105015911276715)) (node (lf 1597603) (lf 747685509006147604) (lf 1597603) (lf 1597603)) (lf 734173610343907344))) (node (node (node (lf 110512261111941) (lf 100066497314860) (lf 110512261111941) (lf 110512261111941)) (node (lf 11879653541) (lf 837769590141796380) (lf 11879653541) (lf 11879653541)) (node (lf 1663171) (lf 950357387842568212) (lf 1663171) (lf 1663171)) (node (lf 2007257) (lf 1098968476816998436) (lf 2007257) (lf 2007257))) (node (node (lf 26939175854093) (lf 1008919579315667022) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403384971431) (lf 8265096195010743402526) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125265038) (lf 6567707497755597504520) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3522841)) (node (node (lf 10671562903) (lf 6862999522521609830416) (lf 10671562903) (lf 10671562903)) (node (lf 11363716799950764670996) (lf 1144019866924613676) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 15101272265) (lf 6567806579146423091212) (lf 15101272265) (lf 15101272265)) (lf 3375433)) (node (node (lf 123705863954577) (lf 7084360455804573614104) (lf 123705863954577) (lf 123705863954577)) (node (lf 35738221977645) (lf 9371954895824997842998) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040911047) (lf 6494019607249497178132) (lf 16040911047) (lf 16040911047)) (lf 107212584615960))))) (node (node (node (node (node (lf 1106053) (lf 878304192119652376) (lf 1106053) (lf 1106053)) (node (lf 864779649745617040) (lf 9371756720948718764056) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 11658630518499585720364) (lf 9371810782835944980538) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1908841) (lf 7010555462912068419604) (lf 1908841) (lf 1908841))) (node (node (lf 7379382255801213173892) (lf 113262784528428) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104447385737) (lf 864793387331960860) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111478853765) (lf 116009886548010) (lf 117111478853765) (lf 117111478853765)) (node (lf 8255332411) (lf 8560081975002093977638) (lf 8255332411) (lf 8255332411))) (node (node (lf 26939175837705) (lf 1144037463741677664) (lf 26939175837705) (lf 26939175837705)) (node (lf 131404458746023) (lf 837761893560320040) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510223439) (lf 87970057519112) (lf 6510223439) (lf 6510223439)) (lf 3490077)) (node (node (lf 10671546503) (lf 8264952072126085890064) (lf 10671546503) (lf 10671546503)) (node (lf 16443154597) (lf 1144027563506122796) (lf 16443154597) (lf 16443154597)) (node (lf 1777817) (lf 8560054939110678544396) (lf 1777817) (lf 1777817)) (lf 3359055))) (node (node (node (lf 872488965) (lf 107213658325020) (lf 872488965) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 7822347312344609701912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576082975) (lf 9371900858127027437632) (lf 34638576082975) (lf 34638576082975)) (node (lf 140203773452463) (lf 90170691387428) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11476885643) (lf 864790095440904244) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131685) (lf 1144030862041055260) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874249) (lf 1071979317867429924) (lf 57729796874249) (lf 57729796874249)) (node (lf 1148555360443547838) (lf 9002803834970951778346) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88520417976457) (lf 810727101253779472) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737416605713) (lf 8264979106917989695528) (lf 35737416605713) (lf 35737416605713)) (node (lf 696403) (lf 7674638242969750470664) (lf 696403) (lf 696403)) (lf 3326247)) (node (node (lf 10268876937) (lf 7600959357463881646096) (lf 10268876937) (lf 10268876937)) (node (lf 105015642742935) (lf 8265006131814288850990) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056347) (lf 720657313769357326) (lf 2056347) (lf 2056347)) (lf 3375457))) (node (node (node (lf 13221798021) (lf 123158389325852) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 837761893560287260) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015911309487) (lf 1044951121154342920) (lf 105015911309487) (lf 105015911309487)) (node (lf 7852679219) (lf 114359947362364) (lf 7852679219) (lf 7852679219))) (node (node (lf 25840603766799) (lf 1008906383028650038) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026184060971) (lf 1144001175226777630) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560262138234951729288) (lf 1098994318964588586) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 3547567) (lf 1071953475719888944) (lf 3547567) (lf 3547567))) (node (node (lf 10134659219) (lf 8264852992934283558928) (lf 10134659219) (lf 10134659219)) (node (lf 105564995911824) (lf 927837185984806956) (lf 105564995911824) (lf 105564995911824)) (node (lf 974937) (lf 6051171644292049518604) (lf 974937) (lf 974937)) (lf 3391797)) (node (node (lf 12550627467) (lf 711652306961285144) (lf 12550627467) (lf 12550627467)) (node (lf 1581209) (lf 7600923348458071916596) (lf 1581209) (lf 1581209)) (node (lf 123709622460577) (lf 765690006005432334) (lf 123709622460577) (lf 123709622460577)) (lf 3219847))) (node (node (node (lf 1122313) (lf 1008913529518686238) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 954858784151683100) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362575921) (lf 950352989393338382) (lf 4362575921) (lf 4362575921)) (node (lf 2023667) (lf 7674638258362913259556) (lf 2023667) (lf 2023667))) (node (node (lf 113811198713999) (lf 927848738507571264) (lf 113811198713999) (lf 113811198713999)) (node (lf 97318524510375) (lf 7084387480700872769566) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028197523471) (lf 1044951124778221630) (lf 61028197523471) (lf 61028197523471)) (lf 3408145)) (node (node (lf 954846693886673028) (lf 837748699420786704) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538661834773) (lf 1008906378532012076) (lf 33538661834773) (lf 33538661834773)) (node (lf 2023575) (lf 6493992581253686394892) (lf 2023575) (lf 2023575)) (lf 3440961)) (node (node (lf 105014166282391) (lf 954846689523761176) (lf 105014166282391) (lf 105014166282391)) (node (lf 855786745484361882) (lf 8264979114614571089974) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7852564517) (lf 1044923084413141012) (lf 7852564517) (lf 7852564517)) (lf 878301992559493136)))) (node (node (node (node (lf 1597573) (lf 927848735823216664) (lf 1597573) (lf 1597573)) (node (lf 8265006124671624741008) (lf 8264961083723387158552) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356244535) (lf 9371873833230728282170) (lf 35738356244535) (lf 35738356244535)) (node (lf 15638257833) (lf 7010564470111323176980) (lf 15638257833) (lf 15638257833))) (node (node (lf 7379454317793767399556) (lf 810743601377476654) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15637749897) (lf 1008908577555300380) (lf 15637749897) (lf 15637749897)) (node (lf 5302198343) (lf 130856044986478) (lf 5302198343) (lf 5302198343)) (node (lf 2056379) (lf 855775192826740774) (lf 2056379) (lf 2056379))) (node (node (lf 10035389090457605750796) (lf 6420151563962208682000) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8781505959783715651750) (lf 954855485616783400) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223377) (lf 7231862342004387381256) (lf 6510223377) (lf 6510223377)) (lf 3440927)) (node (node (lf 1253401) (lf 8264961079325340647440) (lf 1253401) (lf 1253401)) (node (lf 34638307680295) (lf 6715425586424339398702) (lf 34638307680295) (lf 34638307680295)) (node (lf 680011) (lf 7010555458514021908492) (lf 680011) (lf 680011)) (lf 3539279))) (node (node (node (lf 2483134469) (lf 98966985670684) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 9371954879332323426328) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823216672815) (lf 9371900862525073948744) (lf 69823216672815) (lf 69823216672815)) (node (lf 139654017630382) (lf 91270203015206) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 24740957888523) (lf 954862087988478004) (lf 24740957888523) (lf 24740957888523)) (node (lf 24741897609229) (lf 6641584558137745408030) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035271) (lf 116009617293350) (lf 128107132035271) (lf 128107132035271)) (node (lf 1040481) (lf 936842186350624810) (lf 1040481) (lf 1040481))) (node (node (lf 114909770817677) (lf 927820693310242832) (lf 114909770817677) (lf 114909770817677)) (node (lf 4362477609) (lf 9371810772940340330536) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 7674647250169005228040) (lf 1728659) (lf 1728659)) (lf 3260715)) (node (node (lf 14563942553) (lf 8265096187314162008080) (lf 14563942553) (lf 14563942553)) (node (lf 12282405017) (lf 9371900848231422787630) (lf 12282405017) (lf 12282405017)) (node (lf 6241820701) (lf 7010429358823966933006) (lf 6241820701) (lf 6241820701)) (lf 3309923))) (node (node (node (lf 4764803079) (lf 89620801224734) (lf 4764803079) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 1008898681950502940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 140200551866543) (lf 950349690724188172) (lf 140200551866543) (lf 140200551866543)) (node (lf 9224480056519836713138) (lf 6494001601647080685604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 43433863536647) (lf 864793393975787578) (lf 43433863536647) (lf 43433863536647)) (node (lf 61027123601455) (lf 9371729702649489375262) (lf 61027123601455) (lf 61027123601455)) (node (lf 1695947) (lf 1004407182319927344) (lf 1695947) (lf 1695947)) (node (lf 3293449) (lf 1098976173398392882) (lf 3293449) (lf 3293449))) (node (node (lf 46731190509587) (lf 6641584550441164013584) (lf 46731190509587) (lf 46731190509587)) (node (lf 63225878470707) (lf 837768490630152236) (lf 63225878470707) (lf 63225878470707)) (node (lf 581655) (lf 6051198665889813790732) (lf 581655) (lf 581655)) (lf 3408183)) (node (node (lf 10478164980977407000588) (lf 756688303235072024) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 34638710399027) (lf 7600959377255090946100) (lf 34638710399027) (lf 34638710399027)) (node (lf 123709957996704) (lf 8781442890692871716878) (lf 123709957996704) (lf 123709957996704)) (lf 3408255))) (node (node (node (lf 40134926082057) (lf 837761900606865448) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766245) (lf 837768490630152220) (lf 11342766245) (lf 11342766245)) (node (lf 106115691323553) (lf 1044951121556996110) (lf 106115691323553) (lf 106115691323553)) (node (lf 17114783987) (lf 7010564478907416199204) (lf 17114783987) (lf 17114783987))) (node (node (lf 7600770206283894702214) (lf 1008913531800387648) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015240155303) (lf 8264979101420431556638) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405666967751) (lf 7231754255613330292744) (lf 131405666967751) (lf 131405666967751)) (lf 3178773)) (node (node (lf 954862087250813060) (lf 6641611572038928285712) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987412501) (lf 954865381221548076) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973385241) (lf 7231862344203410636812) (lf 5973385241) (lf 5973385241)) (lf 3547567)) (node (node (lf 8191210140627843104918) (lf 6862972505321892069400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1126002723126591642) (lf 9371810780636921724982) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7449927719) (lf 6567779561946705330196) (lf 7449927719) (lf 7449927719)) (lf 878307490117713936)))) (node (node (node (node (lf 1597575) (lf 954870333587488792) (lf 1597575) (lf 1597575)) (node (lf 352291) (lf 7822257240352062128152) (lf 352291) (lf 352291)) (node (lf 35738356211759) (lf 7600959383852160712768) (lf 35738356211759) (lf 35738356211759)) (node (lf 1957999) (lf 1044916484390223892) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 864786796906020910) (lf 2885804043) (lf 2885804043)) (node (lf 90068884478223274941366282) (lf 954868679756480540) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15503843527) (lf 1004399484933111844) (lf 15503843527) (lf 15503843527)) (node (lf 2056437) (lf 1071947978161750054) (lf 2056437) (lf 2056437))) (node (node (lf 88520417992845) (lf 7084234350616960499728) (lf 88520417992845) (lf 88520417992845)) (node (lf 35737416622125) (lf 9371729708147047514152) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085573321) (lf 8560036922513145774088) (lf 123709085573321) (lf 123709085573321)) (lf 3178789)) (node (node (lf 1261056275853262856) (lf 7600896307069098344464) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 11437512784544503578646) (lf 7822239238048180518958) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1007643) (lf 9002803818478277361676) (lf 1007643) (lf 1007643)) (lf 3473749))) (node (node (node (lf 9463472261) (lf 107214866432028) (lf 9463472261) (lf 9463472261)) (node (lf 810740302977712260) (lf 837756396002066460) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 106115691405487) (lf 9371954909019137376334) (lf 106115691405487) (lf 106115691405487)) (node (lf 909417) (lf 936842191719497770) (lf 909417) (lf 909417))) (node (node (lf 80999653353768227677749252) (lf 1144013272338382900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350157) (lf 810734797835304990) (lf 33538393350157) (lf 33538393350157)) (node (lf 128107668906181) (lf 950356289807319082) (lf 128107668906181) (lf 128107668906181)) (node (lf 3162371) (lf 8781505956480817807402) (lf 3162371) (lf 3162371))) (node (node (lf 114910844559497) (lf 6198817656675055681552) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751783081) (lf 9371873823335123632168) (lf 106114751783081) (lf 106114751783081)) (node (lf 102762974726248130400632852) (lf 1044909887320457224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3457327)) (node (node (lf 2080612379) (lf 83565836730392) (lf 2080612379) (lf 2080612379)) (node (lf 1581239) (lf 7822239241346715402292) (lf 1581239) (lf 1581239)) (node (lf 778271) (lf 87970460172302) (lf 778271) (lf 778271)) (lf 3457393))) (node (node (node (lf 10134560903) (lf 837759151492251678) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 100059182366748) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200551833759) (lf 1004399483322499084) (lf 140200551833759) (lf 140200551833759)) (node (lf 2007283) (lf 6567806592340562624548) (lf 2007283) (lf 2007283))) (node (node (lf 81605370723245044590043142) (lf 954870335869190202) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 61026049810471) (lf 7600869293167915466782) (lf 61026049810471) (lf 61026049810471)) (node (lf 1663173) (lf 1044951123972915250) (lf 1663173) (lf 1663173)) (node (lf 3244301) (lf 1044942872669356092) (lf 3244301) (lf 3244301))) (node (node (lf 46731190509573) (lf 7379454313390888255504) (lf 46731190509573) (lf 46731190509573)) (node (lf 133603213631667) (lf 954862082686615596) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777863) (lf 738678309214519308) (lf 1777863) (lf 1777863)) (lf 3391803)) (node (node (lf 1302559) (lf 8264898033328603856920) (lf 1302559) (lf 1302559)) (node (lf 94905178124558541550665770) (lf 7822347327737772490804) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892547) (lf 1071934784022216718) (lf 1892547) (lf 1892547)) (lf 89619861569552))) (node (node (node (lf 110512261111943) (lf 1144006675268616232) (lf 110512261111943) (lf 110512261111943)) (node (lf 11342766217) (lf 954862082686615580) (lf 11342766217) (lf 11342766217)) (node (lf 581699) (lf 950352989795991572) (lf 581699) (lf 581699)) (node (lf 16577781943) (lf 936838887815741476) (lf 16577781943) (lf 16577781943))) (node (node (lf 7600842271574514024582) (lf 954873085252239432) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131404458762415) (lf 7822284265248361283614) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125297862) (lf 720657313366704136) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3408153)) (node (node (lf 3691192343) (lf 8264925050528321617936) (lf 3691192343) (lf 3691192343)) (node (lf 64324987297813) (lf 927847081589604396) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564368585) (lf 6494001588452941152268) (lf 14564368585) (lf 14564368585)) (lf 3260741)) (node (node (lf 88521357598865) (lf 9371729699350954491928) (lf 88521357598865) (lf 88521357598865)) (node (lf 33539064504365) (lf 9371873831031705026614) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638257863) (lf 9002749779680795328532) (lf 15638257863) (lf 15638257863)) (lf 107212584484888)))) (node (node (node (node (lf 1335443) (lf 1008913529116033048) (lf 1335443) (lf 1335443)) (node (lf 1400995) (lf 7600923333064909127704) (lf 1400995) (lf 1400995)) (node (lf 69823350956063) (lf 7822347334334842257472) (lf 69823350956063) (lf 69823350956063)) (node (lf 8523735087) (lf 8781587009179482718228) (lf 8523735087) (lf 8523735087))) (node (node (lf 13624254603) (lf 1008913530592428078) (lf 13624254603) (lf 13624254603)) (node (lf 102266259726498) (lf 1144024264971190300) (lf 102266259726498) (lf 102266259726498)) (node (lf 40136939708425) (lf 122606552842276) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735103) (lf 7010555475006696325162) (lf 8523735103) (lf 8523735103))) (node (node (lf 114908697059465) (lf 8264825971336519286800) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416622097) (lf 9371756729744811786280) (lf 35737416622097) (lf 35737416622097)) (node (lf 14027399313) (lf 7674611221371986198536) (lf 14027399313) (lf 14027399313)) (lf 3162407)) (node (node (lf 10805780631) (lf 7379562399781945344016) (lf 10805780631) (lf 10805780631)) (node (lf 12819292327) (lf 8264979110216524578862) (lf 12819292327) (lf 12819292327)) (node (lf 1728715) (lf 936825693676208140) (lf 1728715) (lf 1728715)) (lf 3424599))) (node (node (node (lf 10000375941) (lf 113262784528412) (lf 10000375941) (lf 10000375941)) (node (lf 88859811084653856798556166) (lf 1008893184392282140) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200686117047) (lf 950349690455752712) (lf 140200686117047) (lf 140200686117047)) (node (lf 860209) (lf 855781796473192498) (lf 860209) (lf 860209))) (node (node (lf 9731940491) (lf 864791194952532022) (lf 9731940491) (lf 9731940491)) (node (lf 1433647) (lf 900806791724892190) (lf 1433647) (lf 1433647)) (node (lf 128107668906121) (lf 950363986388828202) (lf 128107668906121) (lf 128107668906121)) (node (lf 3293443) (lf 855780690384879664) (lf 3293443) (lf 3293443))) (node (node (lf 7674638247921714299016) (lf 6715326490739862650896) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 105564995961000) (lf 810743593928343596) (lf 105564995961000) (lf 105564995961000)) (node (lf 1098997070630109332) (lf 8781505937789120135176) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3195187)) (node (node (lf 10671579283) (lf 900803493189877784) (lf 10671579283) (lf 10671579283)) (node (lf 1581237) (lf 7822257255745224917044) (lf 1581237) (lf 1581237)) (node (lf 1826975) (lf 747675607495917582) (lf 1826975) (lf 1826975)) (lf 3309941))) (node (node (node (lf 11208351879) (lf 900827138461597726) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128487) (lf 116553870049308) (lf 57727649128487) (lf 57727649128487)) (node (lf 9371810785588751548574) (lf 1071979316256817164) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16443416757) (lf 8560054952304818077732) (lf 16443416757) (lf 16443416757))) (node (node (lf 96216999387271) (lf 1144016570873266234) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049777679) (lf 6863008537417445982238) (lf 61026049777679) (lf 61026049777679)) (node (lf 1712269) (lf 122609505796156) (lf 1712269) (lf 1712269)) (lf 3162383)) (node (node (lf 83418980840616371454885892) (lf 9371702673355143708688) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8929061900174174208146) (lf 864791188308672556) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728663) (lf 87970325954572) (lf 1728663) (lf 1728663)) (lf 3309885)) (node (node (lf 10551960982613777367054) (lf 837753097467297816) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911211163) (lf 9371900851529957670964) (lf 105015911211163) (lf 105015911211163)) (node (lf 133056343589026) (lf 792721505279934484) (lf 133056343589026) (lf 133056343589026)) (lf 878288798419763216))) (node (node (node (lf 92919001391241) (lf 107214597963820) (lf 92919001391241) (lf 92919001391241)) (node (lf 97318121808009) (lf 864791188308672540) (lf 97318121808009) (lf 97318121808009)) (node (lf 1613893) (lf 116008409333780) (lf 1613893) (lf 1613893)) (node (lf 1908953) (lf 765703200144965670) (lf 1908953) (lf 1908953))) (node (node (lf 44531361898509) (lf 1144027568137027662) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015105904783) (lf 9371900839435329765406) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092016033906830) (lf 666607515668217864) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3375389)) (node (node (lf 10268893319) (lf 7084360451406527102992) (lf 10268893319) (lf 10268893319)) (node (lf 12148170917) (lf 954873077803057196) (lf 12148170917) (lf 12148170917)) (node (lf 1843417) (lf 765688906493804556) (lf 1843417) (lf 1843417)) (lf 3424585)) (node (node (lf 123708011454623) (lf 7379508360984463310872) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738221977629) (lf 7379562422871689527354) (lf 35738221977629) (lf 35738221977629)) (node (lf 16040911015) (lf 765693304540315668) (lf 16040911015) (lf 16040911015)) (lf 810737553325326360))))) (node (node (node (node (node (lf 1138821) (lf 864780748853870616) (lf 1138821) (lf 1138821)) (node (lf 1008894837821472912) (lf 6863008534118911098904) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 11658617006051033448476) (lf 7822320309438543102010) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 7047028777) (lf 7674638249566820237332) (lf 7047028777) (lf 7047028777))) (node (node (lf 7379454313395251101828) (lf 116559171977260) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11879653513) (lf 900822184887795740) (lf 11879653513) (lf 11879653513)) (node (lf 14295801989) (lf 14161281084) (lf 14295801989) (lf 14295801989)) (node (lf 8255266875) (lf 8781442903887011250214) (lf 8255266875) (lf 8255266875))) (node (node (lf 44531361882121) (lf 684626310076760080) (lf 44531361882121) (lf 44531361882121)) (node (lf 131403384938639) (lf 864783491727196200) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465169) (lf 6125057697579801018376) (lf 5436465169) (lf 5436465169)) (lf 3522845)) (node (node (lf 12282224791) (lf 9371756716550672252944) (lf 12282224791) (lf 12282224791)) (node (lf 134702322458773) (lf 1008922871206674476) (lf 134702322458773) (lf 134702322458773)) (node (lf 761931) (lf 8781415867995595816972) (lf 761931) (lf 761931)) (lf 3440975))) (node (node (node (lf 2483101701) (lf 10939105308) (lf 2483101701) (lf 2483101701)) (node (lf 88255274378863047984037892) (lf 8265069170114444247064) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216705583) (lf 9371954901322555981888) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407143362735) (lf 936838893184614436) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 13624500363) (lf 878307492533633076) (lf 13624500363) (lf 13624500363)) (node (lf 33538393350187) (lf 1144037459110920220) (lf 33538393350187) (lf 33538393350187)) (node (lf 99135164195684672269221896) (lf 950352991003951142) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1148555359906676926) (lf 801734196187250730) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 97316510998665) (lf 837748699420655632) (lf 97316510998665) (lf 97316510998665)) (node (lf 4362477613) (lf 9371783751342576058408) (lf 4362477613) (lf 4362477613)) (node (lf 1745107) (lf 8560081958509419560968) (lf 1745107) (lf 1745107)) (lf 3424553)) (node (node (lf 119307280490633) (lf 7822320286348798918672) (lf 119307280490633) (lf 119307280490633)) (node (lf 9076653868811560468630) (lf 9371810776238875213870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1126021966727823514) (lf 6272559595874242691086) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3408225))) (node (node (node (lf 7231862348606289805445) (lf 139648916504604) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 127005338427527) (lf 864783491727163420) (lf 127005338427527) (lf 127005338427527)) (node (lf 105015911309471) (lf 950340894631034892) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443662515) (lf 127554087092284) (lf 16443662515) (lf 16443662515))) (node (node (lf 43432789811215) (lf 1008913531129298998) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637904994343) (lf 6641611579735509680158) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262142083443769480) (lf 950357389721616432) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 3178761) (lf 1098975073886765104) (lf 3178761) (lf 3178761))) (node (node (lf 12013707411) (lf 9371657637358869921808) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 954858784151683116) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 6272532573176966791180) (lf 729111) (lf 729111)) (lf 3506485)) (node (node (lf 837756402512576650) (lf 6862900447727854010392) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1384601) (lf 7822284277342989189172) (lf 1384601) (lf 1384601)) (node (lf 123709958062288) (lf 7010528438015769264142) (lf 123709958062288) (lf 123709958062288)) (lf 3416479))) (node (node (node (lf 22541666230281) (lf 1144021518340046878) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727649128457) (lf 1008901980485435420) (lf 57727649128457) (lf 57727649128457)) (node (lf 1441187619047702576) (lf 950357387439915022) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2089207) (lf 8560081973902582349860) (lf 2089207) (lf 2089207))) (node (node (lf 113811198697607) (lf 954868685058244672) (lf 113811198697607) (lf 113811198697607)) (node (lf 105015240155307) (lf 7379535385880762466334) (lf 105015240155307) (lf 105015240155307)) (node (lf 100948774286038799349235726) (lf 6272523563778688778248) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3440913)) (node (node (lf 954862087250813074) (lf 864770297587662864) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325524299827) (lf 1144014369366392876) (lf 64325524299827) (lf 64325524299827)) (node (lf 9076798002143725928598) (lf 6567779557548658819084) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3473729)) (node (node (lf 105014166282383) (lf 1008889885857513496) (lf 105014166282383) (lf 105014166282383)) (node (lf 1126004372998078634) (lf 9371783759039157452854) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6778560549) (lf 1071944682177413140) (lf 6778560549) (lf 6778560549)) (lf 837759150552727568)))) (node (node (node (node (lf 1138823) (lf 954846689523687448) (lf 1138823) (lf 1138823)) (node (lf 1008911880453030032) (lf 9371765728147973521432) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 35738356244527) (lf 8265096210403906191418) (lf 35738356244527) (lf 35738356244527)) (node (lf 15638012073) (lf 9002812830075578630164) (lf 15638012073) (lf 15638012073))) (node (node (lf 1006739467) (lf 878300895061114926) (lf 1006739467) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 1144016568389681180) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 98531217785703672605851654) (lf 950350791846445092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114816755) (lf 882796790993616934) (lf 17114816755) (lf 17114816755))) (node (node (lf 10035389090457605750792) (lf 6641512492847125954576) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8781442908838841073806) (lf 1008898681950535720) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027448521) (lf 8560027915313891016712) (lf 14027448521) (lf 14027448521)) (lf 3473695)) (node (node (lf 1261021641035644936) (lf 9371765723749927010320) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 65425170161703) (lf 7822230230848925761582) (lf 65425170161703) (lf 65425170161703)) (node (lf 679963) (lf 7231916387398939181068) (lf 679963) (lf 679963)) (lf 3375445))) (node (node (node (lf 4630618117) (lf 100066497314844) (lf 4630618117) (lf 4630618117)) (node (lf 810740302977712260) (lf 756691601501437980) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 69823216672799) (lf 9371954905720602493000) (lf 69823216672799) (lf 69823216672799)) (node (lf 131407076245678) (lf 855775199403425830) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 15944059559941) (lf 954870335466537012) (lf 15944059559941) (lf 15944059559941)) (node (lf 33538124898317) (lf 8264898036627138740254) (lf 33538124898317) (lf 33538124898317)) (node (lf 114912455614601) (lf 122606687060006) (lf 114912455614601) (lf 114912455614601)) (node (lf 1040449) (lf 1044928579018129450) (lf 1040449) (lf 1040449))) (node (node (lf 114910844559501) (lf 954842291477118992) (lf 114910844559501) (lf 114910844559501)) (node (lf 3288670225) (lf 7822320299542938452008) (lf 3288670225) (lf 3288670225)) (node (lf 1744981) (lf 855758700152324104) (lf 1744981) (lf 1744981)) (lf 3391789)) (node (node (lf 14563877001) (lf 9371900831738748370960) (lf 14563877001) (lf 14563877001)) (node (lf 1499317) (lf 9371954891426951331886) (lf 1499317) (lf 1499317)) (node (lf 794719) (lf 8781316789903305113614) (lf 794719) (lf 794719)) (lf 3342697))) (node (node (node (lf 2617368583) (lf 86865915248670) (lf 2617368583) (lf 2617368583)) (node (lf 8486322021408760414342) (lf 1144006672784883740) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551866527) (lf 1004392886252634124) (lf 140200551866527) (lf 140200551866527)) (node (lf 2007157) (lf 747687702123823140) (lf 2007157) (lf 2007157))) (node (node (lf 43433863667727) (lf 878307492936286266) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026184060943) (lf 6715425577628246376478) (lf 61026184060943) (lf 61026184060943)) (node (lf 1663115) (lf 950373882396278832) (lf 1663115) (lf 1663115)) (node (lf 3326217) (lf 936853181466918972) (lf 3326217) (lf 3326217))) (node (node (lf 29139004497941) (lf 6715371526736136437776) (lf 29139004497941) (lf 29139004497941)) (node (lf 92487031301390908245950482) (lf 864790088797028396) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 974871) (lf 6272559594774731063308) (lf 974871) (lf 974871)) (lf 3424567)) (node (node (lf 10478164998020038606868) (lf 6862945483724127797272) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 33539064487979) (lf 7822320306140008218676) (lf 33539064487979) (lf 33539064487979)) (node (lf 1013431976446263456) (lf 882783596854083598) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3506559))) (node (node (node (lf 79790579942186610048679940) (lf 878304193193394216) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879653543) (lf 864790088797028380) (lf 11879653543) (lf 11879653543)) (node (lf 12953460897) (lf 950349691261059092) (lf 12953460897) (lf 12953460897)) (node (lf 16577880247) (lf 9002812838871671652388) (lf 16577880247) (lf 16577880247))) (node (node (lf 7600842263877932630150) (lf 1144019869408149568) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524477583) (lf 9371783745845017919518) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405666967695) (lf 7674476113383164837896) (lf 131405666967695) (lf 131405666967695)) (lf 3277077)) (node (node (lf 1237015) (lf 6715398548333900709904) (lf 1237015) (lf 1237015)) (node (lf 33538661720085) (lf 1008908577555300396) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510288921) (lf 7674584201973245181964) (lf 6510288921) (lf 6510288921)) (lf 3178821)) (node (node (lf 8191210140627843104910) (lf 7084333434206809341976) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738222026805) (lf 8265042165009354391606) (lf 35738222026805) (lf 35738222026805)) (node (lf 6912794663) (lf 738671706776043540) (lf 6912794663) (lf 6912794663)) (lf 1144003925214478352)))) (node (node (node (node (lf 1204363) (lf 1008889885857439768) (lf 1204363) (lf 1204363)) (node (lf 417827) (lf 8264979098121896673304) (lf 417827) (lf 417827)) (node (lf 35738356211743) (lf 7822320312737077985344) (lf 35738356211743) (lf 35738356211743)) (node (lf 8523735147) (lf 1071938082557100052) (lf 8523735147) (lf 8523735147))) (node (node (lf 9597722763) (lf 878307492130979886) (lf 9597722763) (lf 9597722763)) (node (lf 90068884532267569981440010) (lf 1008911876090232860) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893165191) (lf 950357388916310052) (lf 13893165191) (lf 13893165191)) (node (lf 2048244) (lf 8560226090190170095654) (lf 2048244) (lf 2048244))) (node (node (lf 97316511015053) (lf 7379382255796850196496) (lf 97316511015053) (lf 97316511015053)) (node (lf 3288719405) (lf 7379508369780556333096) (lf 3288719405) (lf 3288719405)) (node (lf 114912858284177) (lf 6494019600652427411464) (lf 114912858284177) (lf 114912858284177)) (lf 3227941)) (node (node (lf 1261056275853246472) (lf 7822257235954015617040) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 11437512784544503480342) (lf 8264961095818015064110) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608356753915930) (lf 801717703512834060) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490133))) (node (node (node (lf 10000343173) (lf 105564055535644) (lf 10000343173) (lf 10000343173)) (node (lf 98967120789636) (lf 900806791724777500) (lf 98967120789636) (lf 98967120789636)) (node (lf 106115691405471) (lf 9371954912317672259668) (lf 106115691405471) (lf 106115691405471)) (node (lf 909393) (lf 96767761154096) (lf 909393) (lf 909393))) (node (node (lf 9887580933094851559428) (lf 1144021519816441908) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538124849165) (lf 819741997224263710) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595131529) (lf 950357389318963242) (lf 128106595131529) (lf 128106595131529)) (node (lf 3187075) (lf 9003056036550084984874) (lf 3187075) (lf 3187075))) (node (node (lf 114910844690577) (lf 711647908914774032) (lf 114910844690577) (lf 114910844690577)) (node (lf 97318524493969) (lf 8265096200508301541416) (lf 97318524493969) (lf 97318524493969)) (node (lf 134704470204565) (lf 1071931485487333384) (lf 134704470204565) (lf 134704470204565)) (lf 3506479)) (node (node (lf 1946378259) (lf 810731499300290584) (lf 1946378259) (lf 1946378259)) (node (lf 1499305) (lf 8264961099116549947444) (lf 1499305) (lf 1499305)) (node (lf 1843423) (lf 6493992582353198022670) (lf 1843423) (lf 1843423)) (lf 3482023))) (node (node (node (lf 11208302727) (lf 878304192522305566) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 102258474057756) (lf 22542605918217) (lf 22542605918217)) (node (lf 140200551768223) (lf 116007872462860) (lf 140200551768223) (lf 140200551768223)) (node (lf 16443662549) (lf 765702100633337892) (lf 16443662549) (lf 16443662549))) (node (node (lf 87420906365067) (lf 1008908582051905594) (lf 87420906365067) (lf 87420906365067)) (node (lf 61027123585067) (lf 7822230222052832739358) (lf 61027123585067) (lf 61027123585067)) (node (lf 1663117) (lf 116011227922492) (lf 1663117) (lf 1663117)) (node (lf 3260685) (lf 1044949469739221052) (lf 3260685) (lf 3260685))) (node (node (lf 46732801187861) (lf 7600815242275805528080) (lf 46732801187861) (lf 46732801187861)) (node (lf 6863008549520194945170) (lf 1008905279020367916) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777815) (lf 747685508469276684) (lf 1777815) (lf 1777815)) (lf 3506491)) (node (node (lf 10551960965571011592206) (lf 783709901133545496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 94905178124558541550665754) (lf 8265069185507607035956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892515) (lf 8781505941087655018510) (lf 1892515) (lf 1892515)) (lf 79169333723152))) (node (node (node (lf 84122371432581) (lf 98966985670700) (lf 84122371432581) (lf 84122371432581)) (node (lf 15637749927) (lf 1008905279020367900) (lf 15637749927) (lf 15637749927)) (node (lf 1614019) (lf 950356288330924052) (lf 1614019) (lf 1614019)) (node (lf 2023657) (lf 1044925280483246116) (lf 2023657) (lf 2023657))) (node (node (lf 1187857) (lf 1144024269602144328) (lf 1187857) (lf 1187857)) (node (lf 131403519221903) (lf 7822320294045380313118) (lf 131403519221903) (lf 131403519221903)) (node (lf 8191291231262545068174) (lf 6051198663690790535176) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3424537)) (node (node (lf 3691241495) (lf 9371729694952907980816) (lf 3691241495) (lf 3691241495)) (node (lf 11363716799950764785684) (lf 954868679756480556) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1777877) (lf 747674507984289804) (lf 1777877) (lf 1777877)) (lf 3342661)) (node (node (lf 123705863954585) (lf 6715425574329711493144) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064504349) (lf 8265096208204882935862) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257831) (lf 6494001592850987663380) (lf 15638257831) (lf 15638257831)) (lf 878288798956634136)))) (node (node (node (node (lf 1597587) (lf 1144021517937393688) (lf 1597587) (lf 1597587)) (node (lf 1466531) (lf 7822284261949826400280) (lf 1466531) (lf 1466531)) (node (lf 34638576148527) (lf 8265069192104676802624) (lf 34638576148527) (lf 34638576148527)) (node (lf 7449731119) (lf 765702107344224292) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403045515) (lf 1144009973803499566) (lf 10403045515) (lf 10403045515)) (node (lf 95668988559498) (lf 954876376337989660) (lf 95668988559498) (lf 95668988559498)) (node (lf 57729796874309) (lf 1004407181514620964) (lf 57729796874309) (lf 57729796874309)) (node (lf 115457101795695841518534718) (lf 7231916403891613597738) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 97317584773263) (lf 9371630615761105649680) (lf 97317584773263) (lf 97317584773263)) (node (lf 4362477615) (lf 8264961092519480180776) (lf 4362477615) (lf 4362477615)) (node (lf 15101206673) (lf 8781415865796572561416) (lf 15101206673) (lf 15101206673)) (lf 3211559)) (node (node (lf 10268893321) (lf 7822284257551779889168) (lf 10268893321) (lf 10268893321)) (node (lf 12819292311) (lf 9371783754641110941742) (lf 12819292311) (lf 12819292311)) (node (lf 2056403) (lf 1044912086343712780) (lf 2056403) (lf 2056403)) (lf 3539287))) (node (node (node (lf 11074117765) (lf 116559171977244) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120682653817520134) (lf 1144001175226662940) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 106115691307167) (lf 950352988990685192) (lf 106115691307167) (lf 106115691307167)) (node (lf 663601) (lf 1098976176351641650) (lf 663601) (lf 663601))) (node (node (lf 9731940485) (lf 878307492667850806) (lf 9731940485) (lf 9731940485)) (node (lf 26941189349415) (lf 927828389891768350) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443769540) (lf 950367284923760682) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 3318163) (lf 882802288551755824) (lf 3318163) (lf 3318163))) (node (node (lf 7674638256168252850312) (lf 6862900443329807499280) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 97318457376912) (lf 819750793317302316) (lf 97318457376912) (lf 97318457376912)) (node (lf 9002984002601856041108) (lf 7674728314962298044424) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3227955)) (node (node (lf 10671579275) (lf 954846689523630104) (lf 10671579275) (lf 10671579275)) (node (lf 1482921) (lf 8264979113515059462196) (lf 1482921) (lf 1482921)) (node (lf 1843297) (lf 7010510423617259749390) (lf 1843297) (lf 1843297)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 927848736225869854) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 123151745122332) (lf 57727112241161) (lf 57727112241161)) (node (lf 9371810785588483047582) (lf 950340894765252622) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443416757) (lf 8781415881189735350308) (lf 16443416757) (lf 16443416757))) (node (node (lf 113809185431687) (lf 1144021520219095098) (lf 113809185431687) (lf 113809185431687)) (node (lf 91277957943850287122169894) (lf 7822239229252087496734) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1613965) (lf 127557509644348) (lf 1613965) (lf 1613965)) (lf 3211535)) (node (node (lf 117110136316053) (lf 783705503087034384) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929061901273685835922) (lf 900819985864507436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1827015) (lf 882793497290637324) (lf 1827015) (lf 1827015)) (lf 3350935)) (node (node (lf 86441664369572064459407374) (lf 864774695634173976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001528610987) (lf 9371954894725486215220) (lf 138001528610987) (lf 138001528610987)) (node (lf 7047258181) (lf 801728704534691860) (lf 7047258181) (lf 7047258181)) (lf 810737552788455440))) (node (node (node (lf 110511187435657) (lf 102265520603180) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104984289445) (lf 954863182198259740) (lf 128104984289445) (lf 128104984289445)) (node (lf 11953940559313576148996) (lf 950363984912433172) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135256306680024) (lf 6567833615037838524454) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 26939175854089) (lf 1008922875703066708) (lf 26939175854089) (lf 26939175854089)) (node (lf 131404458746027) (lf 9371954882630858309662) (lf 131404458746027) (lf 131404458746027)) (node (lf 1712209) (lf 7674512142180183867400) (lf 1712209) (lf 1712209)) (lf 3391773)) (node (node (lf 12282175639) (lf 7379508356586416799760) (lf 12282175639) (lf 12282175639)) (node (lf 16443154611) (lf 1008916274136809516) (lf 16443154611) (lf 16443154611)) (node (lf 15101272217) (lf 7010528436916257636364) (lf 15101272217) (lf 15101272217)) (lf 3457353)) (node (node (lf 123705863905425) (lf 7600869289869380583448) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738221912093) (lf 7600923351756606799930) (lf 35738221912093) (lf 35738221912093)) (node (lf 16577781927) (lf 8781415872393642328084) (lf 16577781927) (lf 16577781927)) (lf 878300893584719896))))))
set_option maxRecDepth 524288 in
private def p24008 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7fc5208aa9129206d42da886b1616031c0ed87090f961bf47a281ce90d72c24588886910d6188c7974f558c4a17727a9cb0916223d24587857d031a1e4c33385bb0c9e196432d8689161a2c0435285c70816144458585b11ebe0f2422a8aa89e931e4c3598b068f272c2458886670b761e4c7b58aa88f2729047a98b0916223cec5828f6f1eaa06ec2da86d30c9e1e4c58785691e923cde2928f369edf0fdc7a146d396122c442dd86d31e0a2c3a369c6d308162c245888f698cce3d3e2dd8f688da72c245888f4f15523dbc583865b16021b4c72083fd14811b4e580886908aa113c5818b0506920fbc3694f6f96122c447b6c6670b763dae2218f698d121a92369c6d31c753d3e5848b111e9e2c1c79d8b050cce16ec43486550cb61a2458086a5087a2c0c1ac834914820fdc71d435386a60fa27a7cf531e9e06d45204f4f9e8615a47a785250c9e29041fe81571e6d3cf63e587a49e6b1c240ec4b0994823d5479e89cd16122c140dc864f0cb2196c5868b010a4a055c2b6853507ee3cd27aac5ad1ea53cf65208b09160a161432d8b0107ee0f145838659161a3cf43588aa9161e16f40fb85ca9e9b16dc7aa41bf837e035c0f54b099e8629047a68b0716122aa432c8b0d07fa3cf27a0c56d0a4a3d027b3cf3f0a693d963d587689ec716b45204f5f8a4a15b40b8815303261bcc37a87cb0f8e1c243c881d90b1614d27a6ca411ebe1ab47a64f618f961f223c9c1b50b5a14941018f490f253d7e5848aa9036a196458685ad0a4a16cc327865b1602055c3568b0f04061e4e1008949139a15b40b885350f221e4c3e387c10e161bd438081d7032a3d7607c81cc96133d745848b0703fa1ab45874b099eba16f432c8b0d0c9e290432d8b0916013d762de88690d1a195432d8f05161e3d6c21b86b1160d3d6e0e085bd1dbe0fa40c0818706b53d6622381871dbd3d5e12283a69eab15dc2e54f538cb22c327a8c4491e353d3e2d48f4d9e0e2c3a7a5c5b5082206ec0ec4f4982a20f144e64f478f821e4a7a2c1571e87196c5804f3d883a3cf2584c1570b5a14943588b0f0afa171c0fb81fb139a25242b685350f221f1c37a819700d2146c58447cd8f8e1f327a0c53503263cfe3c887c70de93cf62d985ad0a4a193c0da865b1602055c0e786ff0e021f1c3e0870b0f2607642a385349e771a4433385bb08721a9279cc7910f8e1c2a79bc5351e6b1e4c3e08701039d3cce2f886a29e63031c0874f2f8caa1772796c76919da3cae3d587109e531f1c37f4f278e121f2c3b04f25836a3b84791c1cf1e431c243e586fc9e3f15bc2e14f1d81360bec14f471d80e21c743e186c69e371a44787c6730d49018e10d860100c51bee33486fa9a8717dc6a14717814a169a240c4810e2d350e02e82509a7f0bbc2fb82731e2934ee075805b0acd1d6e3d8875a9a5b196c692c6890d2d33be0508cee86ff087c1bf864706b533be174829e8e2b3c4438a47bd87c61dce26b85a68c1317ac304475983921cea3a0c09b05411cee04780fb016914de021853702d5018e031824e8df718042b346d38c8e0d62362c1c50386008235cc7c50da5008e3a080228d6b1a341f644d58d6a000a199c0fb066512063df8758880f11cc2f1853109010a6e2ba853c846713542d340238536349410c8023046600fc67782b51a65008e69982311a863c340048023007e33bc0228d3f0082101c67f46438f861cea203c5310bc60724787829b1a4a086435c8409080e118c1e58d3b0c8605740a18d2d06fa0e641ab46438432190c3228d2d06fa0e641ad46b98a62178c23987590d721dcc24046bf832a194e36286fa82bb194c0ae86bf0f793c6602f85669e2f018c2b347bb8be218423bac4730902194c3ba87b10f753c5602e824c846308641c282309e27010411b4f118f861c72787c3610e82350610c8230846b086402282348e431ae43904237843208da279c47900be13cc2fd84989a3b0864323823700120d6a3a0c2831a820a6c31e8d248d771aec3a046f188ee011424446bf8d7e1bc2394c7c30e511cf638f86d98f8a1cf235bc7a30db10f3e3df8772853709ec10c8f0b1a7e3c3c0038023007e01046778cff04620d841be83851a5a350c69982170286191429881c902ba1bb435b873b06a20f2c1e783cd1a3a34ec173829a9e1f09ec786c21904653c2e10c8045046534f63df87169a53029c1504d1f8dc6346e3e5870881e7154438687c10f3903c6078800f01e50b3602585eb04790b0616682c11a460b5c69442c1858a0b0469e42cd9a2e347c1668d1a9e130284151477f8f6e1dfa687c25d04aa343a783c5b71e0b15f42e54f038b6e144426684f69de716e477944b581360302255c4b50956159a780c6930bb93b9e77381f3099306fc01044c3899215542614eff8f4e3bf63e387909df71e4c3e087009df31bfc3e387a68d871b0c3c54ef78be218b277ac5b90922133428784f69de7124427d4ef18d221a9a777c5b70a36171a776c1951dd71c243e586f29dd31c443d587ce87cf06e41fb83d687cb0f9c2d283e49dcf06040de81f29dcb0c1c1284ee39dc62a341f88a5e9dc70fcc1ff8b6e9dc316d40da8cec9dbf07040f64edd881a35b61a483949a1b0d241f7837699db105c04ec17703b1026604c809d0b4d089e1088226804f3434016802719d934366b680251a19) (q (ReplayFast.packedGroup 6 0x333c5ba80c905c61ccc39b87cb0f561e943c585c30a8613aa667c5bb09da188c2b3824b19511f363698b4106360cf45ae817b0b0a2da444181f50f9a01fc0d883c116162d3c1fb83491d711f363698b5d168208e418d833d11062dcc28486070ef61f342b385fb09da18ba3e6c5a119a232a46a181ea8ef7333c74180630acd0cbe2c284490da62dec3568b790b6e3c140ff8967068a0cbc7778b7300d6181c1dc8b6916f63e1c55d84290b6e3c140ff89670b0a171c27f81b908ba2d746918fb703421c2429e87cb16ee15ac3bd47558f9a1d52787c68308460f9a32fc14b02ae14f45bb45798af2197a3d9c5bd08aa3c3a2a4c0bf004114ce2928532889311240ea85490b6e1ecc782857d040a147c2e34ced82a23d023d9cfad0a9211247e086d30d1a3f8c2db8f0503fe15fc2e38eef065a13fc7e285b7036a16d43468fdd08ce0ff45ac8b510cce3d4430386a31696185467686410f661c227eec5b71f8a3f940da85b50ec21f2c3848ee103b6031c2888fdc9fcb06d42da868d12d625847d88f5107fa102c4b18f2d08cd3f8e20584171f620ee45b34fe19e521d8a7efc2f506793f765c28f5116c13f063578fad8a9216dc22481d50da63eb44ef81711e0a15f410285c70a422dcc2b886071fba3f0414d4fdd93be16dc2e585c7040a13fc290851916e62dd40368fdb891a12a27d6c54908921a3436985b70afe171c7778b731f5a15ac7eacb770a73149c32c84d90a713eb62db8f0503fe259c2bf85c7065e13fc0da806b0c0e1dec3e587091d120ee45ae477b8ef61b8c254810f091612340618f0316e93e9e3c286e28a93112434685491f5a3e9c4f381711faa1c243e586f31efe15b47eccb871faf196434b4fd5836a16d477081d916ca107478d8b8a9eff3dfc0c98b871fa7052c7e8c5770a793eb622485490da63e9c7d683fd1fa20ee45b24fd1836a16d467684170e121f2c3b0832d08cd3f3e2d68f369f4f1acc2a44f9182ae3cda7bcc157039d3a262da8fb7013a2dec2058fb08e9f14242828b731dea2dd22a4c5491f8a2d3a2a4cb790b56112444181b50b6a1a343698fa716f616ec3338fb11ea21a8c205844d16ba2d040bb809d04721c2438687cb0f821bcc37e878f0f4a1d3c1cb83910a8a152477f829b0b863e444ef85850cfe0cf42f8863f04963a2277fc36d06ce073a2e0c5c11dfe1a5a35ec0030f461af232fc65f1ef13f360b881929f8f071426785a69f6f16d4217809c9e3716ec7a84abf8b6a10ac04e44498d1a1b4c7db85b71e362aec782857d1f8a171c55a83fd1f8e24dc19586af158a199c7d886a308161134224861508ce2acc55b876104721f2c39982e30192144455f4fc99e521b927e3c4ff03fe146429089c5157e2af40a7848d00da15c4303818f09523f063bf86f88f2f1eac3cb46eb8eda1baa78dcfc50b6e15f42e384ff1e0a07ec0fb8fc10da63f1c2238f9d1e36030c7e4832b0d5e27a45ac8067029e043c7e5c18f0dcf21a43734fc98d5e25aa3c2c7cb0f093f1e7e285b71e0a07dc1e44fc58d1a3f0e32d869686a71a341a947b38f961eca14fc21d053d3f062db8f0503ee277c36981fb12ce019c3468f670d2d065e37b80c30f821b9c087418f832e151c0c74f678c9e196c32c8b4f16ee053c29285ad0ada3d9c0cb4fa3885a3e8a7c3c5b703ee3e1a7dfc5950b12073a7dec8690ec914f6293853c9f77151c2a283968907149c2414fb98f6e1ed277fc5ab0b5e19645bb85250ad23e4477f85c29f23193c32c8f9116ed3ede7d78fb315863ed63598aba9f671a342278fb18b76199c352429b832606540a5814f02a201b45a78b7716e6149c32f829a9f5f3ebc5bd86b317153ebe3578fa68a7b196429e4fad87822d5a7d5c0e1041d3ea62b68f7e9f4f1ab45bc4fa5834637da7d1c239072d1cd63db87349f4305440e74f798a4e3de27cfc86b03253e762de8187038207ca7cdc1b907ee053c0e74f99899a169a7cbc5ad02a23e560b88f409f2719cc7a74f9182ae14d27acc5bd1eb13e3e2db8f869f1b13bc078407380ee01cc0104f8b8b761a24339843d0d490f5e1ca83d70e9b1d347c4c7c70ea91d2e3e5874a9f0f15fc2e5479b8f961e6c2a84f858cda19c42ee476b8eda1daa3c4c7b70f113e0e03481949f03197c34b4f7f82a2064a7bec5b70b950f9e1a483e69ef716f42278ede9ef3057c29e4b1181c63bd2587c52b0b4d2c362fb8610960f01a40c84b058b7a10dc76f47138eda1c4a2e4c51f0b9129062d286968da71b4c5204b038f821d3a580c19315531ea4434c7c10ded1b4e58383b516060ef45808b0d16221b4c4348f79161e16dc78281fd08d62aa434b842f0d1a1a2c582835906920fdc7644f79961a1ab45884f778cd219942ee4b07960e2c343578b109eeb1a3434b4f738aa21bcc3e5879a9ee305d42108f6e9e6b16bc0dd85c30f4a1f2c0b884251e693cf679e87089edf15bc2d781bb011a07627b5c68f0bb93d8e295868f0c993d4e16c8ec49e93149c29e4483890614e27a2c513099a13827a1c5270a712c363698d249617051c1ab4b0983720fcc0e749cd832625260e7886b9e521bd23c9c1b502e23c8c0ec408d9dd6064a045c08b000a0232369cb0916221a245848b110cce16ec35286a314821b4c3c98b0707fa3d0a369cf53139a19645868f6308161b4c7a48b0f03ee) (ReplayFast.packedGroup 6 0x1eae2bb814b029e1eac7a447cb94b2277c5bb809d0f96147c5bc87c50f81333e26885a68f971f2c5bc8b4f8afa171a3e5c7c316ed1f1e0ba8fa88f87277c04e87c30f8b05d41db8b5c8f8729644ef87c18b5a3c743dfc7a90f6f21a47d447b18c1e130a3d7c3bf169d1eb62bb85c6813b027452c47ab8cba2d3a3d1c0590acd060e0c180208f4316c4667479f8b5a3e423c9c5b50f251dd62f187748f3b16f477347838cc63e8a3bcc56f1e691db62da8f5e88ff096c68742cd84be0b320edc5b503b50d4610d8ee4869f085c1a74295842e0d4211ec213047909061098240842b085414a4297842a0a5a115c47308fd0846108822a89cf16c427345358a4a14d20efc5b503bd075e2da81d683bb16d40ee469f8b661a7a275c5b109d513a62d884e8845308441144225842208923a4c76d0e911c163d58704891f1efc24747718f8a1dc2398c7b70e611ba63db86e88d831f0436047278f821c9a3a2c7c70e891cbe3e3872e8ea71f2c3a947338f961cca3afc75f0f5d1dde3af87768d9b1e8c36646ef8f621bba26ac7c309a91b763e186dc8ba31eb42e845978f42165a2a8c79f0aa11b063ce855089971e0c265448f8ef2123a001c6c1000508fe2f58213047d3c7e0bb81d98b6a076278ec56f0b8716bc2e14f15802e0d72241c57509051ed62dd87b48b9316dc2e4432f8b060cba585c21f1615172e2dd85ca880f00c42034cef843a33ba784c21b1e293c1610e8f1c9de308747844d1d87023472777c5bb1de1122623b84888c9b14ac326422f843208ba127c21b049d094610d82508b9b16dc2e645c78b6e171a126c21b0499092e10d824a8493086c12445418a4e150229dc5270a7514fe293853e89ef16e427b45cf8b6e173a24cc47909310a8e10e82a2853b087414e42a1843a0a8227cc5b909f113d62dc84f489f716e427d44fd8b7213f2355c5bb0d551a8e2dd86a28d4f16ec353435d843e0d721afc21f06bd0d6e10f835a86af087c1ab4359843e0d620f8c5bd03e107ae2de81ea9dbf16f476f41ed8b7a07b20f7c5bd03dd1a962dd86a48d5316ec3544e89888e3e72741c66d1ec51d0610e87409a7f086c69f4d29843a34a26a1c57b1ddd07ce2de81f28def1bdc0c94d238926159a667c1d70b26139a5bdc4910a2e131a5b4c01102d12aa60ba856f0b5e06545548f1e961305c47b74abb806a020a4b2c13301151ed63388f328f231a243d9478b8b7212442b346ff9f121c2a0dfc5bd037d12c625885668def05d45ae40db8f221f1c37a818e81af035c06d80208b8305ec7bd453d9292063a224c6d3089202742e08abb0a7a15dc2be85810f1514f629e86891f62199c2dd86a30c2a102c55d85c1013a1124369832d0dee0fcc23387670f6e1ed437f8f7d0b8e13fc320865b07921ecc3e4c51f0409190633f86050c811bfe369809d0a7a17043448fb10816112455d832d0b761bdc1f984670ec61f1c37f89e70e123f6237bc9dd16de1f242e38b0908ce1d943e086f712c92c261fe86970cb62d3239bc5b502e20762384c5ad02a22c222e0c5850a7a1a242dd809d08921b4c3338fb10d4617041f98fdf065a38dc66483b9078206a40ce8d210ace018c74082571a8239822e0c6891fae2db42d686b316de3e1c34b8ab90c9e196c0da8b4d07fa3e44777856b16d514f604e84490da62dec29e85770afa160439b878a8a7b02745bd86d308922da41f986b30d5e27a45c5832d0b6e3df42e3853d08ce10442068ac516ce07ec0c3866b068a25ac0338cc91a42159c257808a8a7b16dc2e38f7d0ec21d943e587c10e121bdc6678b59075e2d9c7708ac503f625ac03385c10a7a063a667c7650f821bdc0a7818f00ce147c4b54965831e019c03689650a422daa5bdc09d08922aec5b483f303721b4c5bd8b8b065a3e1c56285b508220ee42338f2d16cd2dee357809c96d31abc5b84b418d16177229ec14b0a792aee359809c8efb1f043be478b96fe2dbc5c3865f13cd1cde3c586b10e6d220e1dc84588f9b177479786650cfd14f629e8b888f93052c0a8853d16d91c463888f6508cd1e2e3588b708ef72c243a7cfe108cd1cfe3d98ac28e0f1db4383473793d22e045c4865f80da17062d68151031e21ac58445438ec2119a197c17b03ea01fc0d8429b8f7e1cfa04ec32f16f215f4777832f16f216dc2be809d13be1b4c5b9806d05361a2433386a31ece1eec33f429b8da62dcc04e832f16f215f42db85c708922da45bd829b0b5a3f5214dc9df00da15f414d8b5d075e2d3c7cd814f0e0221a40c7429b8d0616cc4ef85710b6e171c211866302ea0a6c37987cb0f921a7c30d851116e90cbe369844916d202743568b7b0d123ec44ef85bf03720cbc5b9854316ba1ecc22983af04122d0419e8b4f06360fdc71b45438ade16ac2d7817505361bcc37b87cb0f821c243d48e891e3e2aec282850d16ea2c444b3432f8ade16ac2d7806d0a12181c78f87a90f821df437b84a90a9a0a6a04ec44916d206e42c2832f0d1202745bc86970c9e196c32c8b4f16ee0fdc32f85ad1dde3cdc2b58b72813b0cbc3448fb10892150c1dc8abb0b5616bc3448fb1081616ec33386a316d206e45ae8459013a0c24384874f0f961e941e085c30b822d3a2a1c5ab0b5e16ec33386a30c2a102c2c288830da605ec3d9845716ba2d0419e831b04721f344b3850d0ef6))) (q (ReplayFast.packedGroup 6 0xa5b0c14f0b562d7e7cf8f9a8f7f1efc3d64b5d8d1a0fa252ac1c306b51f160c287c4811b05442b681b5011927961b18e0c92c72c142ab8f7c926f03840f8484f88861a92425c5ad02ea33b23e7c51f0b991efe79587508f2f033c7d881de895b37841b18dd8811b05dc0468f1e86ef123425641d78a6a075c1bb478f9a7a1b523a6c74d0f2e1e3c74d82b71af11e5e15282b3056235f23c7c2ab055a362a3a6c74d1cc235941578e528e9b1d346b182b51cad1d3615482a71ad11d1e7638d95055e3a9230cc00516d1185e003801702d117be2d48f94897305c40468736895b01a45ae4481897212b42b344758bea17cc2b344098b5214d21cbc48108110d3623a834d06ce0e5a2cbc175032511d67258e3f06c638a21cbc3711c450d3671d836b1c49075e3cb8746831305d40b6c3490846198c787874d0729059e0a78192815705b40048166809b2954040834d009a279405583b516c502ae0fe8ac102e2080c4b48d4316fa15c403480ab17123bb47c840ab83fa2b04443888901562db40c48eeb0f5902ae21c8fe48127001c042404d81020d3452a83b5009901460b881b50ada05442d686f70a6a1e3c3cc8d1b0e0e3d740eb404d8a4a07f402689db138a05dc2da8feb13d2198c7c8870d1a8627842b58b4f0d82123428889e2809b16b40fe820302a217bc0268ab7126e05d47a085ad02a2185c55c884f109615b4028404d8ada054402689630afa0e5a026c171036a16cc2b681510b5a1494331842f1f6e1c2c3868f2b0e263ca477e88690d821f3c0e68535032211d43278f37009a1a5c34085970d3e024c05545ef83fa17bc7f58ac48bdf15b40a885ad040605c430c87bf16ce17bc3448b5f00d2132c37b47bf82e205442d687c71e821bcc3278d1b1eea1eb46928b708c3305442d6896b1e821a24265461782ea3dd43278f408bdf15ec1cb44cb8c9e1a5a247c1d91e7214d21cbcd430b8e2d7c27f851100d22d842468b5c869b02041a68b870d5a3fac5c440ab8c36186430b848f0995000e055822b0eee000a1a6ca551fb202041da85ad1efe07e47b687bf13ce2d940a881751e8205443278fdc80a3108c34181b90cc616cc0ba81510b5a14940c986f30dea1d2c7b0879b1e523bf41ca83970d3e0734299834b069a01442f78617015e02ac2f185d09fbb2d940ba8f6d17160ef40c98b570de61d4c7878f7516dd1efe356896b13d22d9c28681750f7d3dfe2d6820701ee3dfc327865b1ffa3f744f34ffd8d5a3ff44e289e913b206d479d879f07ee27727fec5ad1fbb05447ee8f409eff081c07b8fff13ce2b0c5b28fdd036a3ff438688691efd3ffe7f586ad13d203dc0a88fdd08d6064c7b486f316ce2b1468d87ad1eea2dc27fec7ad1f6e2dbc79d8b8a9ff70c8408747bf8f7e3fb27fcc2fb053d3ec67d884ea9fef054c0c94ff581360a7a7f9c05715753fc623d85a69fdb16a42e14a5581023fb44da8a5514b93fa63278f7494ab07f45188feb14c23fa41da8a549fd32d3c331842f1fd2295c5ba86831e561f3c34f861b0a22296a7f4c56d1f8a3dd4529864f1fd13fbe21281da9fdb020452f86ad14c23fae2358f689fd305c40a981931e821bcc2c58d1b1f6d0d4e0e083529fcf00fc11b4fe59f0a3d3a2c9c0c70b2613a27f1c0c703ad2dd60dd8b749fbb05d40b8896303f22ada7eccfd913ca15bc5c34fd98ada15a44f34fd580ce2aa27cec6230bb93e460da8fb69edf06d40ec44998932159a3e1c7c303ad3d9e68d81da9e6f14942da81771f6e1c2c79b870c9ea30f1c2244f3d8d221aaa773c49109e92de60da81ce96ef031c0ed435180ba0d423d0c48d0f412dce79e85c294b31a244efc6670d450d561aa864c92cf14d477e87a70b851f0e2a684e68103296422483c701011eb621081bb1e3d164e2c981d68b8b189479740818b8a3c1c3e18b7713be2964040896716f214343e587a90ade19642418b7300d21eb25bdc45503d91f0e5bc808112ce14343e147ad8efa21a43d64b7588521cda5aec171018e06443d5c8691ea11bde77385348b8b3e445bd85c51faa277c5bd8a590f563e4428d8b730a222dd424685b10ae202044b380690a4a1bdc330866b16ba05d47b746f796f629644ef87ab1f22146c5b9851116ea12342b8808112ce01a42e284ff0dee3d9c37c867f0efe3e723d0c0c70f413f5e2278fc18d221a927d8c7890e1d3eb60a98f409f472d042d34f9d8c0a12a27c8cb4f16f500f601e80c09edf3dcc0c84f65838207ca7b1c01702c53d4638687870f412dee040820e8f5b15dc7e8865902963d0c0c8847d0a9a129a0cacb410d2d06260ba8194830706240c1408181021eb427f8b4e813b05c40da81d681032de43d6809d0a1214145b98b75010216043078b7a8f5705443d58b768f5f115c7b447ad8f5a147c3d747c5830200823d7cb790f5e277c2b787ad0f8a3d427afc1eb0382116a7a8cf1d0b522ddc29cc5770a711ebe4ef809d0f5e296279bcefd0d8212742994f358b26139a353c6890d4d174635e85d09e6719cc3524f2d8af6171a773cf3f03213b9626a86ec808b011411b4b018d121a8a3e5c5ab1e391f163d488690def02744ef83b70ded1eb64ef87ad16f215bc3e247ad8f5a1f2a3e2c9df013a1f1452c87cb13be3b9478e8b01013a277c3d7c14f0f5d3b962bb85ab0b8e2de2687c4cd09ed) (q (ReplayFast.packedGroup 6 0x14a423c85850cce159a03ec07d0c21349e2b98f429a2b11ec23c85d50a32345427b41998332159a68ac0e50c5a13d2683c62d09f909f613e8f0c90cb186c450447f9a0e219423f8e5104c2345267acfd91b052dde1ee85a696c72d8c735448f8b5a123a4b3c67312cd231e2148b7690cb341c6938e6704ae3a121d2c5dd10ca1acc35683a5077a34b4478487384fe00fa1d2c8650d5a1acc2ee83a510e6231a5b0c5850a5211e4335896782fe159a463c47b0a52007c00d88c70b763da434484390886071c2d348c78d5a11dc006801f116e21247ee85ab120605ac0ab88c70fe22d844b3863f0c6e37746f383390c592d863278f75116e237c1fb8de0918f22dc0ab85ab003e14347f689670f4e193c7948f7506ba237c6ef81b91dfd21ce2ee83a508ee3fac45b88491fba16ac481815710e63fb44b387a70c9e3ca47ba88df11670fdc0dc81ce90e711dc23d847909fe142428688f710e61fc244ec7cb1df23e6a1d2c52908f2005447885bb0cce1a2444e85850ace0e940ce88b2891f055c0da848e916711dc7ee88e9114e22cc0ab8838916711dc7ee800d003e05ac2dd85290cce11e42c28567001a376c1e3819f10e208bc67a82571bb1227623b8fdd11d23da42058689114e20240a9889d117e3c6c3d988cf1612216a44ec569081605d441c8b61011a233c227885a90e7160475184c090cb177423b8e01113a22cc43988ed0d5e24142dd86671ed23f744808df908ee3f74480852908f216142b381e502fe219446388451c1b0ff47264df991da20746fc8e0d11b2113c1044e0d8ada054c0c986f51e521c244224df982e205d4706886490e71774700889d1166003400f8015078a207481d88d906ba0ed44638349207a24040b48153078611bc1178873049e37e281ec4771fb940ee2ee83c508ee3f741da8fe91c45227644e83bd11d9227642284771fba2404006847b003e11e423086af120a1a247b483c113be2074104820f02ca0544227845703ce236444e85b509ee0fcc18f81371c0538062ee8e0111da1abc48286891f8611dc7ee88ed11662404006801f108a05ac0ab8f5b87fa3782726c1570b5a3c92706c455118d38062ee8e01077a22ca700ce010bba39341b0801f06ba2364234800d06c208dc1da83c5118e38347b489049c1b0d241b08477001a007c2118ec91cda3f741b781691c1939361b084771fba1a344808e4d10ca0ed44638f3b120a10bc1e2881d011a2112726c4371eb538062ee800d003e00541de83c3076a0f141ad88b3045e21cc12788c71c02227411c831b1cfe39341b18e809c0320744598477001a007c7ee890102d2054c6fc834911b210d42384df99c0237b412a8df887ab11347e043d387aa16541e950398c1a1772813c5f10bb93ff62bf85ca99b302847fe4ccda04e332a64fcc9f19b20ac46665037818e2ac281ac7a71fd931661568c58994b001400380f498bb317415b8ca4a06711a419e42cd84260b327f9c1271fe540c602b8082a05f1ac447e403f807e3c32816c5f7049531563228294989f325462a8c590562313a64ad02d192a0ad464e502d85660adc665501d83761cda13cc279203940ae1438344a0530a2c1a250279886098464e50258bfa093a3acc02b0eb1408e25d8086848f17541238020a04317dc127501f80ae014c187501d8bee015c127501b8bfa092a3aec6b70eb9406602e8248995f32746658255195d405e02b824ca02b015c12450138bee0932808c3850d2d3ba6774869ea01f16647e1500d949a1ac4527500b8bfa0932801c5b90b7a025c0899002a01317c42dc85bb0c55401e2dc85bb0c61401602785eb04793fb62b48feca007014c076454f8bfa3c221c9c02d04490e461c9854f072140062c0858501113ffe05082f9053d3ff6180829e8d9f1ddc36743a58aca1a8c35285fd060a0e941284fe58c8e0d6a7eec5770cb23d0a01dc4b700761222751c1250266138272ac2eb053d0e261af83889c47231c40e8845109624026cbc00b00320302683cd9704c609741338d069b2f365c13282591a21365e7118d089b27364c7578e77054a3b0a6c9cd93054e0ac472e4d939cce0aac7514d7b9af639dc6cf82b31d8535ee6bd8d93056235c26bdc2b7056a399a6b3cd671b2e3a9c15b8d7a9b2f0aac1568d969acf395473582af1acd3f667ec8e75055a36727ecc2af055635ba6c1cead1b060adc72d4fb782ea1f027cfc42b01193e5608b812f09ed3dfe003801702c93d7612c825d1cc13d060f0809f01d506860d080829cc73a7473182ab1d793ce601c8f0c92cf15a44b34f3787ee1e7a775c40110653ae628885c69d4b08047be4e539ab20aac6aa4e3f9cea36741598ec09c530f446cc4e2384be39325b4c1750d8315bc5b04351802e05aa0e9c5fd06a1072e0e5858b03a516d62ea862e8b1b087c10e83e51145139e38787890e1a16d4063848d0d821634273464b9e862da47a4464986b2192c32486a49af3070410341479e923d0c0a38b698086058a264c6890b4d061634685a681af2da406b8b6903e207bc0c284c881bb3e1435440d981b203740104d659ed6358e7c286a499db07e421b847096fb07040f7449784561dc436f40df892e037c27b44ad96fa12b41b483651c492df66ef8e3b06de388a5b4c1bd030207b25b1c2a51d712c160c08b04815f10046f04003815e) (ReplayFast.packedGroup 6 0x8047a88a50894f2d2452884a70cc315f42a6c51f0b8d129e4af84a702ea2cfc5a784ff0a362d0c03483af167a053c0c786f90efe15341db86070da5129e5a7895f0a362d0c034857109fe15f42888b450b62129c4ac8780894f2d1c24684a708fa3f722d8c48d0b6215c429281510b5a1bdc0c8864f0de61be43cd877f0cc23f6c302867e8be71c1c2a844ab8be611d425585770911267e2b681b502ae12e24cbc5f10749262e13f8d40930716b47bc45c183ea17022e7c1f70b9d25a61fe85ab1e4906b60d6819d0acd256632981bc92871004858492f92b2267c4cb8f3b135e246c35689ac923724bc7c78983123610044b4491b932e25644cf892f1f1e260c78382011236053c05581fd12863cec4d78f57131610bc2358e108f2f12343cb46ff884a410c37f8f42932f265c7c7c959077a267a7afc1fd1e0d265e4ac899f076a265a7abc959076a267a4cbc99712b20f144cf49979316260c4cb8959133e246c0ba892f0d8206244d68e51135d3d0e0dc83f91ff525ce5818edc92b33d5c4b984610d5e26bc7838205078225644c1497392e61abc4d749738f22262c333857d1ed22c047c38f43169e102c2278615123625cc27f8997125e0fcc18f84670ec61d9c3a28fb90c82193c32d8983029e34324acc9590772262a4acc3c5133e0f1c4ac832d125e0ff47b4840b08ce1d8468d8ee112863e1c7abc6b313593b367c28b0096bf053c5af4e7b8afa199c33f4e6f8e223c7a70cc18703db07b47d581f2965f0a7c21a82a093a70fcc7ab46aba1421aaa4d3c9d3165e01b403389a693a7274c51145cf8afe173a707c557074601826fac59f0d2d0186031824f00c2159a6f6cf5f08bd37760078007010d355e6ab8ddd1bb209546ed4d579aae38940e48d549aaf0dd40e48d5b04aa355a1bace3704aa38b21b9c37306ea38641b883631c1d0dce6f683731cf60db4735437386ca0dcc7374ded9bda37bc1b38df49c330dd4705836b1c310dd61ba836f06d23b327c1c00f000e020a796c127096b00d425a44bd835e12f4045415b8286056a1a7c645069d08a62f082288a43148479641ff83fe3e3a0dec5711f05047608e81bd03d51b3e063859320b905660a181588927124c262414986ae2c2c0a481b084571b3c11550c1807208ba85fc239163542f6296852702d542ee3238358a09f06ec0bb842103bd0e1e1c3904e8ee3012401280f900e1177e2ef82cd04561dc438f454d8a8e15342545045853a411415050b981c23a2285bc23905c50936007824c816b00ac0e480b4a16b0e1411750b3809e0b2411e44998df61262858c14f0f251f0e3c28d1b0f8537e62858df8a15f0e74181826d049142b632c8f749e6f06e479b50ab82a212e2854c1510f25429e3568c24a14b1ab45f650a3877222f2850c60b1ed5107620e84290822308220ecbff083a30322c9c7851a36164a204c5690811139e28184e68f43140c3d046f78ada1bda2a5c54b0d3d427e32c8482a13b183c262509b8d661ab44d15099882e10745fc5097a1260fa284ac37f07d13cf62268f3c98bb31746704b2f92b201a459750938a5a14ac1ad50918d5a2f2a847cef505ee143a841c50921053cd62868fd4955301b455441db8f0a346c06381dd03b6153479a4f49818a3d22846c50517a93fc62948ff0a11717ec317508981ca144c27cc4cd09f13e662dc8f9889eb137426b84f49fdf0c2c12285dc89a7134c2d34593818e164c2a684ea9dcf06ec7f7450f899a143c7734f01889a358a39ac1db05c21cd43874b0f8bba3c0458747c3818e1f0a7f7c0c51fdd421e24681bb0f2d2c260a98b08a10b054c2f74c0387f2300a841c50518293d5e1fc8080888b11147ab508182a214d283fc151178d41f6005801d02c541ee020816aa0f3087c10d83a687570eac0e94657836a053c25c43558cae0d5283bca7902a62a9283ac21f043a0f92839c0df0d8941c602e824e9a1f144c687506f8dfe0f62010c053004141b616c8296a0d7122427045878b0e0742834c5e10421231e0dd88c6a0cf02c40e8490d86620c7c4864f678a22173a4b7cf670ec11da6198896e89e713cc2b346c38d861da2691c6751a45419661b857917bd418e0638bf2a0c31c8436a4f49863a04322b9c5731e91417e2bd84910a2a130282ec6e302191b2635c86c8a0b7107420b8bfa8e3b0b34025871ca0b30c7c1968b12a0af107420d8bae8d7b1af439150558a2e3bca613cc27180610746094c27882210a461350538df6093a683c5d508f211ec68349d393a601ac48d50518706413e020822ea09b025c075504b8492092c03086fa9e67014c041443d887a3cca824c1711fc51aa633986a8a08f0884730504581420c42777c4391ddd410e212901ca083124c301503f80ae021a81dc0c503b540a62208f689ff70a4c1ec4ff3863e0c9c4eb4fed865a0c9c3694f9388a63e4a7ecc4790a52159a6cacd950a623542763cebf1d8e14c4701483f907e21040104f9b88962df276fc44b1dbd3d0e34484570d492a0e209840d15053bfe0c3845103e13be62eb821b043a18ac186416782ea059a123c21b048d3a9609a9028834300dc0d04b798b562de26c1c5bb1b053a8e1388ff296f7061c5bd4353888e0d4a29dc5730a753a162bf8ea49ccf0e1c7894e519fd63c1a726c1c10b7a0612700c1c103d537e60348ffa9b07)))) (q (q (ReplayFast.packedGroup 6 0x199c2dd83b5073e0204196848a872b1b4c6a183948917159c6688c9304b232a21cac689072a1ed430843959e0e2d3c4b28f6908d615f4333867f0cb635041e48453073a0cf423f416d82da0e5404083c51e0e2d3c29c804c872b1abc1ca4433836a15b4855439588c2064c2248a6082db05b47d741dd9dda2dd20b6c3b502da07743568b6683bb05b41e281dd0d5a27a20eec16d072a0ef41e2819303ba2b145ac856f08c23fec7b88fcd16e21bd48568f291dfa2e240268d41081229840558b7906e237620eec16d072a0ef421981dd02963f4443d86e683bb10bc33181750ade16bc7e684b90de621a4329858b0b1e16540da8d1b1ec21ea42a881dd0d3e3c7424580c309ca185427f84fb14b510ce2198a308dcf21445294395872a05b2338c56f02cd0e5635683bd076a0f145b389e916b219c43738b7082db2e2c1ca8ac3076a0f141de8b5702da19c61e284610d1a10dc0e090ad07d601345be8cef08e10e561da8b65085e0f144f3839516de42b45c3808d14bd0e561da8b65085e0f144f381750cc60ef45ab83490729092e125901b0ce22c021cac7bf072921fe00d801f038e3fc23abc9db02ee2712382cf0f03720fdc3ab8705130521f6033853c90f7053c43e475192de119a324c1b907ee14f20c9c3b7032516c62d690a883270f1c0c983c320ba16c47b48b668b630efc1e181930ea2020482e85b110f6294c52b8a61081a0fbc1a486491d9121ee1df83c303261d44040905d0b623da443d487d82a22d5243dcb5916e20ff420683491d922c2c4f4814f1c2116c668f8a6116ce27a45ac8b4f0a362d3c27f868d1e0e05d42be85b7170215c40b386f31a363b8456281c103f608cc4b58b8900d216c475c8b848f7301a42d847b78f8e21ac384475183263da41e18fae82db279c5b28b6f171605d40b68a5e8dcf05d480546c3836a12e21ebc54507ad120e361846683270f0c04083c7076e0efc24181930dce1d4435789e88ea33c1c5a789d901020af4344887b0caa19647f987b68dcf020418ec6b313cd064e1e180810d5e120c1e183bf076e1b9c04083c7057a102c0c98f07169e1ee422f8b6703f605d4530896b07fa0c74233876510d206f43a8487b8cce29642be867f0be23ae431747b981020af418f887b1a491dae3dc876b08cd21ee3448b4f1e0e195432c87b78f6e3ecc3e4485182a6053c52e47b78b6e11641ac81fb03c602ac1a084d10b4e3324663836518ed064e37380810d662e2c040831f0325150e3b2846683272d940ba90430102102c42888691606064c3db8a5f1a360ff42a1419396ca05d40408b6f1dba15140c9485196ca05d4040840b0e1a1d943db8b6f07de119a3dbcfb315863dbc52f46e78102102c5a5817520ba2d6437386b316ad1b9e52c86151e0e2d3c2be86e71d722d4a373c4ff0dce258429081fb16a2294c55a81b50f2d1b9e064851b16a206f43738df889070f0c1df83b7078e02044b985bf094e1abc3db885109061fe43fd8b6b13d1214643c887716d62d623dbc87d16ce21ec5b544838102102c2418abd08ae296422688510f6e220443f85c51a491ede0dd87b70972052c0a78fd114b92146426885116d7257c6924abd82ea02042058ffb03261bcc37a8d1b0ea63ca455e8b7107de29847df83e6957b102c2258ac51ede2982241c175169e15142b8856d09061d4628d8b808907115c2268b6b1dba1d4479587ad109a214455e8ac112be120a5b5ca59110221fc5b68b6b0b8a120a4b9c3c301020f1c1db83bf08163f0481d8b5716ca279c0ba904321022e2c22b844d15862dbc0dd901d09721c342a28972a1030f0c82ec6af0101410e0a581531fa22e1a81dc6b30101402e3608a609ff7052c0a98fd117113f0635984a69f7b169c344862a9f6b0bc48054ddd873a406a02ac055033e020a586c0351bba0302139c273161931560a18c5484fb00e413e4fab9f56387c15b8e329f570abc1568e249f1f0e1413d8d409ef30e0c7894d599ef235641528d549ef30acc1548e1e8f870aa4719415d9aba0a9c6ac40318a6200c40a1864506da05723bac531006219141b687748dcb031c0da80b1064a04342c3c6e30dca1f0c79485869eaf3ef423347b7882206ec3db4b7b96f616943d94eff81c23bfa3c9c5ad02a210441f987928f8b1f142b341df82ee198c21781de9ea3123428184ea9e93167c4ef431587fe0c54233453382a214ca119c52704663f7268fc6671f812d261018f06968b3f143468e4d086e425a5a1c5ad21012cfe2258f64957314442704ab78b5a05440e64ab39f92072a528c1fd1ef915ce32c8572935f346c7b749ad82f607d470041bf87ca0fac0e18fe4823b05ec0fa81bf023a01ca4b3c74f03a125664ac8d1f1e91257e2e28a5892b3106c81d47b782a612e2260c7b70e0112462668ef50922138408984c08f0713bc318444f83821a4422783ea804f00a401345739e9a068c2b94319863242da171c31b0c3e0b8a38bcd290e2e0a82219cfb5156a25642198ab90d8205d41da8ab6886715bc21a843308722acc55b8ac502ea059c379874b07861e0c36949599ed21ab456247a38a560d72273c17b03d5077e27381de8f373fb404083230652254a051c0a301dd1bee2dd896682fb05f43d1424f849e067c37d46f79c4238c41568d5a82ff05fc0bd8458894f2d2425389d71e0e) (q (ReplayFast.packedGroup 6 0x15f45a7851b0e7f1ee4471471383f63c1a2a5c1d50b6e0fbc1e584771fba2d3c2a5851f0fa61fb4497887f0fb21a243f88429133e0ef43f0454b82be350c3ff8b4f09fe16dc0dd81711fc61c3443480c703aa0f2c43f86810d1213ac42488790e7e23da275c7130fa21c3c3c4861b0852152c27547ff9a86031c5a784ff03aa16dc1e5880b091a21fc344881f0c363ec446343ef88ee2034440887b037620a4442888910023f7437d8815075e05bc3ff8f4b07de1c2c79489830fe9222644288290b6e22041e58b6110fe1a24443c6af11952216406888110f620a44428b4f03fe13fc2db83cb10fe1a240af86af10921fc41f986e5009922161c5857d0b6e102433386af103d2206359880d1102207435787fb103d22062ec85db0baa3e1c1d248778d5e219a406c5d90bb6175444083a5031a1fe443b880d0d5e1fec2458848901b1abc48187fb8cce20343fd48778b7e05bc0ba87fb0cce1abc43b48818d5e0f2c43d88290b6e21fc34488790f26212243dc6af10ce1a242dd83cb10fd21e623b8fdd1205214623b885090ef241446581870df5217e30d8de690a33f74480483d88ee003400f801b002a3f7441f480d9ed2079478347f988ee003400f853b0892349a3a2c1b512923f3237dc66b0ff51976346880c86f715dc32e853e82bf057c3fc88e50bb2176c2ea83a50d5e16dc47e857d1e0e1a243338f691fb20dec0f2887e86f73c6c7eb840882bf1fe4472815f0d5e23f20afc85111f615fc0af81f70b95057e23c852910a223ec2bf86fb118220f43fc88e508ee217c0da8ee1082e1c2c794874510ee23e429d8d270296057c32788ab07fa39bc0e5837b0566221243bc7f911ca11e4294885111f615fc37d88c1107a217c70683c1115521463fc88e508ee20f442888c10d6223f46c18fdd078205ec47c88ab1c1a217a428c5850ff2239429484790df640ba406c5bd03823fc23fcc7f9076a23023fdc5b70afa3f62142c28521811fe63fc83c510191fe681e88f910a223ec41e857d07160ef4455856d02ce1bcc5288d1b10be1fec3fc899e90a30ef400f85d907160d6c455903d11f2003435688fd1e76234c1a483c5101a05a40a98feb1bbd07be0fc81ee909b19ac2de81871fb120a62ec88278bb617541d247fb9e763e2c46987ad11811fe647e842f11811e962cf85990acd1d5e5d7840f18251b06610861f174d12ae2d5889c830311ac36085271e0e10fc22185bd0aee19647e88fdd08ee010c34b8757168219a41de83c50cfe12ac0c081628eaf227c356889a8d8310fc2218757175a110c21f8f07175e1b044bb850d0f4a0ef45c947a58b5215a4221843f086e2e7c21d8b990816170c3d287a70ea63ca453487ab87ee0f9c0ab8fbe8eaf1ab47838437087610fc2218b9d0eae0ef40c687aa8f7f42d433f47ab972e1eac5d74757878a27ca360c6c103f210fc22187570f9e2eba3abc7bf0d8210dc21d843f0ff22e5c5ce83bd0ead1fe60fc8f068f7f1b041e281f9087e3c1c4f946c1878a10fc22186c10d5a27d2360c3bd0f7e10dc21f84430ff21ab40ba8b9f0d822e4a3fcc43f08861ab453447bf887610fc22186ad17311eae4f987579722062453347559a16096c72741ef83821a3421b81ef07d633bc676473f82a2163a38ac1751ad91b9e0bd81f51dbd1a7e17b83408b8b05ec76f42cd8e2a0b322d7c48d0c36031c7d88fe28b2b054c7e6458f8ae22c1a2c5c41b0865140e0638503091a05c43d581bc89333c5c24c44fb836a2de479081d889cb198c3418f0f0eaa1a7a25cc74b1db912be3458696894f16ac0da8b73157d122e2608708889319740b14409802a007c0c58fd8872b01a424680c90a06043c7d384ea863b119c7938ee083273a046e582d31d3505b62dd901b1e92412a026c16d032601341e280810892122c1e284490b0a0ee41e08a590cce1b4c7fe81ff035235044138829068a0c7433f847f0b8a406a18ec6890f6a350c308404d82da013406dc6791a49013602683b5010205b434487b31e36129c06d8193072a3da4205831d0d662d5c8218b7f16de2b0c2b881bb09710d662fd8f2e809b129c0c983c902da349427286590caa193c3448f6901b610243698a5906b237746a0847f00ca3fac7b68f3b072a185420585bb10fe12bc7ce84dd009a279c4f089d713c61d5c4ee89c50a12421a253c19302da0e541de80810892122e3598a5e881329647b484691fbd036e0c9816d14b23da433385810cfe196c1ac8ddd2066036a1acc45308820f2206dc1930da605b433385810cfe196c6a0847f00ca122c32a839514b2139402689e70ff627644eb86b31f3a0c6c04089e31e760ed4282835913ba276c1a48eba809b139432c8655032605b41ca8a590da6036c5c38889168e3e74359831b170601342828e3881b7139432d8655032605b41ca8a5901b62d5c43c8b3d0b521acc7ce808116a63cec7b68505169a1de455a40db872a196c32a864f1ed2102c34486d301b6129c18d840907921db439f44099e760ed41ac8b6f16ca0d2411c8e7e81b7054c06d840889cb196c32c864f032605b41ca888b0ff221dc44386b3210a02047b6884c8917199c2c0867f0cb6350432c864f072a3da4369848b076a3db47f5902908d2092c26e84af8156355c52f89b514ba294c8428a308917160436983c908a60e7419e847f095e) (ReplayFast.packedGroup 6 0x18142628c3f0b3a149c4d38c85025604dc2704801806609f464847f78bd642ca166c3b5205908a62f887e88053128c01440338066193c6fa40339002207c65c88010066013415b881518a100ce3fb8361006620041a2834104a60a24143826f057a330c61f8ca7059a08a23fbccb90aa6013415b8c510fee208e26e85c68fef20043fb881f88de32123fbc801198a19e46618cb9009a0adc62884df103e40ac65f8cc30ab2154c61f84c509461fdc5e886b317851fde65c85a10b3e0fec1fa87f707d62ff240fc12f0c76330240ac12b1909202e0d48c849003200465a48058a6231d2400ccb9056201323fbc52d06c20d8c1b88cb7198a0e647f247e5a16608f43f28c648fd314ac29485dc806700cc0168cbf09be31423f2c1e7057a11623d2c59d0a4e41aa010c0350a5214b404b80208743005400d80ea85e70bcc236811f06810e7e1cf83a10f4913c62dc855909e2169a1efc3df16ed1f4e012810700e11bde198831f12e91a466ca8d8e8ceb356437b44c99f3a29621cbc051105214442e680511052144423b847b09c211e478183970b7214a400a81151e8213221cbc8290036005439f867501d60e5c7af8896872f1abc45040ef865203ba108c3970421178e2b28e0e8bbf1a4478040298052177a018c5e30061139621184e48a6715b42994789860a37721b6c36d18a9009e03280268d2715b45a144bd851a12f21aac69306a91cfe68380508ceb3454028466f814e0a7a001c47300050d563378354888b19d422245a98b5616a237dc3ff20cd1976502815114f1153e183854e8c673df429145c5856601321f7c00705410f760a98a4287af0c047784377948608e453541df9c5a38dc1658e48830b0fdc1a48421037605dc85886c30b120f5a0afc5cd0b8e15fc10240ef81620432067c5651fad014602880ef1052033c41183ef10ae3cec433815f001a007c2ea80150c56186c6a18b491d0a217404287dd0fee1fe40b2806910c6054468140cf81de0fbc028885710b6219443b4051819e0ddc0c2805110ca23c2028c18506ee20a479d88491e0e3a147ba88790406207c32780510fe10616414857d0b8e147c06781df105215f42e384ff207a23a41bb85b701de057c006801f0036005407687ed018e3f140c284091072229c0b581b316c216b40ab88bf085e36b40ed83dd0dfa369c6d581cd055e01320efc8290afa057c5a48e850b8e1fe427f81df1082246c40a81b502e2350c2d788f483bf20a47428b4902be077c3ec80c70fb21fd400a80ef003603b434c882902be00342ea8d430c5620ec042861b00d233ca0efc82906ee077c5a48e850fa605442b685ad0b8a1c2c7c887888b8b3bf47f4853483bf00344148e85003e1fe40b2857d0b8e13fc00a80ef00362d24076815f018e06d434c88290baa350c31585c5101616bc2b581df02de1bec40045c5818e054430d8dae86ef033c414857d07de057c46788351d0a20143fc88d50ada05445a485c70fd213fc1bb8d4311a1033e41485b7019e2d8423080ef0cc210261028f06830b16dc23d85290309033e1f780cf1176219444340cf905203bc067840907de1abc46f44098afa16dc33387e50811033e067889d085a1abc43c8fc51c1a22da216c6af1091033e1f780cf112620ac23b8fdd11323f14706888e819f00542ea8251003603bc07a841708c220a42be85b707de057c067842d08b20a8c6df8dc704720b544378dd7078e18cc3338408885b057c06784610baa171444580150baa006c07780f502be18cc22f842d109117160af80cf082e118400a85d5003603bc07a815f08ee003400f8fdd1f8a05ac432863308be10b46d6887902ae22da2dac42f0cc63ba47c840ef907a03bc1f7865d11b103be07783ef0ff61abc32e88de81df23dc469857d14a20fbc467873f0b8a20243f6815f001a007c00d85d5002a20e43fc88e902ca05442da80ef0896347c478862b10bd1cfe3f6815f0a0e15f442688bf03ee20243fc883902ea23a46a188090fda15f439f48d3907a23b441e83ef11a6236247bc8f711f33c1c41448f783f620a2472c3c5040d17160bd801b002a1712469c1c1086e176400f868d11970ef41f483b506b521962ea866714b20f5431745c58b8a03bc70045b582be3e6c6d28fb30b6a03244328de69183110435348ab8c0e3f6a44ec66707a9226e200879e91171a4431789de8c4307f44b1442d8c4210b46eb48898b563e82442c2931b6122067568ea10562396a43dc28320a120360fa817b101921460638750907b16fc414480d88ae24da3ffc1f51dfd139e07084e68a7714ec7338d268fcb16ec3448f8710fd1f4603487d10b02238a3e8c47708f20194034909d11c513ae06386830a0e13aa3dcc1bb20911e261da87e48b93375c6e48dc108d20afc6e645a996e63dba1f7c3ef1051152e2a588450b5a21422a5c5ab0b5220f21f7c3ef02be152c2e4878903fe1fb23c4c7891f0e216a3c4c5b716c222fc1e581d5018e413c5a7887f09fe1a0434484eb11e117261e2854b82be0fbc2a585c90ff21ee43c48f5f0fed1ee67af88628f13057c2a583ef0b921fe45a4800d003e05942db83cb08f614a400d85d5002a350c783808503fa071c41187dd10fe21740a8868900d23ef4433861b1a0517262be885b101221343fc8839117e23a43c487ed03f617223c4c1750a0e))) (q (q (ReplayFast.packedGroup 6 0x47c6778031023603dc10a8d3f017200b40488c8b19020ab41c185e104ca089a05cc02d012230f461c8c45055a02e436a8d3d20d20dbc6204215823e046c61d802d023e045c0918cef0062024407b82150b8a1e9424d8c830096047c09180f71912320411882570ab517160168cef0062024400582291906012c6448c810462322c12b84a50ab702e436487d2842b08c4641802d012202e43688729042a3232118cc81055a33bc11842158c260b5410a44db855a0abc64d44d58ace045c091859d09c1131608b811f1895119632a864c804b009438e44638a5a0592202cba515962e445d58b971c1a299a201c0511aca18aa1e6cd2f1a320f4469540dd8d1e3d5406e43ad8436087418643ab8dfa151c4d7439d884210945c64399829e21f21c9c1b91e463b9a1c1c78f01710d9e1dc898884230844689435d84ca38921a7c157029e287a199c0071ec50c1e1568080858f068c1b9429b82a62a5214ac31f066225b2108c2111d2509b60a989c084a3053c70583d11bf908fe16982d91d2908b63a6804c844b059c2a28714842f348412f8ec28423099472740d98a5a1e8a015c02b009901be0d4808a8057036401582b300dd03662cf901080df18e465140338bee1772015c033006200ac06c8c6f00de094c12a826118e630e42fe82fb202d01be015802d01b231bc159806f18be0d84112871b0d6e085a037c36100560364637802d056601bc6398255044a1c643ad803300620f5c63e83cb08ca101206cc0d90066336401840d981b20724108822d005600cc018821d04521fa42fe8c8f04c632ca116c211056a00ac0168033006208741b0852b0a5208fc39d86d51a7a0e4c1168c8e847f08742958529045a318a108c03300620874114802b005a0ad40198031043a08fc12a8361044a1c6c35b821718da17841b08465042108fe15a8c610e761b543908229194209743fb4217811e03ec05c40d9805603620b4c255193503662e28c9a805700cc018821d04520df41c2802b05fe03640b48cd319c631f466f8cad04ba17ac66c8c6921661c7c36c836d07960a720b4c2b500990366136878880570e141be80330062087411483610b42167c2ad855d07d20f5c11f83a7042e0ad40b48cb118e632ac6318463005607241e680d90e7505a615a859f0b420fa40b4825118f60f341c68b5a82d331ac672816904ba41843fb42518392094463383cd071a29ea128c2c708c6072401582b50e761b5c35b875b0e72100c19983cd04ba335210bccd319c631f466f8cd718d2085c656423f843a14ac294822d8bfa177210bc143071a09743fb873d069d05a666b8c7f0eb231aa016c02d005631ba0acc39d06064062037c30700dd03663ae8402817717f41828250816b079c104406f8bfa0eac784403385520132018c033192205a41c180b518ea01bc0b48cb9006632442d0859f0a4e00fc26f8cbf06fa0e141408283196e0fb46628c3f1986131401885310946274c60340b580de00cc64883c3007d01be0b483bd046232d465c8c51056a05a40198c9100de001401c822d0da6020461f826704b6118c6618ca7197a0e74810406f8a4e14b403781651972314463a81c902d200cc648837d070a32dc6628031197e02d41408f0a816b149c0198c91197231d42d08c51039205a41be8cb70b3e0fb41c28cc5006232fc37886450286085c015806f046232d415a8361043230fc08280bb0daa1b4414d8295069e0f341c58cbd01b202d464240d9846232d46288c3f020a3194024808f09aa1f5c28e813c816b14a429681e7040a036422c406f846232d465c8c51056a05a41b08033192216842cf855d0aa6063411f8c75005607241be8385075a32dc1f68cc50286056432286ed0dde190c36b86cb052a1cec1e68c65197a202c61f81b1020a079c05a845900020c0c037825b194d08fe0198c91070605a6296852b0b3e16840b4839907d905a61b3852d00663244293907b18a232e4295852d06ba32dc0b48cbd079a31d40e4836514d905a6295852d06ba32dc65c8231196a00cc648816907160d9c62882b5073a329c11f804118ea07241b28a52847f31441188cb50066324411784db0502330c61f8105004a08fa0b4c16906ce314226dc283045d13162ac8553098a136c263436780663f9c6484169806632440b48c3f046b00e4140822e82d314ac296835d196e32e40198c9102d2329c11a826d20a208c465a8cb9056a31d40e48a52846b00cc648826d06cd05a60128231196a041465c852b0a5a0d7465b80331922149c11a836506ce31d402083c702d108d61188cb504b601940198c910a4e15642a98801046a0f0c36386f109b2131a363ccc30bd608c465a825b009632fc25180710d8e321478887e4846b330c0328033192215642a98235197e13142518b16900300cc648852710020a0c33c9051197e2c644028cc4900300cc0228c90847f08c465a825b009600cc6488527047e1c8c36680710936128c3788cbe87330d6c1cc83ea86cf00cc648836506ce31d41c38cc4846300cc6488801046200cc13d8c90900300cc6488cc5100209ec0199051192120060198c9118ea09ec7858cbf1002330c01f898b18a20df465c8cb7039200c2400cc750066324413d8f0b197e14c4400855d0aa620540d8846f103e00fc628481f8b3a02a42708137068920562ac85531002) (ReplayFast.packedGroup 6 0x100424a8e1309ee18fc08f8e0283b307740ad845f040607f44978b4f09fe13cc0ec81f900d23f1402685b515ad13ce22f8b4f09fe15f40ee8f3b040624bc2db805109363f1426e804d0ce220444df8a25145628047bb81b50162031c30d85af0802352462b8da102de13ca338c0690a062a7c5ea85b581620ca40a785918802044222fc49b03ba056c47f8aa3145230c479d8f75186e013430d85011f8a19540558bdb029e100470b8e130c62265c29183391c2a18f470141dd88be350c10181fd125e077454d8c0714462bdc2c882271851164606387b90a0e1c3c254c6e9076303bc02641dd88be089c22f8203125e07f46a1815b03ba2bac0ec81f900d239441de8afd01562b5c1fb8189029e2b7c67e83b101150776101892f1ca2077450a8a2b144a13ac46341dd8ae201a40b8850318160774619445f82b6117c57d815b181e3db461b815b145212a4551445f82b628a45518c0f03aa081c2c88c370d06117c618804d0dfe2eac1da908917ee18542da445f8d06186c2da845e8b23303c7b4902908da0a740268bab07f20a4c18b8e9a8a9330dc254c34b0312117e1da8bf6821f142c2468f510f0e1e343be86eb095218f4087434b877a2f6a088c1cb1f9204420fcca2903fa27220eccaa303fa28ea0adc1f90166117c1e2845f137e0d2c0ad8a7f02ea28ec21081bb03b21c2c7c486711a5a40a453a8a6514ba0d241fa875a8697117c7b6867082b7117c7c5867081671b2c2a4834b016607e436889d3009a0f2c3ae86890f5e0f0414e815b0fca0a4c1a4869721763a9a274c59109d115262a486cb877202ca2a4c1f906961d741e585bb0d1221fc7b4869708b2257c35988e6883f168c270434b878a02ca03ec07f00f9032e3a983e6816707e4059841f019502ce05981f9076a40a42a486cb0d5a2fe2059c1f901660d2c20fc7d30eba1a243d9841f075e1f9220fc75d1ed2102c2d583f721621e3a1a5c3b5016707e405980cb8fa6032c368415b8d662e8a065c75d0d122da47e187e4816702cc50585ab0d5a2fe47b68f691a5a2b7c205804d01960fe485840b38f4602cc5b483bd0197199c2d583cb0d1222bc4568b8f13be213c3788779211a188c7978696816706e42d58813101e27c420f8f6d14b2272430a81770f5a1c2c7948f89009a0fe4149831709f607441e98735016602b41a4834b01963b940ad47a38a921b2e5b483bd0d951b0e20f8f4283f307e454586c308bf1acc54a435383ea3d620fcc1f906a60f143eb435386a6117c3c78fb30eb91e3e3598af488bf07e41a9845f113a1d7222fc3c107721f9402686d10eba117c7b4475d8fee205222fc177080206d40ea85ab0816117c2dd8f1f09f61c2c79481d101520f1c346833d1a821d341ed81c519a60da464d46d18d662faa358c4fd00a10d4e1e281f983f20d4c54586c3152a1ac478d8aa48d873cec338c6ad15490d4e1a986c30fad0d4e361867103f216fc78d86d1030e07047ac8e8906a6111c0f6820f023e038c09080ab0fee30945ee8bad0eba30ca368cfc51e3615bc2d587f7184a2bf45ee8171036a053c1fe89cc8d870ed40fc467183f2285478d85498d5a28aa05ec0bd0a9107e636881f90ce21f5c2df82091f662052338c80103f31b443618f6d03f224bc356878f17f22a942b785ab0a1a1e8c2e18bdd0f5221a433846c38d5a1e8c356878f0ade1b0c79d804d17f22a9457e8bdd08021b1c338886b16f11b4636887a5100a205406787d6902b1acc612480b8162072a402c7a510031a643fbc6b1214d1e963688f6d0d5a30443468f75038210dc58290948da31b443d28fc50faf1acc60047a58da21ab43d28f6908161f4c3f287d720751f963598bc68faf1acc54a8af50b56250a3e9c6b3143d1e965fc8afd154a2f7461286c712d11b4635686d10f473f146968c108da31ab43c7856f0f461b0e5f18a8b15d630445de86d120522e6c21586c28f4702ac79d804d154a2f7420086c71bc11e3e5158f3b14291d7618f8505029e381a067c0cf1ef51d6e14983d28eb315c403688aa89e301a47e581108147017c2ac85a709e2028a3a3c01d0016068c0b1473d843a087c21a83e48da71d34369473b843e08641b9434fa0fe27ea14dc34f053626ea38fc3730e3d1ce626680de8e3f229445886b111691c76440871f05561c7238fc71f1ce91ca675882cf1b891c7e44082a71cc91c7675682a51d811c6e38c871b05560ac4718471b9c420a9c70f47199c4a38cc1528e368e2b36646c682b11ad51bf615b8dea8de32b7c56b8b6915d51bbe04d8b2e886310c451644c1836a05c42608ab68ddb1d1c3768da305523aca376c2b5054e362236cc2c91cf906160a78184834f002c00e816a8333069c85e81988daf187475a46d5878a27aa368c157029e2852365c6ad17b91b263568bc08d8f055c0a78a2a8b6310a42d846b78d163c54150468f802e00240604351800e0d42326c1bb20de1eb2322c4bb0b8d0eee1dd8f0c8c8714342d4c1710ade16a22f5c95d0d5a256a2e9c0110012020a2e2c1c107d5156e356895c898b3d340b544638ba618b21c1c4691ed108c628684a6844f15f475c42158e9e1bea0e2c29f0cde0a740e285a6817340a479d829c805b159c26284d50ace149c296802d008602e41e0816a8173149c231402d8a4e048c08d802d0de23c2c13f84c6805b)) (q (ReplayFast.packedGroup 6 0x38343ef896d0fc23e744c087971a8625fa066cf1b113a199c23083c10d121a8c7b48f87078e1e2406681ff1e0e24ec49c893d068624d40d18157047237da066c31f065a2aaa03fcf6b13bd00b6359802d015a0b84066807f08c21bdc0b683c7068505b6230820b03ba38da066c7911f6601fc37b85ad019a2f945db8b9707e6055c0aac8b3023b103c3a740cd9f6601fc37b84610b5a3da452c840b029a18541e3878908ce0d0c3b087630e661d4c79480cd02ae1eac5ce8b2504723e9471540cd930a2efc5c88b1b03a20ae418c80f91c5606a4688407f8f5e0ee444e8461041601fc1988f6914b2102c0a6862906120bd46d980cd20c62b82066c4670ec21d8c68d87531e523b8456c87ab15d901fe4a289851c1a263203ec1b9081a0552016c6b3019a02b423082e11ed20c744418667063a05342308f6902fe360c34489df0b0a16ec2d683c703ea2dec0b6807f02ae01f432786550cf2069c0eb88c5163e13245f9811d034a0e1c23f862f0bf6159c01681b18b4207aa08ec8c503ea0cbc0d88bef023a181c2808e1a83af19543278d830b0a199c2dd814903ae235c26441d7964a08e431785fb195a159a0d3cb9d172e05261a48d0d03ae1d0c2a38545097101f60fa8b7b0b0a3da40bf86890cce14bc33f87b500fa05240d881a70cce1a24232899713bd01fe0fa8b7b0b0a0f1c0b690590cce0c742308f6902fe360c34489df0b762e4445882b9163601fc32a84c917ae19e41ea814b065e06c45e8811d0c0e140474b43d583ea18bc2fd85670a5a16846548c730a6e13540f5407f83ea2dec1e388b10b0a360c333867f0f6a01fc308431d83ba170478d84610a5e101418f8f6908160f540da8155063e3da4205831d176d0f562e08f1b08c214bc202831f1ed2102c56c8ae102ae161433385ad08ce1d843b187650e963bf439383c7155e08e41c88fbb0a6a193c1b5867f0c0a09a2170c3c101590ae685f8bb6819b02b406686b3113a0ae40a6c3f307fa053215cc3c11ed2102c1dc82b9036a0b840aa8bb685c306d47b4840b1cdd0ae640683c11ed2102c44e8aed15b208ee0dc815480ff161403f814908ca17720a6c3c1177d033605686b30772033419683c1078e2c7c7068b1a819b0cb4359880d078e2aba056c0cd015a15f4230823b029a3ecc3d7890d0ff634b415c83f307fa27e215cca590c2a3da4205866705c206e41c986550c2a055448789eb0ffa3e744ff80c91a860ae44fe4393969e13fc52c86151ed2102c2be86670ed61902170cb4f09fe15f42d689f902ae119c3b187671dfa3ee4320864f0a6a350c2b58a128573120c7a8414d8afa11840a6823b840a172a0a6c7910f5e3ecc2be866714b22d3c30a84ff04760b840a683f307fa0ae4692414d8cce15f452c8615169e13fc0a68f690816119a170c31f0ed10ae632d8bb0847705442b681750b2e212c24586f90c9e3ee43208331063e25c20a6c7630ece3bf47dc86930c9e1902056c0cd029a02b415c86b304763c6c2d6891d139627cc50b83f3075e0e4c0ab8a02857302b40a68f9304771acc36589ca82ab1d3c4c1414d819a1acc11d8155029a3c6c15c87930866106c5ce42b995962bb420786be829b08ec0a681551a3e102c219854284771acc7c981550cce3da436583d482ab118410786671fae1ebc5bd814d82a215b435986f71ed2102c2798be50b2e21a43b28ee308cd03362d787130b5e02b635986830f5e27cc18f8f690816199c7eb8a1707e61d3c34186eb02ae280c0aa814d0f5e27cc18f86890f6628347b4840b0cce3f5c50b83f314b216b40e8845f0ec21d8c3998753015a188c02688190526168c1e9834708c902b6397865b144e27cc30a8a171032206c40e8817009a0a7414980ad0d860b8416f83d30d0a1a1c066823b04720d1c2e889d508ca0ae42f090390bca3ada22fc7af13e60c7c7b4840b0cce3f5c22f8a168dd71ebc4f9831f1ed2102c3338fd7142e0fcc2d6877a8d071acc3c887af0cce3f5c3448f6908161b445f28683172d1b46265884a8b6b14043ac45af8cc216d437586d10a871acc0a8856d1ed2102c33384610a5e16bc57083d515b2165c20283fd10d20c7c2a146eb8d661b2e7b4840b08661a245068e0d1f86280a2dacf1b0b6a3da420584530d961b4635989ca8d971acc35fcaed15961a0e38483f30ce30c7c3a745b59e3611841048f69081610cc1d786b30a5e02ac50b8a0307e6055c6f045af9ed2199c23083d51f8a11622d1c81d0bb915263a788b287ab0f542298aed0f6e2b82279c70907e61d3a22fc3f308cd0d2e0bd8b3e83a306e41f981d083f33f840e541dd87fe01320ecc0e91de907563688bf6830b095473a415b8eb201b435f8780815f168c34b409d878a0274783809d02b62a8c51481851f8a01340558bdb029e02ba0c2c15b181e28a455181d515f606142a441d5981e0ed47b68bf7186e06241a541859f1634b45fb818517b5027604e822703b102760ea81d91a86080c0fe8a9b144630a44978af7018e027438786e9169e13fc1d841d982b607740ea8c2b14522a8c47f8f751f8a195402680ab17b60e940a784010c160f0c70a8b371a8218f4237904683ab076411381d503b213340ee815b15f607041da8b4483ab076411381d503b213340ee815b11fe2a8c51482070a263dd47e28655009a02ac5ed83a5029e) (ReplayFast.packedGroup 6 0x28c08e83b9063e07fc2d683d502aa0ff40fc415595b62ee40eb804c823b2b345c98e0d07722e62088c3c101473c1c23086610409000e03e80d9005a04440f9831f0d5e1c4c7c38b4f09fe16b415c80a30292069c15d811d00062864207877a800716b415c81550292065c23387630eca3ca477e88690e12072c4c186930a663ea40c788db036e19440b98002832f061c0a4840b081e0edc0cb411d82922f9c08e81ea85770524502831d178105560a4898702aa266a0d3c2b90a5e02ac230838b082a116c1a08e0481473e1c15c852f01561c4c5a7857d0b6e118434681c1034e028c4c785b7009a0d040588c7709a63542051c1c108c2028a0d3c2b9082a069c1fe84670ec61d9479488690f8e0b8448f41a7834e28120f9c6af1f0e14bc05587130b5a27d45c9897705720ff40f98b9f03721edc1cc8b99076e2c520f9c71312ee0cc47c389f50afa16dc230868d0382069c5cc80a38cd6061c74480a30ace0d0463b41a78d1a1b42088c07d005a1abc7e283af0e263e1c088845e821b038c4d6407d805a04340f9807d0d5e1acc0d3407d83e6043406c802d05761abc10a86b3063e0ee46098bdf00fa2fea15dc6af057604340f9802d0d662f7c0ab83b917f610541fe831f08ce1d843b187331e520b8c0e589b1065f02c402642e3878e26b459d80c301c608e41718c348577036401682158d5e08520f9c3c1021b00b40f986af021907ce0f980d9005a1abc10a86b30b162bfa10ac6b3175d07ce10a81f301b200b4357810d0d6605246098baf0eae19c4384421583e6036401686af021a0ae429780ab0d662f7c5d7821507fa0c7c20a8f570f8d08562308baf17f60c7c7448f59041e038c08f8631186a187c70441f3805a3f140f986af0d6610120f9c02d0d5e1acc51687b7182504363598a2c81b300b406c81dd06621abc08681f307820ee40fcc04d1f0e2d3c2d6821503ae2b6c0ab8f87009a02c417087030e6207e415d421589fe2b8c372851117e907e67928adb04420f1c55841f383ba1abc086811103f1065e50c8bc1164e0e6403381b3031e065c0f941f9857214bc0558b4f009a02c426e8d52822307741d78b4f09fe0cc402680b103f2283c0a8811100ce0efc59041f9809a3f1419885ad03f228640dc840d042907e60a887c710d60b82086c6b30d5e0cc40fc810d18260f045ef807d07722fea03ec3f300f904361e081a7021a0d2a0fcc0f70a5e1184516820f02a207e4609841b07e602ac6f041f9945a054407b8461041e14bc7e280ab1eb62f7a086c0c301d204320f5cbb917ce06e44c1410d86622e2c5ef8c3507f602c40ab8507156604320a4c3f307fa2f0206cc02d0d5e1acc24180d9029207fc7c383b907a905262d689b117be055c1fe81f9034e304c5ef817b0ffe07d40708bfb03d61694265814883f31b9c0d3c3b9070d036635786b3090616b42978461057202ac0d381f90b6e15f47838b4f0cc2081448f899b130e15b45af8f3702de05d4327898f0cd611441db867f12ba0cb432f89a90902168406c8c7703e60bbc1d341f9857216b42308c13145a0eac5ef81b90ada0cbc5af8fcf02ea193c5fd8a4103f1069e35786b3090614bc05582b908c2069c1c78661130e0edc026895d1fda0d146a082211bd50e3e5a784ff1e0e15f42db84610cc2081448f87f10fde263c0e0856d02ea212c3278eb90a3613444d589a91eee2c3c0ad867f0c1a25720d3c52f01561abc15c86b30b5a149423089b1145a2f7c2b683fd034e2bfc0f690b9009a155c0b7856517f60c9c7d6817f1f52193c43486530cfe1d941e482770512119c307828d1bee31e46178cf9071e12742a8448387823f1420d83af0cc2117e4cd898f0f6e247a20dcc13145a1c2438088690f8e10161d78bfa87ab261c4c78e0d128d0eae1f983fd177d0e1e5ef8aff1c1a2fea197caff0f26304a18ec11d0e110c660c88107156d0b860ee880b0099000e03480028573055c32e423b8b3a41aa0fcc4511c31069e0da856d07fa069a079c6630b663e440bb80f283db070422581ec83af06d47708f210df5069e2ca886b130506961078b7a80f701ec147417f8b5a3ea479f8532819b378472185311c9502b66e58f531d3500b6056802d1f0e11841e08f69019a06944418f870b761a2443f83311ed2102c33386a30c5205b40d3817f07e60ff4451417f836a0cc47b4840b0726193c0bf88511151069e429885507fa08ea0d2c0ad005a03341e08f6908c21a247c385bb034a21fc0d3888283a3120424c417f836a05fa0d3c1ff0d123e4c0b687df1c1a1f8a0d2c0cd1ed211843448f8703fe1f743ed888302db199c5a78f070d4616ec4af8f551cf614ac1e3819d09021eea066c3c11ed2102c33384610d121a8c7c385ad113a3c6c06680f7066205b40da8f07169e13fc7c683c70352068c1a181a7034a2e340ab83fd1b5233e407c8966834b06d40628959034a1d420d3c1b50b5a3b843858f290df601320d2c1c91b5105b6066833101ee3c6c44e866708c20f0434486a31ed2102c7c385bb1e0e2d3c7c683c70f1206a40d1834302da055c1fe8cf91b52119c07c81f882db03dc7c68ac7159e2ab411c8ca91b7606b406484ed15a903361e080cd03fe34945a784ff036a3c6c44e8f690816199c34486a30c9e19540b6897907fa05fe4c183ab0f3d05b60da861502ee))))) (q (q (q (ReplayFast.packedGroup 6 0xb0c36c410b821604146ce4349869234cc0818cf0870f0e1c6da43ab807240c21d3c4a31d7d016e05080ed00b63c621ccc61901050e4e22986a8859f054c04e402b8056315a164c2cf1d2a0b246ea439192ae246403689a4804733ac084802281ff03fc67580fb19e103fe07f81051a9105f6074820c810f021c045858502f90e3e133825b1d25016e02d80ec8717155433f438781fe3412030c5f70cfa0182162c729058a0b0c6ea43599d5e0b1476d435586aa342c1338e7686ab098c1308d3486971d5413082551a250b3e16582cf1b790d2608580ff1ba10cb6175832b853a1a340e2432785d63fd2024c0490202034218fc3c501150c761828402862b06a410742e3806a04a481142e1924626cc0348a4880c319dc03042df806a3cca15dc2bb15062a3c20c8a7a85772a1454c842314f907e615d861d03f10aee61a861f175d0ae648a8a1b00d6274214ac9231366292c2818a488467352c6af85311ac108961598e2483f3186c5d441eb8a2613348398f9883bb39e46d082ad1d61075e0eb895300da26720ebc06900ce2ca20eac61d0c362e820e5c86902cd06f621f81fd08e106de72482d51c65037e1318e24817b133428980df0179069e08c83108347348407c8dca832f133c835418387c61ada0b9c55d0bc505b60fa84e682ab1994232414d80ba42ba0a3c09d1529047608e8fee828b07045a240dd8cce1aaa06cc517092102f605e813c819311e423d86b0808703746b140038086000c2b98154805b105c7374003808600b4001857d1e0e0ee40a34003808600b40018155019207fc49780d9028a05341e08196829b07fc0a6892e828b3f140a683fd0289053684c8331036a1abc7378bf881b307fc4978331036a16dc2308f690d120f0406c814d08b221fc0cb816d1cde230a0a6c0d9169e13fc44e81dd066206d40a68e6f172905360da832f12b103260a681ff125e0cc44308863169e13fc7b48a590d120f040b6840b15ae2b241fe846707261d9c32a86e91f3a2be406480ef158105560218f070afa00b40a3c461028d05363578afc828f1f242e340d98816104420b8d1f17c5010e016800301b21acc0a681a3077205540888fd11fba010c23b86590aee41f4199814703060edc0da84610d5e2f7c5168b3b07fa0cb40b98c2720ae0d5422283a482ab04440aa41a38d6605345ed8afb07fa06d43578c371ed2102c2298bab063e06dc0b9c7110e6d0366001802d029a036435981111fa211840aa905b02e642b422e86af16162f7c5fd8c130692068c71e41738222055482d8461041242b41d5845d1c81036623081730eba03620b9c6b3029a3da420581a717b62bec5fb83fd036a39bc1968172834f1acc055846104122f6c57d8bf714520ff40da86571cde053c2b8863d079230ac3078de4829b1acc1d784611a5a05342bc820902aa416c7e2845d1c820fcc3578c1282ab1abc57f414d9a5a03663578c3680fb0f9452a83ea805b000c03e802d01b2052629c8b4e81b32d3c7c3892f01b21e440a641458d5e2f7206cc145029224bc5a784ff1f0e3c1c2de80d90cce1fec7b48a590d12102c0f281e70c2a34b4055819702aa0cc40d38811142a282c4f8834908ce0e4c3b086550e961d4c3c284c907220f9c1e98a2505a613a20d3c197169e15f40a784670ec61d9479488690396063c07c806918be146c34b856711e60d620aac197125e28045da829502ea119c3b28869037a146c5e74145969e3e1c7d98fc5028905260a487af125e3e1c5a780d9029b0ebc1db86af09fe28ac5ee8b390d8e019c0c786f90efe144428d8c330eb230b206cc92f169e1abc5fc8a2b18220cc4206817507e6119c3b28869037a03620a4cfc50f5e2d3c7c381458d5e24bc02680b1064a13fc5158bdd029e13c406cc51b1859032e8458566805b1abc03e800303d61acc06c8111028a15e40a48fd10296304c4d8906507722fec0fc840d08ce00b43b085890195051635981111fba11dc7e8814b0cb216f460989b1145a427c61780690ae205345fd83af028a1a5a0a6c3f3037210342cb853d0de61bd443485890ea63ca43b283d90396119c1548b8a81b3075c3598155078211847b4845503aa102c3d7892f181e0cc45d5814d17b60d2423387610e9603620aac92f0d6611847b4845503aa102c3d78c0f06622eac51483f308ce1d843b2874b10d2069c0aa8bda83d7000c85681ea83f30cac1e38b3a83e7121429f41eb9f66075e3598c3680fb1abc03e41b7877228a20cbc3f3032d069e2068224832f0ff45de40d9832e0e42051c4f700a101f600187130b7a036405185270aee19647ee8879090e069c0db86970b4a05141e381f509ce0ee403e41459fa219642bb85270c9641f40a28b411eee11d433f41b79fa2052c84f8579075e01341ff86b3145a304c6178bfb081a15c41938f570b2d069e2de81c10d1a08ca06cc1110cce3f5c38984610166303c1f987af1ed22eac2058455063e07540aa8bdb0692119c3b087650e9621a4112839101b2065e11c8173878e2cda0aaca590c2a3da420580b3009a0a4c18a87610e660b7c11c83bf166d047610d821d061501f62de846108b601f482580d71c5e232444f823910e9044632c8d2481b302cc51440a3816630da03ec07d17ce103c5cc407d882a10345cf402d87e61522001c07d01b200b400186af0222) (q (ReplayFast.packedGroup 6 0xa8222dc40f0e81114e2ec83a488a30104164823f07aa1834222c21d071f04c41d242c98082087467780c90262177481c860b0bea0b241c784d109fa148c19c829d081f19e47ba438f80820b6c19c8ff5053a19bc14f90ad09c2001c24442db99de13e419f845b05ce05a42f58cdb1db23744767825b0d3a1d0426b8b351c9a40da164c041043a04c467780c920720d141ea84530c6e122c222410b88a233c2083c2c91d023b1416d8ebc80bf017c0838ec1021634ca083c1070212348202fcd8b021633aa020c0410786010402f830f877a3502165c0390949010602f8041008b0a0479c404180be103c1898a590082085c1ea83c7008a0c3c02682cb095e0c1a022c05f0082296420783d9042e0f541e383bf043204c411b8045001a0e2c2ee820f1eee19ec3018493092a18ca10bc217071e3a02207c05f05060134020830f00be00fc6a082cb060e0f0420784af81c20f9c10487c31ab9103e107879b1c6d0106257840f00be010409882191e1a3504006865b07150c4e7f382c5877e00fa020c05f095e09fc439898b1e16196c02081230199010602f84af04fe262c32d88731e16010409b80cc82db000c35786b3154d033605784e08083017c52c84af04fe0cf4189898b04fa0f5432d8f0d008221cc7858fdd001a04ec1628d05019a05b461144af80be126613d8344882b105476286351d85105631c863d1db50e3e10b838f1a250bce6a98d9b0a62368a011c0231a42362c0838ec085970bcc20a82a905951246020846f1f1e150424c4115822a1242165ce7d05963ac2248c71900990f6624883d880bf017c11684dd009a1c74248c6370c7e3b121eccec10c723b6202fc05f07b20cec207c337081d0f6602f83d90786103e2078306890b18ec31b8eda881b00a476b43d980be0cd41ec840c871717747bb838b0c05110e01884db18ad1036026839909ba0d2c02f833507b10d2e724830d8c6e39120dbc101095a426c4c241318caa12ba078cd970bb9021e3018f2e80bf021c1a5822d00be0c340db845880bf0d2c116808702620c3422c8193081a0bcc22c848508864134078805f09e9121619085ea861b0d2c098830d08d6392431c8e3688cf326c66482a500610d2e043813106960ce4207845996261ab452c8b1486970d2c098804d083711bc1cc43e38c6a0e7e73b8d9f055a3aba1bace711d520ab46cc434b89ba021c19f8131118205a42378e4482d305a44ad85070a162ccc8478b3082d314342ad408786ea08b411f812506ea08b411f803504aa32bc1a5808702d232b21bac375026201342378459024e0e667d58d5c86eb04c41ba8486806f00dc1cc43758262116c2378679077a0f1404584b71fba02ac24c4125824a0b8e1ba8e24826304c452c83d4826304c4116830f047e0b8c0898184861f064c187830685c7014c80f8193060d061612a823f006a0b8c0c2863f0697095411f8caf1992021a0dbc193022a06da179ce811d360b5476241859d820614748425584aa3a047ae8ec2847f0f8c1a58e80826308fc09882f3060d06567978194847f08fc098830794b2085610a84908263121409882c580061acc3578483154d04c616282110262119a162c345058a114c73c8eb1024e0c1c6d042c5868a013431b82c51d4a122a0b6c67d0d5a120c4778679095e14742ee8697183617d42d2868d073e01b422e816d14410b16222812719e904060808d04835f015c0cf83b3035e414a056c2c501590d7602b835d15750d561aa8e611a42099476143879d7e128c761434986920e1c690425d841e0974682425b84b6106a258c3b5067909361268ff8894b40043df449f88de09721aec3b32029092e339824a8347068c68241019b6a040472241a386ba391a07fc0ff034512762d383df014a0a8a1ecc3c7041d0e1e1ec8ec0857f0e1c71b425d9aba03e46da425b84b6367407c8dd084b7041c0808d4883270afc0c9419b999633240cd40878cee19f402a84b1010d085e10b825d04b634d20cdc19b1c6d0f8e1a583e31cc1119601c8667078a11943df425f84be38b224cc0cd013912465d386ad1749122e09b8458882f0844098c131082d097e723825f1a09121e2378416890b0f54241ca5905ea3da21eac3d500062cac3568b2c890311a4465446784220c5420b44658b02022a22fc127006a40fa22dc46f08b111162228d3288b338b468282571c490b0e1618d3a88a73a5473c82571a6d11466dc82571b79111673a82571d21106e6998ceb01fa33c2202c4051d21106620c8ed5094a34c220cc49f094234d220bce251c5a096472342d99db63abc16c8dd2849309240028f0c882b36846bb82d51af9103e11f82f3881a0bcc0db43c98b0a0f22108c40f04211046124800f053d103e207825904be342a207ce771a6a095c74941b7836e38b2206c40f081a3a541688eb0881f3aa476882d51d19103616d82d71cf90b767488d13020236f211fc23f1d2a39f416c8dbc847f0b7411f82d51ba90b7675882dd1b89101676c82dd1ba10ffe345902687fb0bfc02143f3a0363a021f3c2091c6d0f8e12b8d208347068c6c543d98202372a1ead00d148d066e0d5819b0acd0a5654b86ad1531022600780070111098e14a8a2e8047042c011425584c6095412e8e7684c7393c1318e9287a716041408492858716f43e242bf8586371415f8dbc8587) (ReplayFast.packedGroup 6 0x40a4011c0fd006a05e402083c700a600d401180fd007601ec03c8281041a04a4116821d02660bfc2898051009a035c6bd863d07cd01ee011803b041a01041df803501fa0a3c7f383c700a6008c01d82bd00f60c04070812109b2016402687c307cd01ee15e8041077e00d407e828f1fce0edc01180f704a600ec28984d900b218ac09882371e2617a4004835b019901d673e8eab00523462029c3c3008100d602083c3007617c407e8041006a0a0c222822c806b00ec01180fd008213741468ef70be218ac072813f0cf20a0c1df85f102620e9410f87470e3d008e07e803b00463bdc0c28041078600d401d80230c6203f4020809301fe0f1c140822d1dea021c14f40358076008c31685f90bf6175c2ea8ef7200e03f40208ff500ea064c04b8313078e0a3c0298035004202142c082c280eb0f0c10a402380820f0c07e80410076024c03a830100f608b4140802309de18ac29184d90be21604249407b80ea00ec07e8041009a0efc1e38fe709ba067c180828f0be21c640be862a80eb03f40498199007a03fc020803b009a04c41468281045a1294627821d09a20e942ea86270bf2148c03d80750b0219fc34a85a70d8a1c5a0ccc4dd008203f40498199033f0a340bc40fd808203f4677819f023e045c0d3c04d04f60e620cfc041078600ec34f80fd80820f0c01d80fd0c5a17ec3188d0f068103f60208335066e024c07e8287078e097207ec041066a0cdc0498287078e1374107810081cf06dc38b40cd833e028e7618dd3011e03f46e94041819a0c3c06680a3008200ec0738169045a0c040c2c78302f105a626e8178820f3b5c69984a31da5039e77b85f1061218ac23880e501d22392066c0a3008200ec1ea80cd02d200fc77b85f10c56039407384ef0126017c14280390782020a066c3d504aa08fc77b85f100a60c04315822d01ca0612051c10707aa0ef46a0810707aa033405180410076069c0ef822d02f204cc23882ff041b144c31841df819a028c020812902f1069e06680a301ee010401d804d02f2144c26e84d90c6235ec15e819f8c7a009601283a71a4105e60bc863f0c763b0a0bccec10c7a3b5a051c04102f2028c01f81070bd60ef486080fe820f03340bc8041020d028e0668179008200ec12a85eb033e069c05141b79af2169a0d3c3bd0262137411681a700e60a7a0d3c3b505fe11c41e28f8305421a346bc83e90ba60d6a051c0410bd605e40cf80a30079067e07f819989ba0d220cbc43f031505e602083d5019a09540b4cf39042d033601d85f10c563bd43dd40418076010467782f7019a047c08b833d061e0e6402640cd8076010417b833e808300ec0668041067218c431684951a1d010602080cd00760c3c026833f05d6106a0a1cd19055a342a02ccd771b3e33ac0148d9a80830104066830f090e17ac19f816902860f1402c4143867e0af426f84dd1da634cc20682dc80b3137c26e8058819b01041ea8345028609f401f8f0b1a82196c066813704bd050e1a2841707a903ee75782ad1ced010601d8ef70be21eec847862a807b010407d803c820f0ef4081c2552182085a07ece931daa3b2c70a8213009e42cc239802f02861af2051c03500e6030202cc08b1576160402c84be804b085c7408d8b1d860094690409b800623aa03bc47908f6028a020c0771a9100ee01d80410d4e026c05082fd053d026e01d804101920874766403d9b9603f4760403b807600f420a40779b16040c6ce403d807a010403b8339053e0a7400b80a50d1a04c42404077807a010467780c900760874098809b082e0f5419b83bf076e0c1c14f829d002e0294346835b07d201dc6f68137020d01de2b280768137087467780c91f1e0e2a01ec03d013604961de81098786350204dc03d0786026a083c4850809026e01e804119de032401d821d013604c423783c5020e022c2ee8f772081041e10885eb093e341204dc041007a33bc064803b043a1d0426e8f7505b63ddc7979041161900f60208cef007608741a2809304f60a1c01e81310192096c26c838b0bba3ddc33d84930c061254291403d868a0a1c01e4093a136268435789b0807b01041a2803b078e0efc098834105ce33bc064821d0e82026c34684dd0bba3ddc301807702f215647b28773041a0f8401e81b6810f003c04940778aae158c043867e80e70f147c1403b808200ec222860d1a823c347e283ee8077041c14680410076041c0398125009a1294627821d032e042403b80a7014a3e8c30583c5011104260208197020e042403941978baa01442878610824b026c01a8077018100ee039810700823cb40928339026a0a743378f7509c2196401d41258082041c0398cef01920a2c084c21d02621774305831e81f7042407d8dd080ef2cbc14f81a708e101ce0838041009a1114306860b0cd217d41ea8073195e01dc09284a503be16140cf847480ef1e6c0cd808a80e70104222860d0bea19a43058107043a3a941a28127059201dc1e08179033201cc7e8823a82f3338431b8cdc80e7161403b85f50cd2182c2ea819908ea3f440bc819700e50b26044848883bf0b8c08c820901120a7c150844b0621041e22883c308a20b2411f804108b60f6424581df024211ac188810708b1077e11f804108e204e417e81df08b1129664d8cc90566315a245c5eb08b603fc0508489881e))) (q (ReplayFast.packedGroup 6 0x3ffc0a683d5060e0b0401a8e9b1d7a0b5c7624043808619ac0118011004a153c1c9824500f200fc02c821b07aa0d5466686110b0201ec1cd83a31fb202bc078407b804a01e401f802300220be408a4043804a01e401f802300220c0c02c805d043641c481085d506aa010c1ea40798046004417c822d00e701cc01283af1a8101ce0088023004a0174810854f082901660118011004a153c02e83b52042105202bc15908e100d61338358806710640834025804600441db827703a61052008c0230066026c1388025202a00441da8342806700940088023006a00cc1a180570e7e0854049805901fe3fd405640579ed21e2405a4033806a0094008834100ae00cc0bc405789ba008c13780350022008c10d80ff012629642fe838e806b009400883c3067e008c012803507860b340b44035802200941e1833f004600941e183b5019610441164025804a008c01a801104de0d12012c035004a0cd403980570046117c751858309be137425f85590abe06ba039c035066a015c8148025002201cc23784dd020101ce01f85eb08de068a02bc035009a0cd401182f105ca00940668f0d1e16124201ac035082a0096011802505e217dc10d80c90329009601980230bee1844008821b00e601e4064807f0126009426e834900ae09e41dc8aba80f317dc3088581043608a480483050806114c7bb81730f1501ce0118033076a408400a8098806709dc0114011804600440198073025e049c03d80d702560cf404b8ff5007e068c22c807905b1035e258902c80f700cc039802305e204bc095834a80e70044011807300f602d403d801100461e247b4407b806601cc7fa8011007e008c39f8059015a0c1c22c82cd06aa0ed480a407380f601cc52c407b8022008c03d8415004617f4315830500663c14008807b007e04c406b83d506aa015c094902500ee047206bc305076a11c4812812d0e7101ee10d85f7026201ec06485dc80f717dc03d862a817b037c723407b8b7217f410d817300f502be5a081548067026c00880bd067a026c01a801100460b940268033015e03361f181dc815f3e3c6a090511e1602bc1be84e1026e390c6f08e4b0eea38ea019c131004600d4064821b006502f604d801100460ce423780bc819709241d48d40817b01341de83b51a8210441cc40bb993a316465d40b584962c02051c0570b0a093a04dc0350192008c20a8099843617dc0ca40978bfa0bc43168f8b203500d601185fd006902262fe82fb049901ee3dd82290cee19f43c54011804609bc0084079890a18d476c40759b8a0ab46dc403d828633aa01dcd0b19fa0da46954011802200f40114011804617f401d80730c5e09d410d8f69076e02ec0088015017901ce01185fd043618a418e403b804600ec39f803d00b3086c2fe84630bb900f613b84148077008c121803584360e3a012c03d097603fa011c025007600d4011807300b205a201dc03b0046009401a807389060cf2020c09b108500ee012802300761a242dd86970cb63504116804100e5009601a803b004a01d403c81170d3d01e601d8023006a009403a84dd0d1201dc03c812700f501e601d8023006a009403a84dd00ee1a2403c807b8682189417a86a50cda03c203cc03b004a01d4193812b09be01e403d4075804a00d403a8341004a0224677811f034d022603a8025006a0d0401282870112009403c807500461a242dd803b0d2e196404b832d1caa19bc2a98559000e131c835409780461a2401d802500ea022433386971ed204ec02680350b7609ec1e3867b088608240f181e51f32032a044c0230076009409b85bb0112321c196408980f2009409a813709b201ee6da8e471c6638b46828e4305a600a203cc289004901d6012848300450096012817900b3036c01140418c52014410e83fc804b13740208025004616ec3448072804b0a0c0bc804100461a242dd8073004a010401d821909b2016431785230be20f4a02cc0230d1200ec2dd862309de1fa40e28193072e04c42644025808200ec01280590c5e17c40bc4073845a013425281c480b30164116821d004a008c01d862319b201dc09e8f2f015e13dc2aa828d0f9901660128023006a01647b4828102820f1c05a4059850204f2012c0231ed2010434485bb004a08b4268849d094a0132012c0231ed2199c07b80410d12094c2dd803b0a2618bc2f485f10bf6136434b804d0cb6399c11b8005000e002401c83b70cf60dfc14f802501ea07a42b38cc900620aa462b4025832601640518025055201d2020c03b004618a402886251ed20bfc1168219032900d601183830786008c2dd86891eda3cec05c804d006a010411684670ee6026434781c6808334b46a040358046013405c8f6d0786010401a8073007e3c2c7868f450072329409e40739fd61c62029c5bb0d421272020c035004600ec79d8041078a0f0c02984d909ba01e431785230b020ef4249810308ca01cc15186d280f313742778ef50116085c07f894b053a064a029c3c3004601041e28f3b006a00ec26e851d061e095436983d7054602247f581388083008c79d8035007617c431784ef00820f0c30884bb09660ef47b48f6d1f163f742058053047e3fac1e282bf121624bc4a8895b129a2c2449a4053843208bc004800d06ae3e747978e82808300ec01a85f10c5e145c1e187ba806b) (q (ReplayFast.packedGroup 6 0x441fb898481e3080c23840ef93821ab44e140df8862272a06cc61d14cd035e73883691d91025e1d0873e81030f1404e80970102055c1b080f7004216fc10380ab01c23782040c3c501ae020479d809701ee027401085bf040e0ed406c8435077a02ac06f8de30206013421780b10982281206fcf3b013a054407740d98102025c1da80d71e7602741de81030d5a28145c9842b01b1035e0408f3b01bd020608a83c5010240a404b83bd01ae1b240788421076a040a06bc02101ad020604b809d010204347b4840b01b20f1408940d9836a15a40b880d90e6d044e1de8f8b012e02742b486d5046227da086c3c50102025c1de86c901e20ed41ce40f18d5a190c50240d981b216a2040c021077a020456840df80420ef406b40d982a21c2c3868f2910d20c6204bc0d9077a025c2df801101c23cec07e40d9822a0f142df8097077a00441da8f3b0206008406c809d01561ab4502865d1f3e2e4c19c804d078613046a082b50df9036679d80d78d5a2b6a057c93b128e062449e4097810202bc1de809d01ae3da4220840b0d1210f41e281b50ad203640ab899f140e27b40bb8f1f0786129c27d848f0e1a273c31f863b06e21c9c04b40d9976202344fc40d7815e1a24040843d013a008449f8add078a00844e381750f8205fc282850908fa2ba4573858101b1033e1fc804c815f02041de86c9078a00843568aef013a055c2b485ab143203843a240818b7e02d40264021804242b406b402181ae3ecc01086ad015a16ac0018c250ad214342e187a71e52033c5e5810d0101025e11c82688043025c2c286ad02f6037c056800301ae3ecc4d180f1135a07d41a986e7078e30840578bed174e2cb411c8505174e18c4010831b1d32048c74340d7812e037c05685bf00060f0406b8bba821b055c07a40f1980a04344d140df8b7e02b44e98010819f0f0404b40af8b7a40640d8904a815b0f1404bc0af015a16fc04b80f1041e045c08c80cf01be14340894119815e02b42df8097000603c410785ab122a033c508805d022222cc50f8f290a1a40d208bc0af0b7e025c07881a48227000c01a8b69131102be05680af0ade16fc04b800301e216ac08b80930226429208bc0af015a16fc04b80f1041e3d6404980030d5a14342558c04815f000c07880ae815b16fc04b800301e2083c056897d13f6045c5bd8003176614347db8111178d045e0568003212203c67b680f1022b16fc071411382ce21a43d481078a1a3c72078c0ad012e03c41da80fd02060f0c2d586ad1e6a2c72081c6ad17710406356899a81fb1ab44c340f58802202a078c0ad1eda03be35685bf140a038e00880e18802013204bc0e1012e16fc06b409781c2000c05689fb012e1a243d98bb302222f1c7db8505178a038c2848ef5178503867b6809681bf15bc00187cb09561ea40e58be081af000c040809b8802004204bc097000616fc06b856f015a1ab45e5814f01361f2c25587a9180a21a485680df0156061c7448f590242038c0f686310042387204dc6ad0135037e0018bcb02ce2fb206bc0e1012f037c1da80ad03de1ab404b856f0b56035c07180ef02ce2da443487a91e3a142477a8c0881df035c5f384ab0a123bd45f840d78ade16ac06b816716d221a460687a90a0a3c7206bcbe701ae2fd204bc6ad17822ee404b80e301de3bd45e940ef8b56142455480ee812f1ab45ec85050f961e9c7948097009903be1e18b1c81bf02b40f785bf0d5a286450283f70021035e28284aa815b0efc056409787f2025a056cfc500060ef404080ef01be000c1de80810b5603c406b83f917c22c8c0ba8f35132202b435687c1180a30043448f8081e30cf4001808113a227bc5048a1101c20c8c11c83f907e62962077c0d707f2000c3d780da81bf000c1de808101be115406b83f901b5038600180ae81bf0ef4001808101ae0fe40018f6901b71ab460240d78b7e0042029c2ff00a5018613b8060819b15840b940cb8ae2056a05ec2a10e9902d61fc801080af141c02b40af8d5a2882056c0ad0a122ff204dc5090a0a026c60d4097837216ac0e78fd3012d02b62828b1117fd028e422800311d9026e5888c20813310843264097816606e4444407f82c215d40f9407b89060d0202cc05905c201ac4de40798d3617ca039c14b1fa241da02ec14b1fa20a6a02cc18d00ce0b8202bc0c7036a02c42c380ee80ab164c34e81da80870c8430f8394807f181c68040398a0e3cc201ac9910006249a015c94100062482012caf1000628da011c99d000624aa010c1d50d810046011801100420bbc012811b04e200d41a14025806a0094011801100420bbc69f802b0a9e0d0c05a811f03460f5201ac0230042004401582ef076a4062015c02104de008a012c02300220084012826b05de0cf2012c26b1a820bbc1d482488043008c01280110a9e010c05a8035005600e402e901320320f5401083b9045a3bc401f8119062900fe7ac80bd07cd00e678485ff00ba404c165402b9e12406402e8057023206847a0802b06ba11ac1cd822d16ba3bc2015c5ff0c0200fc01c83ab045e40fc02a81ab0336403c0158d22808700d40118011004a0be4039822d0043044c16f83b902260b7c10d80212006028a01ac023004a00442a78043016a01748098059006a0d541ea403580460094008854f008602d402e901300b2) (ReplayFast.packedGroup 6 0x1943448f0703ee208404b83b9105e07fc3ea80670059025e10e821f036606ec1f68832805b00ec00d813d005a01de1fd804c80cf0c94026403b80ca006c47588a500ce1fac41b8077007621640af8097119a428c1fb81b508423c7c3858f290222260c473409789fe06d478d9075117a102c2268f1f112a1c3c06284a880ef006c4528219003a002c10f8163095a00ec1024067803623ac04b801b11d6087410f81ff0106019c20583e51199019e00d88a5106e0fdc10e801d0016087c403816304a2020a032c01b00ee0194033809790b200ee00d88a5003a002c78381f702c620dc10c800b043e004c0fd81f70fd6201c0a78d4311c20214034803b19ee0d8c67d4067803601dc452806700ca086400e800b043e020c04b873b058e131204bc01b00ee019c04190a302ee20dc45280650c9e1964473848f0ad6350c4704083803620dc452801d0016058c403899f1fa2239a03bc6af003601da033c01b00ce01de4778003108d019e10e821f08160f9400d8067119a108c21488bd10b2061c335907880cf087410f840b07ca000c209883280cb006c0204051843a0864116401b80a2013410e821900160064032801b07ea0044783820308da01da00dc06500a211a4026821d04321d3400d80e3108620cc21c86ad108d019610e821f07ca014402680651dd6087410f83e51ed223742eb80670c5a2244051861d1d61019e10e821f07ca3da402682190436019c77c830b075a1d3407284ef0fce1c7400d850d11ad019e04b821d043e0f9402682190016086c0098339066a1f9c43682211ce2393c1c688b90766200c04180671a15028e10e821f07ca237410d85d70c5a224430e8ed105a23a5204bc21d043e0f94026821904363b247538e8b1cd60b4404b822111220cd4436406580a2013410e8219043e0fd403280a31ace004400dc00b0032006a051c0a300a201341fa8219003a002c1e88e7108de0da400884c51c21028e028804d07ea087410c801d0016087c7538e5706d237f423784c500210196026821d0432002c00c874d00ca030204bc219043e2d8a032c04d00a20fd4078801080a3013410e821b00a201942c68f69012e0ce477c80e50615025e45a821d0bae22343168293084e1b5a032c04d043a019445a9029087222344518317052611a474d83f910590196028869916920402028c7df00ca223439e88a3012e214c0dd80510816110445a86ad11623a143fe873709d6089c454405180ca223439e88a30fbe013410e8219043e014204bc065111a1cf445187df009a087410c821f030201464168d9700a20fe40588e291acd019604b8065114610dc2c64097857a01343ef8329043a0064009885301d6031405680a3012e370c14988a2815b08742c68293084a371a051c7df10a6031400982bd003203ac026821d08da025c44288a2812f102c15e821d0436175c79d88b50c5a18742e4407781821d32032c04d052601463ef804d043a20b46cb83f9016235f201fc37714c5007e15b8e5c80372d240604015886e1712006c829001a014428c8b4e801b006c0aa800d1012000c3fa400d8bb2176c2ea83a500360054006801f1072055478382050ff610b200fc14b08ee000c0a8814f11d20dec45340158fb2000c3f6400d803605540288477001a007c2ea801500ca020c03b882500ce063c43487a9012e1fe482f81651076184401f40978146152c0834077802a00340aa80650106006c2ec85db0baa000c4388067012d019600d815500a216e4006852908f2005403b8065010a1604307811b09fe1454051854b0ade170c3d48869032205bc0ba85670cd620c400188be80ef006c2ec85db0baa01dc00187d1012f0e9400d815500a211dc006801f0ff2417c0b2809711c501de00d815500a211dc006801f00ee083c3fc905f02ca20ec03480978a16144467f407780a201dc2be8f6680ef006c41c86b30145006e0b3801b012e3d7c414401b803611ec29480c900ee39341504077801a0584064800d00ee14a423d8e4d00360304026846f017901de06481551ebe152c006801f08ee3f740b2805103b214a423d8e4d01d201dc27f843f02ce006c06085d90baa05040f8835f0aae15941de823701ce0cd4308867f0c9e388c25680ad01f903260648167001a006c060804d02aa11dc2ec801f1fba056c04e8165040e039c0ac8f0d077a05cc21a816882e701442dc847710fe1a547d5823282d30ed4346807c81cf013400683bd046e19d2064c00d003603040aa80510b7211ec2948b2f05420324346847102b6039a0b3cf3b00a214a400f801b1eda1a240e38f9882c30eec11b4159866a025a0aac8f902aa0f14105815902b7014423b847b15710566006801b018105562ec81f7104d05360ba8ff6828704440404141830e10ec0f8413f858e0d3209ec8a5000620b209cc40107ea0fec5424135854e353c2988d8082670ad41578dfb0a623a7a08ec2af1d3904366ad8d5d05623552081cfab1ca60e62064c2eb05d20322056c0ad136e29ac7ea8a4281fb03f40864101916a1ab445840fd8022040c07e83f70201044e0898a78822f045c51f410d821a0472094c93512463e5c48541218b3e166423a8b40820724c40818998823b24cc04089b0823711e423b84be823329ac2178a32822f1ab451e41158d5a2a3a089c6ad14ed043635689308207)))) (q (q (ReplayFast.packedGroup 6 0x394448e8143120d01e648a8003120d00d603c8699012600ae03c86af029224bc01583af1f8a26244c883c1122a05d449485ad02a206e47d486f51e52033c0e7402b80f21abc044891506ce00d432780790d5e022448a8f87005624a44be8149125e05dc217848f0ad6350c011403580f21abc0448915125225f40a4892f0d2e0ee434689890e0a00d2044c0790d5e25f43f58149125e15f40c6856d015e24a40558089006a062479b89890c9e19ac0c38697001a19fa044c57d1252054c34681c10d2e193c34987990e92194c08689891d12111c5ae83eb068e041c67783b7031a254c0c783790202098463b8088815f06342048079878a1ab403c890712623d7c1138d43124224b4495817101960f0c4914079809a058c6a185b7077a0f147af8149169e089c49780ab00f21a347ba864f015e242448b890f036a15ac44d40af809a1a4c3ca877f015e25fc1e189810b6a2532057c1510ada10043cf8c7d0366333a03cc525078a01342d980af12f6244c4c9893f132a10042b681b502e2267c2468079130502be057890f0e0a0ed448840af809a0fe434c85b1076a02ba0b1c3bd0d5a013404d898482c300c40b08c57054e314a0b0c2af055233220aac2ab189905360aa8e59056e05320adcadb0d5a2b620a5c14b094905663648bbe82ab0dd4157814c827b04f415682af1bdd04f66fe82b71bd1047609e811c829f026409e8d8c829b0dd46bf82ab1ad5052e62982b11899050676082b71cc9004e0ee8013055e0aac6b9413f8e3a18ec6c9413d856a0a9c6bf4139827214042848bd682732f442828bcc826b38d472282ab1c4d01d603a8138803f0e7c00f82af026904e66a38d450556352209ac2ab1ae100fe01f8a6e803f007c6c2413385623962094c29f000e08da090c2b71b6e03e4684411b9a8208b2021c3c3067d00fe001803f124a1acc3308a76807f000c3598a7701ee04642dd80430016000c23083311a4a199c52c8f070106081403285fd0bf60ee41e381ad068600fc654411980061abc53c4043800604640058003008629cc3578a790d12277c692865500cd010e3898003023626dc49286af14f2350c53887af0086298a08dc0030232000c0fb86af1ffa29e208cc6b314ed02b610e80ac821b15b40a64107843e191c01640cb8a02032a02cc0f70202000c02c410183ae0ae207ec0fd021a0ad411240fd821a38dc15b8e2081e7137426c8d8e812b184c04a906c815b34a4056866e81d304e407483f907e229ba01cc0390dc6346c3c287a081e30f2433f40898b7a0222059c0030166308a075c0411e7903a653680031775039e7718c03152d02e60e086b507d6111c7f240a9877e3c32053c1c108962d7204ccebd1b320aa4754408b8b66198c0ba8f730b1d02260c38d2280a300c402882a7054a326a028ccc90556324a01bc037013202a4187804d078a0ef402890ad1fa20ccc05e4051809a0adc15a809d015637ac0e483dd136500de1da830f015201340288d7b01320adc15a874d01120ef4026830f015202643a680b908fe0f1401b8b4901160ccc05590ad0179022e02682b7056a3f446f5809d0392029a01bc3bd009a026415b82b5061e02a40458f83017a42b401b8deb039202746a183bd009a02a43a680b9014f03bc0a98112812f09b453b4089811218d47344051809a026415b830f056a324c64a806101ce0c3c02680a901320adc15a8c9500a2103c05e4051992601343a68051014a029c305809681cf013404c82b7061e0ad40548c930e9a32543dd8611065619e433e83c51eea11d405e9045001e005c0cb4099809a0c3c0548c95094a039c7308099076a00447428b4901d2018474082571a4212f4322808a81d30c3c0088b491d0a0d546a1808a81330ed404c8b4900210266074804d061e02a43a680bd01420a742528291192a004474281bd1f061c5c07f8681129e24d404c895081d3013434690ad00223a143108697013a193c09480b11a86089c13140e7809a0c8c054804d061e1d3400884a5192a0cac0de80b916923a141598c9901ce02c44ae89351216350c0458955076a089c6858571129e0e4424680f281cf0134194892281cb039415a82a719cd039667482af1a2d038637680e11d8e0bcc1548dfd0a623aaa070c133026a1a4200ac68d0029037656c8bdf085e2eda006c00d0241032600683fe818b00340f540c1801a3dda056c00d0bbd028e00680dc812f00347d14083801a257a033c00d1f3901960068f2e808300347c2403b801a1e72016c00d0bb9007631a8d348037046453c4019a10630642808c1e8027397c15b8d868017006400d803b117a22940098219003a002c10f8837004221640bb804100ce239c0b5856902ae019404188ef1ed2102c016848e810720dc0ab802110b205dc21780e109f5019e020801b0032229410c821f0cb204fa032c02110b205dc10c821b043e3f446ef8ddb1bb2239c1b5838d0ad2123a020c01b003220dc009802110b200ec45e88a50b7e0074005821b043e058c02e82090106377c1c68dda8077006c00c88a5002616fc10c801d0016087c1dc883702c6008410484ac805b193c16340198d66004e00d80410016007401681630432087c00d813d0076000c3f983730c9e019434480190bae004c7b4857d13be102c2e38fd1107e1db441084570a2218ba016c03b0006) (q (ReplayFast.packedGroup 6 0x13400c800b0012015200ac03108860abc0aa400b80320134023800b00a2193c020801500ca056c85681b5013a02041e28a03015601e40a8813c80cb011c089404180a2002c00c8041009901460058047003201347ba8113016a0562005c019008e002c026801101360fd401c90ad02623dd43468015005a014411684dd0cf204fa028c0470136045c230814700220fd401c8051154e01941e2833b067202ac04b8a4d01b204f403782210c6217ec6a684cd1f2901961e1833f086a0ed40df40518c9e011c04d9085078a03ba020c0470226196405a8081177d006600c8f6908d200640268feb0e350066344804d00320194004822d017e002c02084dd00a21a8c00880e9018a227431787b5027d01960338019045a1374026815f00c9019e026801900a216ec344822d0ee6113c074800b0082137403385cd0021019e0f18f4e803301ec02680b1015e002c0818127025e137c09a801109062964098833d00ce1ec400c8077027102be058804d0172113c05740b98162082424183c7067902c6004804c815f03a400840a7814e035c70840a7814e37c41b28e6c814f0dbc4f2409988920592034c5e104b2182202bc05700d10126271804881071284115877080b338fc02c82b1056a35ba03ec20b01f901b673182a702650196105871a80c70ef4023405b8d12015201dc3bd077e0d12015c1531bb100367cc8630801315f4057854d001200345a78f07001615f402385b700561a5403280c11d72134401d83c703ee35041a280cb06561c5c1ef805b035a018c2fd83108077011c1028695007608dc0948d1d000e029c150403b808e002c01d80130382032c8498107068100ee2db829d05421c5c00780070142157401d80ca805700240a48043008e1a5c0c1810d000e08dc036861706e600aa036c0090d2e0434003823703063c1c0218047058e00ae08c802314dd00365a78f07001615f4023866b00561a5c1dc867f001a061c3e4402b801202bc5a78f07008e16dc34a851f09a20edc1a28d4101961c5c1dc80139c9a0812004cb4f09ba00240238f07169e04dc1a283b7008e010c015802300123c1c5a7813706820d1415d828904f6004c17a806c8057011c7838b4f001204dc1a2834102621a341db807d0896033a004c02b0d1a08b411b80090d2e02e4023811b1e0e15f42a680ce8057010c0238023045a08d478380e901320aec041845d03ce07ec07f802b126502661db811a808f3c1c0a4810908de011a037cdf31bfe0aac70b4047840202ac5a4804d001616dc04c8d43015e08b4065869506561c5c15e8299078601bc01b8b4f00ca19e426c8ccf1af6011c0e1863d048e33a407980291ae9026610080ab013a39445a4804d1a862d3c26c84dd045a3dd434b82a103060284043837301320ca407f81210d21026601a8986804b05b401282948003034c00080d48117022c04c82b5055e38c204cc7c31c6d022e0ae8d5a8107026408e814e80d31ef43a040578b4a166c2d083e10e2d00e60268039151a0ef453683c3148a0884191830f022a3da47f584691c4100e60268b49124e0ca47838d43044e07f41008a87151228d44dc817100d200e202ac16d00aa1ab40118a9880ab2a5c011c01f0006009432d80230d5a038c5e54023803e009432d80030045009600f800300221a5c026868d07f2036c073402381c62f2200fc1490006007c01181ff01e2009402a8157179601347c3800315a62d3c27f857d01620ca475c8bc50c361b3a02acf870afa000c57a8bc7009a100402b8eb918390096001802303fe03c47c3801f169e13fc0a4857d004a020c57a8c251d72015460e40839f0e16b42b580830d1a1a5c32785350f321c1c0268003016203d40e681b515a5020e2b585ad01161c047a385350c9e020a045c5ad1f0e000c0458ad311662b92045c5ad036a0cbc0e6408380163c1c2be8697033a0f1c0068082804b15f45a78d4300463e1c00181ff01e213fc60d80251d72305402ac0c700aa1b8c1d840238116198400180f10292007c02e80ab1a862d3c27f8023143e030c60b40239e0e08145a780030192306c50d814117fa06240878be9076e008a064cf07040a002c5a7857d000615ac0808a211d72287430d814114220fdc2728f371c2e2824327866b0d2e032433f41418b6e1a340e0804d199e100463e410f8b5a1922080cb4f09fe030e034804d01620ca42c8408b9e0e1984102800301e2052400f805d0156350c5a7857d17962f0c4fd8bc70ae201a42928eb9178a186c246810f0116030c5d983b71d1225945dd804d07f233f202ec00300ba0d3a00fc57d1a862d3c78383bf07822594057804d0a9a000c07880230f360d140588ce88027004c31a801e80f31a4c77d8ab680db05341ba405982823642011c059020201e4011800300da0b82086c68d054100ee173803a81d70874075410796ba0b9c35a40f1806a268a041c00b01820ee407840438cc2020c08390290085041e08384830105041e041866106810226044810718f60dbc64b410786ca0d8c63740cf878e0812057c57d1045020e026857d0cce349404985bb0d123c1c7b48a59169e020c32d8655005a208c2fd80af065604a4065c14b094a0ad415b8c92815f046c11683b7078e08dc002800902c2333c2b381e30315024e696800a8113334c64d836918f901e603c8035123e) (ReplayFast.packedGroup 6 0x4401e802f000200e400e8027004a094c12b822300a6014415e82e505d6042c7478e95011e01640018e90802300bc01e801d0002009403a8015017603e401a803f04a6099412b805101f600ac17882730bee415406680610b0219ac00881d10b8d00fe0178001007a007403a80f9006a0ab401c8eab0bce009c012808319ea04dc7d5403d805e000401c801d004a33bc01e82bd05de010c091805300820ab4015803f1d5501067398e4f007f00a414480fa807b0094677802f003a011c08f8faa805f00e4012802f1a9200f469f82ef0066048c023403d804a00bc6a48039007a00cc6cf812300ae18d46d0403d800200746b48d7704ae012c012802f1a9233bc6be80391b36009c01e8da10bda0b5411e87230d9a008407b812300e212846ce403d80c6015c2f88f450c5d00be01c8d9b0002009401780f700a600f401184a30512367a01ec025005e03dc029849b0512009400e8d69005e03dc0298047057a367c129826f1aee4014392875f00d100be0128035008604dc6ae401d803a01640214005806a011c07c82e91b9d000e25084970091000601c802519d6000c01e8d190432024401f80f7005e344c13590511a823c3467e80051f6a34dc3098041057a0bb41778d2f19e2013c1c08d3900b61b8439580950796341409b80331a6609cc27180a31de60154000405b99fa00e469883cf080d013e68c8d2b079a0a5c39686bb06da3e3c69c4041804a09ac028402f807e000c68c803d19d601040178f7919f90106001803d1f1e0092017c0391a6234e429880f7012200bc01284070ede1ddc36e86db016e341409b811f006634cc678827f13160b4c02780d11e1a1404011807f1a86016a01fc003007a007600680248007009400e800300430a240294003804a33bc678806f05ca344c0278c4118860cb469b85ed05ce34bc15e8ceb011e00e4698802f01ee4224033841f1a6604ec38b84e301d6034437086df0e421ae412080b700060104217803f03f60082033c06700490076012803900660074036c13700d901be6218c41065501b63e78010803b009402382eb003a34da033c1371a0900e626c8042805739f41568d76804b00e426f8011004a00e45a7812d1e0d0096008806700da0094015406d865200d2033c4dd0071017e01185210021016628f8010807300e4021cb4f002100e601c851f003500e601a80ff002200e4050810d00c900e601a80ff00b2019c02f84d1002216dc288822d0116010c01c809f03c203b40028385046d010e01a80590022017c26c822d0a76146c011806d00860a0c43d80e1134d01b601a80590022017c28d802300d60f1c00f40679992041462b4065805a1a5a021c329008501661948d2080870e1c6904033898600cc0114035806a006c0218058806b000c00d8035008624ca031c30105ee08b201fc03f000628e2020caa100060102006c00d09310176006807c80270034009405b801a02ca02cc00d01e1015e006869e80ab003420e4053801a0d12028c00d0679011e006834080830034610403f801a2bca018c00d02bd00ae6a18022804300340108a92804700c4011800300562a7201bc3af001100c63578022805b196c0044023801a2a44011802b8086006a00fc01b001a00ac0168699003d00b6006802b0006010c596402b801a291c02186af149d00967608d2109423afa00dc04d001a0044098805501261a247b48a59022200b434b86250cb603a47d9801b015a014c14f83db1fea04a4065835101120cf401b803f078e017200dc00d0cb600946a08fe7078e082413d808a801b049403180311e76006c031802b067200c41e2804d00160a7c7ba8007002e02640088037001a03bc7e290ad059e044a006c04d0036018c0158339001600c47ba829f002e0f1400380991fea004401b81ef039200342938c4b013a0204236815118b6037c4f9400d80c600ac00d8339009a002c7fa829f014a001c10e80310d1a0cac062800d18ba07e48568080806f3fd401b832b18920adc6384037988e0adc637402b806200dc7e2802a806f33b400d402b805600c4346804d00161bbc59780cb189e3f1a015cf69076a00ac0268031013600441e28041154e28f4540842f215a0f0c64f806d015600dc05387152126015a020c04d0056026c0208031078a1a340778697215a1ab4039864f0bde0272020c02b009a1ab404d8a3e80570ed401580410102044a020d0ad006100ae01883c515b229dc06e8bb714060234856809c8037018c018801b08de0494026802b0196313c3468f75078a19e46bc8d7b199e18ec02c402b8036018c01883b5078a135c0a2820680373c1c0238041024a01340188011086a0a642388e5519de3bbc7cd83bd078a0ed48568051013a02ac00d82b7022600ac07740518062011c21a847100820a6472a8eef19de3e6c1da83c5077a004409290ad02620274055801b022603bc256815306b61a3c6a5401b813a0134200808102b6006c2198a02808f01340208ff5024a0f0c19f80fc8083049400540398d2a169a00dc01b01020372018c1250022010401c804d080200c481483bd02b10106008804d07ea0fe402083bd022501061e1830f205200c614e800b80160ef4012c00b0cb61a5c344803109ba2d3c01240318016196c34b822d00b62d3c28f803a8043000c0108c1e80331a2c34a83888017))) (q (q (ReplayFast.packedGroup 3 0xb400483bf000100460548236800300040068035000a1a5c086801f00d60392006c661003500160028003026e3c1c00d4005803600ec0044003969e006a000c025000200e40018873006604bc0064003804a000400183270015000e0008025000a000c010812b1c91000e01c80030001001601c8025000a00cc0108001004a04ac186400589ba0002001c4dd006500060178001007a00740018db901f200d402c802f000200f400e80031b7203e401a80391ce639d4250805e8007004401e802f000200e40128003006a014c023800501f20a2413782bd1b7a00a46e94003804a01b40018039004a00cc144801e8007) (ReplayFast.packedGroup 2 0x400684b50002002c16282348003000c00080090e82002a004c01b0006003426e84d71046173401885cf0aa6004a001c001000a08b462780cb0006136400a80bd0e2e005c34a801b1a4e00dc004801907823dfa00ac0050002000c008c4d1019600343468e4d00ca0172000c313003600440038d430046)) (q (ReplayFast.packedGroup 1 0x3c0028d430109001600680010012000c150800503523df2002c57b0afe021a001c003000a08b4022800080130004022801b169e000c00280108007) (ReplayFast.packedGroup 0 0x13400d800d0002002400182a1000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24008 : (runProg 6 (evenMask 217) (s24008,get4 s24008 0) p24008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  intro h16 h56 h64 h78 h92 h94 h102 h118 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u117 := (R u126 (R u118 (R u102 Z2768 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2777 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2780 102) 118) 126)
  have u60 := (R u124 Z3052 124)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24008 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4076,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z822,Z4985,Z822,Z822⟩,⟨Z1536,Z5711,Z1536,Z1536⟩,⟨(R u113 Z2617 113),Z7227,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z186,(R Z4328 u86 86),Z186,Z186⟩,⟨(R u92 Z1029 92),(R Z5133 u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R Z1756 u38 38),(R Z6234 u16 16),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z3105,(R Z7503 u94 94),Z3105,Z3105⟩⟩,⟨⟨Z360,Z4676,Z360,Z360⟩,⟨Z1190,(R Z5314 u86 86),Z1190,Z1190⟩,⟨(R u56 Z2055 56),Z6759,(R u56 Z2055 56),(R u56 Z2055 56)⟩,Z3454⟩,⟨⟨(R u107 Z551 107),Z4831,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1342,(R Z5480 u86 86),Z1342,Z1342⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6964,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4122 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z894,Z5020,Z894,Z894⟩,⟨Z1584,Z5773,Z1584,Z1584⟩,⟨Z2807,(R Z7295 u16 16),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z232 65),Z4420,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1093 u86 86) u117 117),(R Z5177 u78 78),(R (R Z1093 u86 86) u117 117),(R (R Z1093 u86 86) u117 117)⟩,⟨Z1850,Z6330,Z1850,Z1850⟩,⟨Z3252,Z7572,Z3252,Z3252⟩⟩,⟨⟨Z388,(R Z4751 u78 78),Z388,Z388⟩,⟨(R u56 Z1211 56),Z5362,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2093,(R Z6820 u94 94),Z2093,Z2093⟩,Z3501⟩,⟨⟨Z602,Z4863,Z602,Z602⟩,⟨(R u92 Z1393 92),Z5544,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2324 109),(R Z7006 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4168 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z962,(R (R Z5073 u78 78) u86 86),Z962,Z962⟩,⟨Z1607,(R Z5994 u94 94),Z1607,Z1607⟩,⟨(R u56 (R Z2863 u54 54) 56),(R (R Z7362 u16 16) u94 94),(R u56 (R Z2863 u54 54) 56),(R u56 (R Z2863 u54 54) 56)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z4488,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1150,(R Z5216 u86 86),Z1150,Z1150⟩,⟨Z1885,Z6426,Z1885,Z1885⟩,⟨Z3327,(R Z7654 u94 94),Z3327,Z3327⟩⟩,⟨⟨Z405,Z4774,Z405,Z405⟩,⟨(R (R Z1251 u86 86) u120 120),(R Z5421 u86 86),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨(R Z2206 u110 110),Z6869,(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3559⟩,⟨⟨(R u109 Z660 109),(R Z4916 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5607,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u64 Z2452 64),Z7092,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4230,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1001,(R (R Z5101 u78 78) u86 86),Z1001,Z1001⟩,⟨Z1625,Z6110,Z1625,Z1625⟩,⟨Z2999,(R Z7425 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z334,Z4554,Z334,Z334⟩,⟨Z1172,Z5253,Z1172,Z1172⟩,⟨(R (R u102 Z1991 102) u110 110),(R Z6592 u94 94),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,Z3385⟩,⟨⟨Z505,(R Z4800 u86 86),Z505,Z505⟩,⟨Z1307,(R Z5447 u86 86),Z1307,Z1307⟩,⟨(R u107 Z2237 107),(R Z6930 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3614⟩,⟨⟨Z752,(R Z4957 u86 86),Z752,Z752⟩,⟨Z1509,Z5653,Z1509,Z1509⟩,⟨(R u49 Z2526 49),(R (R Z7179 u16 16) u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4084,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z826 u78 78),Z4992,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1545 u62 62),Z5724,(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R Z2652 u60 60),Z7235,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z191,(R Z4348 u86 86),Z191,Z191⟩,⟨(R u92 Z1033 92),(R Z5141 u78 78),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R Z1781 u114 114),(R Z6270 u16 16),(R Z1781 u114 114),(R Z1781 u114 114)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7510,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z369,Z4734,Z369,Z369⟩,⟨Z1194,(R Z5318 u86 86),Z1194,Z1194⟩,⟨(R u56 Z2066 56),Z6781,(R u56 Z2066 56),(R u56 Z2066 56)⟩,Z3460⟩,⟨⟨(R u107 Z558 107),Z4839,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1358 u94 94),(R Z5498 u86 86),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2300 45),Z6969,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4132 u78 78) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z907,Z5042,Z907,Z907⟩,⟨Z1588,Z5796,Z1588,Z1588⟩,⟨Z2833,(R Z7305 u16 16),Z2833,Z2833⟩⟩,⟨⟨Z247,Z4442,Z247,Z247⟩,⟨Z1098,(R Z5193 u86 86),Z1098,Z1098⟩,⟨Z1862,Z6354,Z1862,Z1862⟩,⟨(R Z3262 u128 128),(R Z7597 u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z392,(R Z4758 u78 78),Z392,Z392⟩,⟨(R u56 Z1217 56),Z5373,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6826,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3517⟩,⟨⟨(R u92 Z608 92),Z4875,(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u92 Z1440 92),Z5567,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u45 Z2330 45),Z7041,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4188 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z983,(R Z5079 u78 78),Z983,Z983⟩,⟨Z1611,Z6036,Z1611,Z1611⟩,⟨(R u113 Z2934 113),(R (R Z7367 u16 16) u94 94),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z310,Z4510,Z310,Z310⟩,⟨Z1154,Z5229,Z1154,Z1154⟩,⟨Z1889,(R Z6458 u94 94),Z1889,Z1889⟩,⟨Z3352,(R Z7697 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z446 65),(R Z4784 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1255,(R Z5426 u86 86),Z1255,Z1255⟩,⟨(R u43 Z2217 43),(R Z6892 u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3570⟩,⟨⟨Z688,Z4931,Z688,Z688⟩,⟨(R u92 Z1460 92),Z5612,(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R Z2483 u110 110),Z7104,(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3880⟩⟩,⟨⟨⟨Z159,(R Z4254 u86 86),Z159,Z159⟩,⟨(R Z1011 u28 28),(R Z5114 u78 78),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R u92 Z1656 92),(R Z6134 u94 94),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7431,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z346,Z4568,Z346,Z346⟩,⟨Z1177,Z5261,Z1177,Z1177⟩,⟨Z2020,Z6719,Z2020,Z2020⟩,Z3395⟩,⟨⟨Z509,(R Z4807 u86 86),Z509,Z509⟩,⟨Z1315,(R Z5454 u86 86),Z1315,Z1315⟩,⟨(R u43 Z2243 43),(R Z6937 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3618⟩,⟨⟨Z767,(R Z4965 u86 86),Z767,Z767⟩,⟨(R Z1515 u94 94),Z5663,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨Z2575,Z7189,Z2575,Z2575⟩,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4098,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5002,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1575,Z5742,Z1575,Z1575⟩,⟨(R (R Z2677 u114 114) u120 120),(R Z7257 u94 94),(R (R Z2677 u114 114) u120 120),(R (R Z2677 u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4378,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1042,(R Z5148 u78 78),Z1042,Z1042⟩,⟨(R u107 Z1815 107),Z6298,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u109 Z3147 109),(R Z7533 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z379 u16 16),Z4739,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1199,(R Z5326 u86 86),Z1199,Z1199⟩,⟨(R u102 Z2077 102),Z6794,(R u102 Z2077 102),(R u102 Z2077 102)⟩,Z3465⟩,⟨⟨(R Z587 u16 16),Z4849,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1381 u28 28),Z5516,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u45 Z2309 45),Z6976,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4144 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z931 u86 86) u114 114),(R (R Z5058 u78 78) u86 86),(R (R Z931 u86 86) u114 114),(R (R Z931 u86 86) u114 114)⟩,⟨Z1592,Z5838,Z1592,Z1592⟩,⟨(R (R Z2837 u117 117) u120 120),(R Z7320 u16 16),(R (R Z2837 u117 117) u120 120),(R (R Z2837 u117 117) u120 120)⟩⟩,⟨⟨Z261,Z4450,Z261,Z261⟩,⟨Z1106,Z5207,Z1106,Z1106⟩,⟨Z1873,Z6370,Z1873,Z1873⟩,⟨(R u64 Z3274 64),(R Z7602 u94 94),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z396,(R Z4763 u78 78),Z396,Z396⟩,⟨(R u56 Z1221 56),Z5385,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2175,(R Z6849 u94 94),Z2175,Z2175⟩,Z3531⟩,⟨⟨Z613,Z4897,Z613,Z613⟩,⟨(R u92 Z1444 92),Z5587,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7055 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4196 u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z988,(R (R Z5088 u78 78) u86 86),Z988,Z988⟩,⟨Z1615,Z6050,Z1615,Z1615⟩,⟨Z2966,Z7406,Z2966,Z2966⟩⟩,⟨⟨Z323,Z4520,Z323,Z323⟩,⟨Z1159,Z5236,Z1159,Z1159⟩,⟨(R u118 (R u102 Z1972 102) 118),Z6474,(R u118 (R u102 Z1972 102) 118),(R u118 (R u102 Z1972 102) 118)⟩,⟨Z3372,(R Z7773 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z472,Z4788,Z472,Z472⟩,⟨Z1279,(R Z5434 u86 86),Z1279,Z1279⟩,⟨(R u43 Z2225 43),Z6905,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3578⟩,⟨⟨(R Z695 u16 16),Z4942,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1477,Z5620,Z1477,Z1477⟩,⟨(R u49 Z2505 49),(R Z7139 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3886⟩⟩,⟨⟨⟨Z164,Z4276,Z164,Z164⟩,⟨Z1021,(R Z5118 u78 78),Z1021,Z1021⟩,⟨(R (R Z1675 u94 94) u128 128),Z6176,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u107 Z3042 107),(R Z7453 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z350,Z4588,Z350,Z350⟩,⟨Z1181,Z5268,Z1181,Z1181⟩,⟨Z2035,(R Z6739 u94 94),Z2035,Z2035⟩,Z3418⟩,⟨⟨(R u43 Z519 43),Z4815,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1325,(R Z5463 u86 86),Z1325,Z1325⟩,⟨(R u43 Z2251 43),Z6941,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3633⟩,⟨⟨Z775,Z4973,Z775,Z775⟩,⟨Z1521,Z5679,Z1521,Z1521⟩,⟨(R u113 Z2602 113),Z7194,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4102,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5011,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1579,Z5756,Z1579,Z1579⟩,⟨(R u56 Z2792 56),(R Z7263 u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u65 Z225 65),Z4400,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1082,(R Z5156 u78 78),Z1082,Z1082⟩,⟨Z1833,(R Z6313 u94 94),Z1833,Z1833⟩,⟨Z3211,Z7554,Z3211,Z3211⟩⟩,⟨⟨Z384,Z4744,Z384,Z384⟩,⟨Z1207,Z5346,Z1207,Z1207⟩,⟨Z2084,(R Z6809 u94 94),Z2084,Z2084⟩,Z3493⟩,⟨⟨Z593,Z4854,Z593,Z593⟩,⟨(R u92 Z1387 92),Z5531,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u109 Z2320 109),(R Z7001 u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4152 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,(R Z5066 u78 78),Z941,Z941⟩,⟨Z1602,Z5962,Z1602,Z1602⟩,⟨(R u64 (R u56 Z2849 56) 64),(R Z7337 u16 16),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩,⟨⟨(R Z270 u38 38),Z4470,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1117 u54 54),(R Z5211 u86 86),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1880,(R Z6414 u94 94),Z1880,Z1880⟩,⟨Z3322,(R Z7634 u94 94),Z3322,Z3322⟩⟩,⟨⟨Z400,Z4770,Z400,Z400⟩,⟨Z1235,Z5407,Z1235,Z1235⟩,⟨(R Z2202 u110 110),(R Z6854 u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3550⟩,⟨⟨(R u45 Z628 45),(R Z4910 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5597,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7073 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4214,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,(R (R Z5092 u78 78) u86 86),Z993,Z993⟩,⟨Z1619,(R Z6068 u94 94),Z1619,Z1619⟩,⟨(R u126 (R u124 Z2984 124) 126),Z7415,(R u126 (R u124 Z2984 124) 126),(R u126 (R u124 Z2984 124) 126)⟩⟩,⟨⟨Z329,Z4536,Z329,Z329⟩,⟨Z1164,Z5242,Z1164,Z1164⟩,⟨(R u118 (R u102 Z1981 102) 118),(R Z6572 u94 94),(R u118 (R u102 Z1981 102) 118),(R u118 (R u102 Z1981 102) 118)⟩,⟨Z3378,(R Z7784 u94 94),Z3378,Z3378⟩⟩,⟨⟨Z480,Z4793,Z480,Z480⟩,⟨Z1302,(R Z5442 u86 86),Z1302,Z1302⟩,⟨(R u107 Z2232 107),(R Z6919 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3601⟩,⟨⟨(R Z747 u16 16),(R Z4953 u86 86),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1490,Z5637,Z1490,Z1490⟩,⟨(R u113 Z2518 113),(R Z7173 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3980 u78 78)⟩⟩,⟨⟨⟨Z179,(R Z4320 u86 86),Z179,Z179⟩,⟨Z1025,(R Z5126 u78 78),Z1025,Z1025⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6187,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7458 u94 94),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z354,Z4652,Z354,Z354⟩,⟨Z1186,Z5292,Z1186,Z1186⟩,⟨Z2046,Z6752,Z2046,Z2046⟩,Z3436⟩,⟨⟨(R u107 Z542 107),Z4826,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1331 u28 28),(R Z5468 u86 86),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨(R u107 Z2272 107),Z6959,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3645⟩,⟨⟨Z811,Z4980,Z811,Z811⟩,⟨Z1527,Z5697,Z1527,Z1527⟩,⟨(R u113 Z2612 113),Z7204,(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z4062 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4078,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z823,Z4986,Z823,Z823⟩,⟨Z1540,Z5712,Z1540,Z1540⟩,⟨Z2626,(R Z7229 u94 94),Z2626,Z2626⟩⟩,⟨⟨Z188,(R Z4330 u86 86),Z188,Z188⟩,⟨(R u92 Z1030 92),(R Z5137 u78 78),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u102 Z1768 102),(R Z6238 u16 16),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u45 Z3121 45),Z7506,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z363,Z4692,Z363,Z363⟩,⟨Z1191,(R Z5315 u86 86),Z1191,Z1191⟩,⟨Z2056,Z6761,Z2056,Z2056⟩,Z3455⟩,⟨⟨(R u107 Z554 107),Z4832,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u92 Z1347 92),(R Z5488 u86 86),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2277 107),Z6965,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3665⟩⟩,⟨⟨⟨Z35,(R Z4124 u78 78),Z35,Z35⟩,⟨Z896,Z5023,Z896,Z896⟩,⟨Z1585,Z5774,Z1585,Z1585⟩,⟨Z2830,(R Z7296 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z233 65),Z4426,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1094 u117 117),(R Z5178 u78 78),(R Z1094 u117 117),(R Z1094 u117 117)⟩,⟨Z1853,Z6338,Z1853,Z1853⟩,⟨(R Z3258 u128 128),Z7573,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z389,(R Z4752 u78 78),Z389,Z389⟩,⟨(R u56 Z1214 56),Z5363,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R Z2100 u120 120),Z6821,(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z3505⟩,⟨⟨(R u92 Z603 92),Z4867,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u92 Z1394 92),Z5545,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2325 109),(R Z7007 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4170 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z969,(R Z5075 u78 78),Z969,Z969⟩,⟨Z1608,(R Z5996 u94 94),Z1608,Z1608⟩,⟨Z2893,(R (R Z7363 u16 16) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z300,Z4490,Z300,Z300⟩,⟨Z1151,(R Z5217 u86 86),Z1151,Z1151⟩,⟨Z1886,Z6430,Z1886,Z1886⟩,⟨Z3337,(R Z7655 u94 94),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z414 1),Z4778,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1252 u120 120),(R Z5422 u86 86),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u43 Z2212 43),Z6872,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3563⟩,⟨⟨(R u109 Z663 109),(R Z4920 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u124 (R u92 Z1457 92) 124),Z5608,(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R Z2457 u16 16),Z7095,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4232,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,(R Z5102 u78 78),Z1002,Z1002⟩,⟨Z1627,Z6114,Z1627,Z1627⟩,⟨(R u43 Z3018 43),Z7426,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z335,Z4556,Z335,Z335⟩,⟨Z1173,Z5257,Z1173,Z1173⟩,⟨Z2006,(R Z6594 u94 94),Z2006,Z2006⟩,Z3392⟩,⟨⟨(R Z506 u78 78),(R Z4801 u86 86),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1312,(R Z5448 u86 86),Z1312,Z1312⟩,⟨(R u107 Z2239 107),Z6933,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3615⟩,⟨⟨Z753,(R Z4959 u86 86),Z753,Z753⟩,⟨Z1510,Z5657,Z1510,Z1510⟩,⟨(R u49 Z2530 49),(R Z7180 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4088,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z827 u78 78),Z4996,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1572,Z5732,Z1572,Z1572⟩,⟨(R u124 Z2662 124),(R Z7239 u94 94),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z192,(R Z4350 u86 86),Z192,Z192⟩,⟨Z1034,(R Z5142 u78 78),Z1034,Z1034⟩,⟨Z1784,(R Z6274 u16 16),Z1784,Z1784⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7513 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z372,Z4735,Z372,Z372⟩,⟨Z1195,(R Z5320 u86 86),Z1195,Z1195⟩,⟨(R u56 Z2068 56),(R Z6784 u94 94),(R u56 Z2068 56),(R u56 Z2068 56)⟩,Z3462⟩,⟨⟨Z559,Z4843,Z559,Z559⟩,⟨Z1360,(R Z5502 u86 86),Z1360,Z1360⟩,⟨(R u45 Z2301 45),(R Z6973 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3686⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4136 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,Z5046,Z908,Z908⟩,⟨Z1589,Z5802,Z1589,Z1589⟩,⟨(R (R Z2834 u117 117) u120 120),(R Z7308 u16 16),(R (R Z2834 u117 117) u120 120),(R (R Z2834 u117 117) u120 120)⟩⟩,⟨⟨Z249,Z4444,Z249,Z249⟩,⟨Z1100,Z5194,Z1100,Z1100⟩,⟨Z1866,Z6358,Z1866,Z1866⟩,⟨Z3263,(R Z7598 u94 94),Z3263,Z3263⟩⟩,⟨⟨Z393,(R Z4759 u78 78),Z393,Z393⟩,⟨Z1218,Z5377,Z1218,Z1218⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6830 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3521⟩,⟨⟨Z609,Z4888,Z609,Z609⟩,⟨(R u92 Z1441 92),Z5572,(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u45 Z2333 45),(R Z7044 u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4193 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z984,(R Z5081 u78 78),Z984,Z984⟩,⟨Z1612,(R Z6038 u16 16),Z1612,Z1612⟩,⟨(R u113 Z2937 113),(R (R Z7368 u16 16) u94 94),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z317,Z4512,Z317,Z317⟩,⟨Z1155,Z5230,Z1155,Z1155⟩,⟨(R Z1913 u38 38),(R Z6460 u94 94),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨Z3355,(R Z7700 u94 94),Z3355,Z3355⟩⟩,⟨⟨Z459,Z4785,Z459,Z459⟩,⟨Z1266,(R Z5431 u86 86),Z1266,Z1266⟩,⟨(R u43 Z2222 43),(R Z6901 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3572⟩,⟨⟨(R Z692 u16 16),Z4932,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1466,Z5616,Z1466,Z1466⟩,⟨(R (R Z2484 u110 110) u128 128),(R Z7109 u94 94),(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,Z3881⟩⟩,⟨⟨⟨Z160,(R Z4256 u86 86),Z160,Z160⟩,⟨Z1016,(R Z5115 u78 78),Z1016,Z1016⟩,⟨(R u92 Z1657 92),Z6138,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7435 u94 94),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z347,Z4570,Z347,Z347⟩,⟨Z1178,Z5262,Z1178,Z1178⟩,⟨Z2021,(R Z6722 u94 94),Z2021,Z2021⟩,Z3399⟩,⟨⟨(R Z510 u78 78),(R Z4812 u86 86),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1316,(R Z5455 u86 86),Z1316,Z1316⟩,⟨(R u43 Z2244 43),Z6938,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3619⟩,⟨⟨Z772,Z4966,Z772,Z772⟩,⟨(R Z1516 u94 94),Z5666,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2579 49),Z7190,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5003,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1576,Z5746,Z1576,Z1576⟩,⟨(R u49 Z2694 49),(R Z7259 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z201 1),Z4380,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1044,(R Z5150 u78 78),Z1044,Z1044⟩,⟨(R u107 Z1818 107),Z6302,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u109 Z3150 109),(R Z7534 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z380,Z4740,Z380,Z380⟩,⟨Z1200,Z5335,Z1200,Z1200⟩,⟨(R u102 Z2079 102),(R Z6797 u94 94),(R u102 Z2079 102),(R u102 Z2079 102)⟩,Z3467⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4850,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R Z1382 u28 28),Z5520,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2310 45),Z6977,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4146 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z932 u86 86) u114 114),(R Z5060 u78 78),(R (R Z932 u86 86) u114 114),(R (R Z932 u86 86) u114 114)⟩,⟨Z1599,Z5842,Z1599,Z1599⟩,⟨(R Z2839 u117 117),(R (R Z7323 u16 16) u94 94),(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z264,Z4452,Z264,Z264⟩,⟨Z1107,(R Z5208 u86 86),Z1107,Z1107⟩,⟨Z1875,Z6382,Z1875,Z1875⟩,⟨(R u64 (R u56 Z3284 56) 64),(R Z7603 u94 94),(R u64 (R u56 Z3284 56) 64),(R u64 (R u56 Z3284 56) 64)⟩⟩,⟨⟨Z397,(R Z4767 u78 78),Z397,Z397⟩,⟨Z1222,Z5398,Z1222,Z1222⟩,⟨Z2177,(R Z6850 u94 94),Z2177,Z2177⟩,Z3536⟩,⟨⟨Z618,(R Z4905 u78 78),Z618,Z618⟩,⟨(R u92 Z1445 92),Z5588,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7056 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4202,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,(R (R Z5089 u78 78) u86 86),Z989,Z989⟩,⟨Z1616,Z6054,Z1616,Z1616⟩,⟨(R Z2971 u62 62),Z7411,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z324,Z4528,Z324,Z324⟩,⟨Z1160,Z5237,Z1160,Z1160⟩,⟨(R u102 Z1973 102),(R Z6498 u94 94),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z3373,(R Z7776 u94 94),Z3373,Z3373⟩⟩,⟨⟨Z475,Z4789,Z475,Z475⟩,⟨Z1281,(R Z5436 u86 86),Z1281,Z1281⟩,⟨(R u107 Z2226 107),(R Z6908 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3589⟩,⟨⟨(R Z697 u16 16),Z4946,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1487,Z5624,Z1487,Z1487⟩,⟨(R u113 Z2512 113),(R Z7140 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3976⟩⟩,⟨⟨⟨Z172,Z4296,Z172,Z172⟩,⟨Z1022,(R Z5120 u78 78),Z1022,Z1022⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6178,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u107 Z3044 107),(R Z7454 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z351,Z4598,Z351,Z351⟩,⟨Z1182,Z5270,Z1182,Z1182⟩,⟨Z2041,Z6745,Z2041,Z2041⟩,Z3432⟩,⟨⟨(R u43 Z521 43),Z4820,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1326,(R Z5464 u86 86),Z1326,Z1326⟩,⟨(R u107 Z2269 107),Z6943,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3635⟩,⟨⟨Z776,Z4974,Z776,Z776⟩,⟨Z1522,Z5688,Z1522,Z1522⟩,⟨(R u113 Z2603 113),Z7199,(R u113 Z2603 113),(R u113 Z2603 113)⟩,(R Z4050 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4103,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5012,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1580,Z5760,Z1580,Z1580⟩,⟨(R u56 Z2795 56),Z7278,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z226 65),Z4402,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1089 u86 86),(R Z5159 u78 78),(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1837,(R Z6314 u94 94),Z1837,Z1837⟩,⟨(R u64 Z3218 64),(R Z7569 u94 94),(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨Z385,Z4745,Z385,Z385⟩,⟨(R u56 Z1208 56),Z5347,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u102 Z2086 102),Z6810,(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z3495⟩,⟨⟨Z596,Z4858,Z596,Z596⟩,⟨(R u92 Z1388 92),Z5536,(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u109 Z2321 109),(R Z7002 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4156 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z954,(R Z5067 u78 78),Z954,Z954⟩,⟨Z1604,(R Z5966 u16 16),Z1604,Z1604⟩,⟨(R u64 (R u56 Z2857 56) 64),(R (R Z7344 u16 16) u94 94),(R u64 (R u56 Z2857 56) 64),(R u64 (R u56 Z2857 56) 64)⟩⟩,⟨⟨(R Z273 u38 38),Z4472,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R Z1121 u54 54),(R Z5212 u86 86),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1882,(R Z6416 u94 94),Z1882,Z1882⟩,⟨Z3324,Z7637,Z3324,Z3324⟩⟩,⟨⟨Z401,Z4771,Z401,Z401⟩,⟨Z1244,Z5411,Z1244,Z1244⟩,⟨(R Z2203 u110 110),Z6857,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z3553⟩,⟨⟨(R u45 Z634 45),(R Z4911 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u92 Z1450 92),Z5598,(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7083,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4216,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z995,(R (R Z5095 u78 78) u86 86),Z995,Z995⟩,⟨Z1620,Z6070,Z1620,Z1620⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7417,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z331,Z4549,Z331,Z331⟩,⟨Z1166,Z5246,Z1166,Z1166⟩,⟨(R u102 Z1982 102),(R Z6578 u94 94),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z3380,(R Z7788 u94 94),Z3380,Z3380⟩⟩,⟨⟨Z483,Z4794,Z483,Z483⟩,⟨Z1304,(R Z5443 u86 86),Z1304,Z1304⟩,⟨(R u107 Z2233 107),(R Z6920 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3602⟩,⟨⟨(R Z748 u16 16),(R Z4954 u86 86),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1503,Z5638,Z1503,Z1503⟩,⟨(R u113 Z2520 113),(R Z7174 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3982⟩⟩,⟨⟨⟨Z183,(R Z4322 u86 86),Z183,Z183⟩,⟨(R u92 Z1026 92),(R Z5127 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6190,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R Z7459 u94 94),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z356,Z4656,Z356,Z356⟩,⟨Z1187,Z5298,Z1187,Z1187⟩,⟨Z2047,Z6753,Z2047,Z2047⟩,Z3439⟩,⟨⟨(R u107 Z545 107),Z4827,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1333 u28 28),(R Z5472 u86 86),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2273 107),Z6960,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3652⟩,⟨⟨Z812,Z4981,Z812,Z812⟩,⟨Z1530,Z5701,Z1530,Z1530⟩,⟨(R u113 Z2613 113),Z7215,(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4064 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4080,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z824 u78 78),Z4990,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1541 u62 62),Z5716,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨Z2628,Z7230,Z2628,Z2628⟩⟩,⟨⟨Z189,(R Z4344 u86 86),Z189,Z189⟩,⟨Z1031,(R Z5138 u78 78),Z1031,Z1031⟩,⟨Z1772,(R Z6242 u16 16),Z1772,Z1772⟩,⟨(R u45 Z3124 45),Z7507,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z365,Z4708,Z365,Z365⟩,⟨Z1192,(R Z5316 u86 86),Z1192,Z1192⟩,⟨(R u56 Z2057 56),(R (R Z6770 u16 16) u94 94),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3456⟩,⟨⟨(R u107 Z556 107),Z4833,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1348 92),(R Z5493 u86 86),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6966,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,Z3680⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4128 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z904,Z5036,Z904,Z904⟩,⟨Z1586,Z5778,Z1586,Z1586⟩,⟨Z2831,(R (R Z7298 u16 16) u94 94),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z237 65),Z4430,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1096,(R Z5182 u78 78),Z1096,Z1096⟩,⟨Z1856,Z6340,Z1856,Z1856⟩,⟨(R Z3260 u128 128),Z7576,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z390,(R Z4755 u78 78),Z390,Z390⟩,⟨Z1215,Z5368,Z1215,Z1215⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6823,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3506⟩,⟨⟨(R u92 Z605 92),Z4869,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1403,Z5546,Z1403,Z1403⟩,⟨(R u109 Z2327 109),(R Z7037 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4172 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,(R Z5077 u78 78),Z980,Z980⟩,⟨Z1609,Z6010,Z1609,Z1609⟩,⟨(R u49 Z2902 49),(R (R Z7364 u16 16) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z308,Z4494,Z308,Z308⟩,⟨Z1152,(R Z5221 u86 86),Z1152,Z1152⟩,⟨Z1887,Z6442,Z1887,Z1887⟩,⟨Z3339,(R Z7657 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z434 65),Z4779,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z5424 u86 86),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u43 Z2213 43),Z6886,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3564⟩,⟨⟨(R u109 Z664 109),(R Z4922 u86 86),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u124 (R u92 Z1458 92) 124),Z5610,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨Z2479,(R Z7098 u94 94),Z2479,Z2479⟩,Z3868⟩⟩,⟨⟨⟨Z141,Z4236,Z141,Z141⟩,⟨Z1005,(R Z5109 u78 78),Z1005,Z1005⟩,⟨(R u64 Z1640 64),Z6118,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7428,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z336,Z4564,Z336,Z336⟩,⟨Z1175,Z5258,Z1175,Z1175⟩,⟨Z2015,Z6610,Z2015,Z2015⟩,Z3393⟩,⟨⟨(R Z507 u78 78),(R Z4802 u86 86),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1313,(R Z5449 u86 86),Z1313,Z1313⟩,⟨(R u107 Z2240 107),Z6934,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3616⟩,⟨⟨Z756,(R Z4960 u86 86),Z756,Z756⟩,⟨(R Z1513 u94 94),Z5658,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2531 49),(R Z7183 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4096,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z828,Z4997,Z828,Z828⟩,⟨Z1573,Z5737,Z1573,Z1573⟩,⟨(R u124 Z2663 124),Z7240,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z193,Z4370,Z193,Z193⟩,⟨(R u92 Z1035 92),(R Z5143 u78 78),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u43 Z1789 43),(R Z6282 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7531 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z377 u16 16),Z4737,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1196,(R Z5321 u86 86),Z1196,Z1196⟩,⟨(R u56 Z2069 56),Z6786,(R u56 Z2069 56),(R u56 Z2069 56)⟩,Z3463⟩,⟨⟨Z565,Z4844,Z565,Z565⟩,⟨Z1371,Z5509,Z1371,Z1371⟩,⟨(R u45 Z2306 45),Z6974,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4138 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z923,Z5050,Z923,Z923⟩,⟨Z1590,Z5806,Z1590,Z1590⟩,⟨(R (R Z2835 u117 117) u120 120),(R (R Z7311 u16 16) u94 94),(R (R Z2835 u117 117) u120 120),(R (R Z2835 u117 117) u120 120)⟩⟩,⟨⟨Z255,Z4446,Z255,Z255⟩,⟨Z1101,Z5195,Z1101,Z1101⟩,⟨Z1869,(R Z6366 u94 94),Z1869,Z1869⟩,⟨(R u64 (R u56 Z3272 56) 64),(R Z7599 u94 94),(R u64 (R u56 Z3272 56) 64),(R u64 (R u56 Z3272 56) 64)⟩⟩,⟨⟨Z394,(R Z4761 u78 78),Z394,Z394⟩,⟨(R u56 Z1219 56),Z5381,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6833,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3522⟩,⟨⟨(R u92 Z610 92),Z4889,(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R u92 Z1442 92),Z5576,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2336 45),Z7045,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3773⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4194 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z985,(R Z5083 u78 78),Z985,Z985⟩,⟨Z1613,Z6042,Z1613,Z1613⟩,⟨Z2942,Z7399,Z2942,Z2942⟩⟩,⟨⟨Z319,Z4514,Z319,Z319⟩,⟨Z1157,Z5234,Z1157,Z1157⟩,⟨(R u109 (R u102 Z1918 102) 109),Z6464,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨Z3357,(R Z7703 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z466,Z4786,Z466,Z466⟩,⟨Z1267,(R Z5432 u86 86),Z1267,Z1267⟩,⟨(R u43 Z2223 43),Z6902,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3574⟩,⟨⟨(R Z693 u16 16),(R Z4937 u86 86),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1467,Z5618,Z1467,Z1467⟩,⟨(R (R Z2485 u110 110) u128 128),Z7115,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3882⟩⟩,⟨⟨⟨Z161,Z4270,Z161,Z161⟩,⟨(R u92 Z1017 92),(R Z5116 u78 78),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1659,Z6150,Z1659,Z1659⟩,⟨(R u107 Z3037 107),Z7436,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z348,Z4572,Z348,Z348⟩,⟨Z1179,Z5263,Z1179,Z1179⟩,⟨Z2028,Z6724,Z2028,Z2028⟩,Z3412⟩,⟨⟨(R Z511 u78 78),Z4813,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1317,(R Z5458 u86 86),Z1317,Z1317⟩,⟨(R u43 Z2246 43),Z6939,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3620⟩,⟨⟨Z773,Z4968,Z773,Z773⟩,⟨(R Z1517 u94 94),Z5671,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2588 49),Z7191,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4100,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5006,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1577,Z5754,Z1577,Z1577⟩,⟨Z2787,(R Z7260 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u1 Z206 1),Z4382,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1065,(R Z5151 u78 78),Z1065,Z1065⟩,⟨(R u107 Z1827 107),Z6304,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u126 (R u118 Z3189 118) 126),(R Z7536 u94 94),(R u126 (R u118 Z3189 118) 126),(R u126 (R u118 Z3189 118) 126)⟩⟩,⟨⟨Z381,Z4741,Z381,Z381⟩,⟨Z1203,Z5339,Z1203,Z1203⟩,⟨Z2080,Z6801,Z2080,Z2080⟩,Z3488⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4852,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R Z1383 u28 28),Z5526,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2311 45),Z6980,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4148 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z933 u114 114),(R Z5062 u78 78),(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1600,Z5846,Z1600,Z1600⟩,⟨(R u64 (R u56 Z2845 56) 64),(R Z7326 u16 16),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩,⟨⟨Z268,Z4466,Z268,Z268⟩,⟨Z1109,(R Z5209 u86 86),Z1109,Z1109⟩,⟨Z1877,Z6402,Z1877,Z1877⟩,⟨Z3317,Z7609,Z3317,Z3317⟩⟩,⟨⟨Z398,Z4768,Z398,Z398⟩,⟨Z1232,Z5402,Z1232,Z1232⟩,⟨Z2178,(R Z6851 u94 94),Z2178,Z2178⟩,Z3540⟩,⟨⟨(R u45 Z622 45),(R (R Z4906 u78 78) u86 86),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u124 (R u92 Z1446 92) 124),Z5592,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7059 u16 16) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4210,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,(R (R Z5090 u78 78) u86 86),Z990,Z990⟩,⟨Z1617,Z6056,Z1617,Z1617⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7412,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z325,Z4532,Z325,Z325⟩,⟨Z1161,Z5240,Z1161,Z1161⟩,⟨(R u118 (R u102 Z1975 102) 118),Z6514,(R u118 (R u102 Z1975 102) 118),(R u118 (R u102 Z1975 102) 118)⟩,⟨Z3375,(R Z7777 u94 94),Z3375,Z3375⟩⟩,⟨⟨Z477,Z4790,Z477,Z477⟩,⟨Z1293,(R Z5437 u86 86),Z1293,Z1293⟩,⟨(R u107 Z2228 107),(R Z6917 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3591⟩,⟨⟨Z724,Z4947,Z724,Z724⟩,⟨Z1488,Z5632,Z1488,Z1488⟩,⟨(R u113 Z2513 113),(R Z7142 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨Z177,Z4310,Z177,Z177⟩,⟨(R u92 Z1023 92),(R Z5121 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6182,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u107 Z3045 107),(R Z7455 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z352,Z4600,Z352,Z352⟩,⟨Z1183,Z5271,Z1183,Z1183⟩,⟨Z2043,(R Z6748 u16 16),Z2043,Z2043⟩,Z3433⟩,⟨⟨(R u43 Z522 43),Z4821,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1327,(R Z5466 u86 86),Z1327,Z1327⟩,⟨(R u107 Z2270 107),Z6947,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3637⟩,⟨⟨Z808,Z4978,Z808,Z808⟩,⟨Z1524,Z5692,Z1524,Z1524⟩,⟨(R u113 Z2604 113),Z7200,(R u113 Z2604 113),(R u113 Z2604 113)⟩,(R Z4052 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4104,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5014,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1582,Z5768,Z1582,Z1582⟩,⟨(R u56 Z2796 56),Z7280,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4404,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1090 u86 86) u117 117),(R Z5164 u78 78),(R (R Z1090 u86 86) u117 117),(R (R Z1090 u86 86) u117 117)⟩,⟨Z1841,(R Z6316 u94 94),Z1841,Z1841⟩,⟨(R u64 Z3220 64),Z7570,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z386,Z4746,Z386,Z386⟩,⟨Z1209,Z5351,Z1209,Z1209⟩,⟨(R u102 Z2088 102),Z6812,(R u102 Z2088 102),(R u102 Z2088 102)⟩,Z3498⟩,⟨⟨(R u92 Z597 92),Z4859,(R u92 Z597 92),(R u92 Z597 92)⟩,⟨(R u92 Z1391 92),Z5537,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u109 Z2322 109),(R Z7003 u94 94),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4164 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z959,(R Z5068 u78 78),Z959,Z959⟩,⟨Z1605,Z5970,Z1605,Z1605⟩,⟨(R u64 (R u56 Z2858 56) 64),(R Z7345 u16 16),(R u64 (R u56 Z2858 56) 64),(R u64 (R u56 Z2858 56) 64)⟩⟩,⟨⟨(R u102 Z277 102),Z4474,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1148,(R Z5213 u86 86),Z1148,Z1148⟩,⟨Z1883,Z6418,Z1883,Z1883⟩,⟨Z3325,(R Z7652 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z402,Z4772,Z402,Z402⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z5418 u86 86),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R Z2204 u110 110),Z6860,(R Z2204 u110 110),(R Z2204 u110 110)⟩,Z3555⟩,⟨⟨(R u109 Z657 109),(R Z4912 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u124 (R u92 Z1452 92) 124),Z5602,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7086 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4220,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z996,(R (R Z5096 u78 78) u86 86),Z996,Z996⟩,⟨Z1621,Z6092,Z1621,Z1621⟩,⟨(R u124 Z2988 124),Z7418,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z332,Z4550,Z332,Z332⟩,⟨Z1167,Z5247,Z1167,Z1167⟩,⟨(R u118 (R u102 Z1985 102) 118),(R Z6580 u94 94),(R u118 (R u102 Z1985 102) 118),(R u118 (R u102 Z1985 102) 118)⟩,Z3382⟩,⟨⟨Z484,Z4798,Z484,Z484⟩,⟨Z1305,(R Z5444 u86 86),Z1305,Z1305⟩,⟨(R u107 Z2234 107),(R (R Z6923 u16 16) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3603⟩,⟨⟨(R Z749 u16 16),(R Z4955 u86 86),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1506,Z5642,Z1506,Z1506⟩,⟨(R (R (R u113 Z2521 113) u114 114) u117 117),(R Z7176 u16 16),(R (R (R u113 Z2521 113) u114 114) u117 117),(R (R (R u113 Z2521 113) u114 114) u117 117)⟩,Z3984⟩⟩,⟨⟨⟨Z184,(R Z4324 u86 86),Z184,Z184⟩,⟨Z1027,(R Z5128 u78 78),Z1027,Z1027⟩,⟨Z1731,(R Z6198 u94 94),Z1731,Z1731⟩,⟨(R u124 (R u92 Z3098 92) 124),(R Z7492 u94 94),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z357,Z4672,Z357,Z357⟩,⟨Z1188,Z5302,Z1188,Z1188⟩,⟨Z2048,(R Z6755 u94 94),Z2048,Z2048⟩,Z3451⟩,⟨⟨(R u107 Z547 107),Z4828,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1335 92),(R Z5475 u86 86),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6962 u94 94),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,Z3654⟩,⟨⟨Z813,Z4982,Z813,Z813⟩,⟨Z1531,Z5708,Z1531,Z1531⟩,⟨(R u113 Z2614 113),(R Z7218 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4082,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z825 u78 78),Z4991,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1544 u62 62),Z5719,(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨(R u56 Z2647 56),Z7232,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z190,(R Z4346 u86 86),Z190,Z190⟩,⟨(R u92 Z1032 92),(R Z5139 u78 78),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u102 Z1775 102),(R (R Z6258 u16 16) u94 94),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u45 Z3125 45),Z7509,(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z366,(R Z4733 u78 78),Z366,Z366⟩,⟨Z1193,(R Z5317 u86 86),Z1193,Z1193⟩,⟨(R u56 Z2059 56),Z6779,(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3458⟩,⟨⟨(R u107 Z557 107),Z4837,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1353,(R Z5494 u86 86),Z1353,Z1353⟩,⟨(R u45 Z2299 45),Z6968,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3683⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4130 u78 78) u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z906,Z5037,Z906,Z906⟩,⟨Z1587,Z5782,Z1587,Z1587⟩,⟨Z2832,(R Z7301 u16 16),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z239 65),Z4432,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1097,(R Z5186 u78 78),Z1097,Z1097⟩,⟨Z1859,Z6350,Z1859,Z1859⟩,⟨(R Z3261 u128 128),(R Z7579 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z391,(R Z4757 u78 78),Z391,Z391⟩,⟨(R u56 Z1216 56),Z5372,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6824,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3510⟩,⟨⟨Z606,Z4870,Z606,Z606⟩,⟨Z1412,Z5550,Z1412,Z1412⟩,⟨(R (R u109 Z2328 109) u110 110),Z7040,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3759⟩⟩,⟨⟨⟨Z87,(R Z4186 u78 78),Z87,Z87⟩,⟨Z981,(R Z5078 u78 78),Z981,Z981⟩,⟨Z1610,Z6034,Z1610,Z1610⟩,⟨(R u113 Z2928 113),(R (R Z7365 u16 16) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z309,Z4496,Z309,Z309⟩,⟨Z1153,Z5222,Z1153,Z1153⟩,⟨Z1888,Z6450,Z1888,Z1888⟩,⟨Z3351,(R Z7658 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z440 65),Z4783,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,(R Z5425 u86 86),Z1254,Z1254⟩,⟨(R u43 Z2214 43),Z6888,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3569⟩,⟨⟨(R Z665 u78 78),Z4926,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u124 (R u92 Z1459 92) 124),Z5611,(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R (R Z2482 u110 110) u128 128),Z7099,(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,Z3875⟩⟩,⟨⟨⟨Z158,Z4252,Z158,Z158⟩,⟨Z1008,(R Z5110 u78 78),Z1008,Z1008⟩,⟨(R (R Z1646 u16 16) u28 28),Z6126,(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7429,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z345,Z4566,Z345,Z345⟩,⟨Z1176,Z5259,Z1176,Z1176⟩,⟨Z2018,Z6718,Z2018,Z2018⟩,Z3394⟩,⟨⟨(R Z508 u78 78),(R Z4803 u86 86),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1314,(R Z5453 u86 86),Z1314,Z1314⟩,⟨(R u107 Z2241 107),Z6935,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3617⟩,⟨⟨Z758,(R Z4961 u86 86),Z758,Z758⟩,⟨(R Z1514 u94 94),Z5662,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2532 49),(R Z7185 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4097,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z829 u78 78),Z5001,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1574,Z5738,Z1574,Z1574⟩,⟨(R u124 Z2674 124),Z7246,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4372,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1038,(R Z5147 u78 78),Z1038,Z1038⟩,⟨Z1807,Z6294,Z1807,Z1807⟩,⟨(R u109 Z3143 109),(R Z7532 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z378 u16 16),Z4738,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1197,(R Z5322 u86 86),Z1197,Z1197⟩,⟨(R u102 Z2076 102),Z6788,(R u102 Z2076 102),(R u102 Z2076 102)⟩,Z3464⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4848,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1378,Z5515,Z1378,Z1378⟩,⟨(R u45 Z2308 45),Z6975,(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4142 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z930 u86 86),(R Z5057 u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1591,Z5810,Z1591,Z1591⟩,⟨(R (R Z2836 u117 117) u120 120),(R Z7312 u16 16),(R (R Z2836 u117 117) u120 120),(R (R Z2836 u117 117) u120 120)⟩⟩,⟨⟨Z258,Z4448,Z258,Z258⟩,⟨Z1103,Z5203,Z1103,Z1103⟩,⟨Z1870,(R Z6368 u94 94),Z1870,Z1870⟩,⟨(R u64 (R u56 Z3273 56) 64),(R Z7600 u94 94),(R u64 (R u56 Z3273 56) 64),(R u64 (R u56 Z3273 56) 64)⟩⟩,⟨⟨Z395,(R Z4762 u78 78),Z395,Z395⟩,⟨(R u56 Z1220 56),Z5384,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2155,(R Z6848 u94 94),Z2155,Z2155⟩,Z3528⟩,⟨⟨(R u92 Z611 92),Z4893,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5580,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7050,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4195 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z986,(R Z5087 u78 78),Z986,Z986⟩,⟨Z1614,Z6044,Z1614,Z1614⟩,⟨Z2946,(R Z7402 u94 94),Z2946,Z2946⟩⟩,⟨⟨Z320,Z4516,Z320,Z320⟩,⟨Z1158,Z5235,Z1158,Z1158⟩,⟨(R u109 (R u102 Z1925 102) 109),Z6470,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z3359,(R Z7770 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z471,Z4787,Z471,Z471⟩,⟨Z1278,(R Z5433 u86 86),Z1278,Z1278⟩,⟨(R u43 Z2224 43),Z6904,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3575⟩,⟨⟨(R Z694 u16 16),Z4941,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1471,Z5619,Z1471,Z1471⟩,⟨(R Z2486 u128 128),(R Z7138 u94 94),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3885⟩⟩,⟨⟨⟨Z162,Z4272,Z162,Z162⟩,⟨(R u92 Z1020 92),(R Z5117 u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨(R u92 Z1668 92),Z6174,(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u107 Z3041 107),Z7442,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z349,Z4586,Z349,Z349⟩,⟨Z1180,Z5267,Z1180,Z1180⟩,⟨Z2032,Z6725,Z2032,Z2032⟩,Z3417⟩,⟨⟨Z512,Z4814,Z512,Z512⟩,⟨Z1324,(R Z5459 u86 86),Z1324,Z1324⟩,⟨(R u43 Z2249 43),Z6940,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3632⟩,⟨⟨Z774,Z4969,Z774,Z774⟩,⟨Z1520,Z5675,Z1520,Z1520⟩,⟨(R u49 Z2591 49),(R Z7193 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4101,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5007,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1578,Z5755,Z1578,Z1578⟩,⟨(R u56 Z2789 56),(R Z7262 u94 94),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z221 65),Z4384,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1068,(R Z5152 u78 78),Z1068,Z1068⟩,⟨(R u107 Z1828 107),Z6306,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),Z7552,(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3207 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z382,Z4742,Z382,Z382⟩,⟨(R u56 Z1205 56),Z5343,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2082,Z6806,Z2082,Z2082⟩,Z3491⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4853,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1385 u28 28),Z5527,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u45 Z2312 45),(R Z6983 u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4150 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z934 u86 86) u114 114),(R Z5064 u78 78),(R (R Z934 u86 86) u114 114),(R (R Z934 u86 86) u114 114)⟩,⟨Z1601,Z5856,Z1601,Z1601⟩,⟨(R u64 (R u56 Z2848 56) 64),(R (R Z7334 u16 16) u94 94),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩,⟨⟨(R Z269 u38 38),Z4468,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1112,(R Z5210 u86 86),Z1112,Z1112⟩,⟨Z1879,Z6406,Z1879,Z1879⟩,⟨Z3318,Z7625,Z3318,Z3318⟩⟩,⟨⟨Z399,(R Z4769 u86 86),Z399,Z399⟩,⟨Z1233,Z5403,Z1233,Z1233⟩,⟨Z2201,(R Z6853 u94 94),Z2201,Z2201⟩,Z3542⟩,⟨⟨(R u45 Z625 45),(R Z4908 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u124 (R u92 Z1448 92) 124),Z5593,(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7070,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4212,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R (R Z5091 u78 78) u86 86),Z992,Z992⟩,⟨Z1618,(R Z6066 u94 94),Z1618,Z1618⟩,⟨(R u126 Z2978 126),(R Z7414 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z328,Z4534,Z328,Z328⟩,⟨Z1163,Z5241,Z1163,Z1163⟩,⟨(R u118 (R u102 Z1979 102) 118),(R Z6570 u94 94),(R u118 (R u102 Z1979 102) 118),(R u118 (R u102 Z1979 102) 118)⟩,⟨Z3376,(R Z7782 u94 94),Z3376,Z3376⟩⟩,⟨⟨Z478,Z4792,Z478,Z478⟩,⟨Z1301,(R Z5438 u86 86),Z1301,Z1301⟩,⟨(R u107 Z2230 107),(R Z6918 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3595⟩,⟨⟨(R Z746 u16 16),(R Z4952 u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1489,Z5633,Z1489,Z1489⟩,⟨(R u113 Z2514 113),Z7149,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3979 u78 78)⟩⟩,⟨⟨⟨Z178,(R Z4318 u86 86),Z178,Z178⟩,⟨(R u92 Z1024 92),(R Z5122 u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6186,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R Z7456 u94 94),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z353,Z4620,Z353,Z353⟩,⟨Z1184,Z5279,Z1184,Z1184⟩,⟨Z2044,Z6749,Z2044,Z2044⟩,Z3434⟩,⟨⟨(R u43 Z531 43),Z4825,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1330 u28 28),(R Z5467 u86 86),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z6950 u94 94),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,Z3641⟩,⟨⟨Z810,Z4979,Z810,Z810⟩,⟨Z1525,Z5693,Z1525,Z1525⟩,⟨(R u113 Z2605 113),Z7203,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4120,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5015,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1583,Z5769,Z1583,Z1583⟩,⟨(R u56 Z2797 56),(R Z7294 u16 16),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R u65 Z231 65),Z4418,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1091 u86 86) u117 117),(R Z5172 u78 78),(R (R Z1091 u86 86) u117 117),(R (R Z1091 u86 86) u117 117)⟩,⟨Z1849,Z6320,Z1849,Z1849⟩,⟨Z3237,Z7571,Z3237,Z3237⟩⟩,⟨⟨Z387,Z4750,Z387,Z387⟩,⟨(R u56 Z1210 56),Z5358,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u102 Z2090 102),Z6815,(R u102 Z2090 102),(R u102 Z2090 102)⟩,Z3500⟩,⟨⟨(R u92 Z599 92),Z4862,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1392 92),Z5541,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u109 Z2323 109),(R Z7004 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3724⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4166 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z960,(R Z5072 u78 78),Z960,Z960⟩,⟨Z1606,Z5978,Z1606,Z1606⟩,⟨(R u64 (R u56 Z2860 56) 64),(R Z7351 u16 16),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩,⟨⟨(R u102 Z286 102),Z4476,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1149,(R Z5215 u86 86),Z1149,Z1149⟩,⟨Z1884,Z6422,Z1884,Z1884⟩,⟨Z3326,(R Z7653 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z404,Z4773,Z404,Z404⟩,⟨(R (R Z1250 u86 86) u120 120),(R Z5419 u86 86),(R (R Z1250 u86 86) u120 120),(R (R Z1250 u86 86) u120 120)⟩,⟨Z2205,Z6863,Z2205,Z2205⟩,Z3557⟩,⟨⟨(R u109 Z659 109),(R Z4915 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u124 (R u92 Z1454 92) 124),Z5603,(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨Z2435,Z7087,Z2435,Z2435⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4228,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,(R (R Z5097 u78 78) u86 86),Z999,Z999⟩,⟨Z1623,Z6102,Z1623,Z1623⟩,⟨(R u126 Z2991 126),Z7420,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z333,Z4552,Z333,Z333⟩,⟨Z1170,Z5252,Z1170,Z1170⟩,⟨(R u118 (R u102 Z1988 102) 118),(R Z6582 u94 94),(R u118 (R u102 Z1988 102) 118),(R u118 (R u102 Z1988 102) 118)⟩,Z3384⟩,⟨⟨Z501,(R Z4799 u86 86),Z501,Z501⟩,⟨Z1306,(R Z5445 u86 86),Z1306,Z1306⟩,⟨(R u107 Z2235 107),(R Z6925 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3613⟩,⟨⟨Z750,(R Z4956 u86 86),Z750,Z750⟩,⟨Z1507,Z5646,Z1507,Z1507⟩,⟨(R u49 Z2525 49),(R Z7177 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3998⟩⟩,⟨⟨⟨Z185,(R Z4326 u86 86),Z185,Z185⟩,⟨Z1028,(R Z5132 u78 78),Z1028,Z1028⟩,⟨(R Z1754 u38 38),Z6202,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R (R u124 Z3099 124) u128 128),Z7501,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z359,Z4674,Z359,Z359⟩,⟨Z1189,Z5306,Z1189,Z1189⟩,⟨Z2049,Z6758,Z2049,Z2049⟩,Z3452⟩,⟨⟨(R u107 Z548 107),Z4829,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1337 92),(R Z5476 u86 86),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2275 107),Z6963,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3656⟩,⟨⟨Z821,Z4984,Z821,Z821⟩,⟨Z1533,Z5710,Z1533,Z1533⟩,⟨(R u113 Z2616 113),Z7224,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z4072⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24008 ok24008)
