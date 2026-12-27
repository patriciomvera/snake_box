import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s34676 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1024065) (lf 855785088431390776) (lf 57349)) (node (lf 10773348923200854310916) (lf 109962102440008) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292319) (lf 1144037459111051360) (lf 12819292319) (lf 12819292319)) (node (lf 15101305037) (lf 8707628889501600137224) (lf 15101305037) (lf 15101305037))) (node (node (lf 9740205143287027277828) (lf 3244331) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 59926403964965) (lf 1134986279256981520) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729796874249) (lf 1044957719029415956) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906676933) (lf 87970862825492) (lf 15906676933) (lf 15906676933))) (node (node (lf 1225023082331250702) (lf 3424599) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 11289668611578869858322) (lf 9371873817837565493278) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1712209) (lf 1062972118746890278) (lf 1712209) (lf 1712209)) (node (lf 1135037413930401964) (lf 127554087092284) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 101715631349897) (lf 107212048302096) (lf 101715631349897) (lf 101715631349897)) (node (lf 1515673) (lf 7600959380553625829434) (lf 1515673) (lf 1515673)) (node (lf 974919) (lf 129749620514876) (lf 974919) (lf 974919)) (node (lf 16577880247) (lf 1071947978161750054) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1335431) (lf 3293443) (lf 1044942872669356092) (lf 1335431)) (node (lf 1892519) (lf 138551552344176) (lf 1892519) (lf 1892519)) (node (lf 11806208975238779568176) (lf 950360685572194312) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 2089183) (lf 1044909887320457224) (lf 2089183) (lf 2089183))) (node (node (lf 1171595) (lf 3424567) (lf 1171595) (lf 1171595)) (node (lf 15906218149) (lf 7379562404179991855128) (lf 15906218149) (lf 15906218149)) (node (lf 7969930299079227113608) (lf 116011631378500) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257863) (lf 1044916484390223892) (lf 15638257863) (lf 15638257863))) (node (node (lf 7674638256168252850312) (lf 3178857) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12013838485) (lf 864785693971841068) (lf 12013838485) (lf 12013838485)) (node (lf 62127843418129) (lf 1044951123436044330) (lf 62127843418129) (lf 62127843418129)) (node (lf 16040911055) (lf 747687702123823140) (lf 16040911055) (lf 16040911055))) (node (node (lf 12550660251) (lf 89620801781790) (lf 12550660251) (lf 12550660251)) (node (lf 138001528610987) (lf 7822320312737077985344) (lf 138001528610987) (lf 138001528610987)) (node (lf 1630359) (lf 950373883738456132) (lf 1630359) (lf 1630359)) (node (lf 8255332411) (lf 936842186350624810) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 10000343173) (lf 3178773) (lf 8560226103384309628990) (lf 10000343173)) (node (lf 12416589989) (lf 9371720687753653223440) (lf 12416589989) (lf 12416589989)) (node (lf 97926681079912863791333380) (lf 122606285078542) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 666610814203101198) (lf 942187) (lf 942187))) (node (node (lf 1417349) (lf 3506497) (lf 1417349) (lf 1417349)) (node (lf 16040583339) (lf 9371900836136794882072) (lf 16040583339) (lf 16040583339)) (node (lf 12249052440094493458500) (lf 1004399484933111844) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7315742763) (lf 801734202898137130) (lf 7315742763) (lf 7315742763))) (node (node (lf 10268876947) (lf 3391859) (lf 10268876947) (lf 10268876947)) (node (lf 31339772698647) (lf 1144008871808729132) (lf 31339772698647) (lf 31339772698647)) (node (lf 1008921229322191048) (lf 950367285326413872) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7584194641) (lf 828752495416639524) (lf 7584194641) (lf 7584194641))) (node (node (lf 105014032031887) (lf 100066497790006) (lf 105014032031887) (lf 105014032031887)) (node (lf 1423205656064114732) (lf 9298113881832055013440) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 15101272265) (lf 1099008065611399276) (lf 15101272265) (lf 15101272265)) (node (lf 68727329366077) (lf 801737494722134064) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 9371810759746200797200) (lf 1400875) (lf 1400875)) (node (lf 6912794631) (lf 1044957718626762766) (lf 6912794631) (lf 6912794631)) (node (lf 1876069) (lf 7231916388498450808846) (lf 1876069) (lf 1876069))) (node (node (lf 10671497359) (lf 3457357) (lf 10671497359) (lf 10671497359)) (node (lf 62126769446929) (lf 8264979101420431556638) (lf 62126769446929) (lf 62126769446929)) (node (lf 61028197556239) (lf 1062972118612672548) (lf 61028197556239) (lf 61028197556239)) (node (lf 68726792233005) (lf 1062946279820984368) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12282159251) (lf 89619861889040) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 9298077847537477845046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 64327135043605) (lf 1071979318806954034) (lf 64327135043605) (lf 64327135043605)) (node (lf 8389566549) (lf 8781587017975575740452) (lf 8389566549) (lf 8389566549))) (node (node (lf 15100813457) (lf 918841539252813888) (lf 15100813457) (lf 15100813457)) (node (lf 106115691405495) (lf 1144024264971518024) (lf 106115691405495) (lf 106115691405495)) (node (lf 1827027) (lf 6272631650169745866760) (lf 1827027) (lf 1827027)) (node (lf 1148555360443678942) (lf 8560172052492199690288) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 90119) (lf 925793) (lf 1062950674377441336) (lf 90119)) (node (lf 1351813) (lf 1144026468625399884) (lf 1351813) (lf 1351813)) (node (lf 9371810785588751548574) (lf 122607358337072) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 16980353237) (lf 8560081958509419560968) (lf 16980353237) (lf 16980353237))) (node (node (lf 13490004103) (lf 3440941) (lf 13490004103) (lf 13490004103)) (node (lf 59927477755949) (lf 711652311524687896) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135754527527676485861384) (lf 116009483894820) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15369543845) (lf 8781388850795878055956) (lf 15369543845) (lf 15369543845))) (node (node (lf 11879456911) (lf 3440987) (lf 11879456911) (lf 11879456911)) (node (lf 92487031319406406267060242) (lf 1144001175227334686) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 44535523155985) (lf 1004399485335765034) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826572574799) (lf 936853186835775550) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7969822186296669536392) (lf 864780748853870616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638710399019) (lf 918836586081779770) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777875) (lf 130856044576828) (lf 1777875) (lf 1777875)) (node (lf 1144050111280365750) (lf 792726996932493354) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 1597579) (lf 3178761) (lf 1044949469739221052) (lf 1597579)) (node (lf 15503646887) (lf 7084234350616960499728) (lf 15503646887) (lf 15503646887)) (node (lf 869299194036617376) (lf 1004407179635572744) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123709890896033) (lf 7231979435594699227144) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 10403045515) (lf 3227961) (lf 10403045515) (lf 10403045515)) (node (lf 11879669903) (lf 9298023787849274884120) (lf 11879669903) (lf 11879669903)) (node (lf 8560262142083443753096) (lf 127557510103144) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911015) (lf 765702107344224292) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3342697) (lf 10134659219) (lf 10134659219)) (node (lf 16443187365) (lf 9371846803936382615596) (lf 16443187365) (lf 16443187365)) (node (lf 62128917192721) (lf 1071972721200316458) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584211053) (lf 7010528450110397169700) (lf 7584211053) (lf 7584211053))) (node (node (lf 1269909) (lf 864785690750451747) (lf 1269909) (lf 1269909)) (node (lf 1126004372998078634) (lf 9371846814931498893376) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510288981) (lf 1044951125986181200) (lf 6510288981) (lf 6510288981)) (node (lf 16980598971) (lf 1098971775351881770) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1351813) (lf 3293461) (lf 8781713142954398154832) (lf 1351813)) (node (lf 15637880997) (lf 9371765723749927010320) (lf 15637880997) (lf 15637880997)) (node (lf 125907840344261) (lf 950352989393338382) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 87970460172302) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 16040386703) (lf 1143997876692451352) (lf 16040386703) (lf 16040386703)) (node (lf 13758980293) (lf 90165524004900) (lf 13758980293) (lf 13758980293)) (node (lf 16846266603) (lf 936842191719497770) (lf 16846266603) (lf 16846266603))) (node (node (lf 14295441557) (lf 3252619) (lf 14295441557) (lf 14295441557)) (node (lf 93694038668630720082395158) (lf 7822257256844736544822) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229322158224) (lf 1044951123838697520) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7584161841) (lf 936838887815741476) (lf 7584161841) (lf 7584161841))) (node (node (lf 8191210140627843104910) (lf 900827140340645946) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356244511) (lf 9371954901322555981888) (lf 35738356244511) (lf 35738356244511)) (node (lf 778333) (lf 639585917903945736) (lf 778333) (lf 778333)) (node (lf 139105000128732) (lf 8707691961886615994416) (lf 139105000128732) (lf 139105000128732)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 11208351879) (lf 11208351879)) (node (lf 10994736881380117200906) (lf 900799097828081680) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15503843527) (lf 950349691261059092) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 855761998687207438) (lf 7047258149) (lf 7047258149))) (node (node (lf 13892706443) (lf 3440975) (lf 13892706443) (lf 13892706443)) (node (lf 1369155863667154960) (lf 7379562407478526738462) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 100949364644900102929432590) (lf 950356289538883622) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824868412175078228012) (lf 936846589766008882) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 6715326495144419672198) (lf 837759150552727568) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 9371954895824997842998) (lf 35737953558553) (lf 35737953558553)) (node (lf 102762974708232082422267924) (lf 950367285863284792) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 139104664461525) (lf 765703200144965670) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8265006124671624741008) (lf 954868685058244672) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575607) (lf 9298167931624653324364) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 7674584199774221926408) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 8707800048277673082928) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 7674728341350577111096) (lf 77978150488493595035746308)) (node (lf 56628540137479) (lf 1135020368882270286) (lf 56628540137479) (lf 56628540137479)) (node (lf 4362592317) (lf 122606285029384) (lf 4362592317) (lf 4362592317)) (node (lf 2072797) (lf 828737102253850632) (lf 2072797) (lf 2072797))) (node (node (lf 13490069641) (lf 3309873) (lf 13490069641) (lf 13490069641)) (node (lf 11879686315) (lf 6863008534118911098904) (lf 11879686315) (lf 11879686315)) (node (lf 119311039013061) (lf 122606956314666) (lf 119311039013061) (lf 119311039013061)) (node (lf 7986815079) (lf 8707628896098669903892) (lf 7986815079) (lf 7986815079))) (node (node (lf 114909770817679) (lf 3408225) (lf 114909770817679) (lf 114909770817679)) (node (lf 12550824083) (lf 7084387488397454164012) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192783) (lf 116009885728810) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541573222) (lf 1062963872007028816) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3959676955) (lf 89620399128600) (lf 3959676955) (lf 3959676955)) (node (lf 33539064422427) (lf 9298086856935755857978) (lf 33539064422427) (lf 33539064422427)) (node (lf 1777815) (lf 950367286265937982) (lf 1777815) (lf 1777815)) (node (lf 958521) (lf 8707655929791062081578) (lf 958521) (lf 958521)))) (node (node (node (lf 1089541) (lf 3326217) (lf 1062977062656868412) (lf 1089541)) (node (lf 11208532105) (lf 8264825971336519286800) (lf 11208532105) (lf 11208532105)) (node (lf 106115221553312) (lf 936823495659749384) (lf 106115221553312) (lf 106115221553312)) (node (lf 1013431976714764448) (lf 8560172030501967134728) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 13624500363) (lf 3195197) (lf 13624500363) (lf 13624500363)) (node (lf 16040468647) (lf 900803495874592792) (lf 16040468647) (lf 16040468647)) (node (lf 13893214411) (lf 130856044986478) (lf 13893214411) (lf 13893214411)) (node (lf 7047274569) (lf 936838893184614436) (lf 7047274569) (lf 7047274569))) (node (node (lf 7748434236364146507923) (lf 3260781) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134152768077988) (lf 927836088755142700) (lf 134152768077988) (lf 134152768077988)) (node (lf 114912858317001) (lf 950357389721616432) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856913489) (lf 6789194542823244169252) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120957017735316) (lf 1008913530458210348) (lf 120957017735316) (lf 120957017735316)) (node (lf 9224227823600260169882) (lf 9371864829330008408128) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794713) (lf 1071979320820219984) (lf 794713) (lf 794713)) (node (lf 16846315707) (lf 8707718980185845383210) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221798021) (lf 3424537) (lf 13221798021) (lf 13221798021)) (node (lf 15637815433) (lf 9371783738148436525072) (lf 15637815433) (lf 15637815433)) (node (lf 7822338331541218279556) (lf 950360685974847502) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 6272631653468280750094) (lf 1990887) (lf 1990887))) (node (node (lf 43432789811215) (lf 3375433) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071953479747289230) (lf 6863008537417445982238) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 14832771277) (lf 1004407181514620964) (lf 14832771277) (lf 14832771277)) (node (lf 16040943819) (lf 1098971778305130538) (lf 16040943819) (lf 16040943819))) (node (node (lf 2080579607) (lf 3449251) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407757334) (lf 9371783759039157452854) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 680003) (lf 1071972721602969648) (lf 680003) (lf 680003)) (node (lf 111830139851395719213236274) (lf 1098968476816998436) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10805829777) (lf 1008913531397734458) (lf 10805829777) (lf 10805829777)) (node (lf 69823350956063) (lf 7600977402648716738632) (lf 69823350956063) (lf 69823350956063)) (node (lf 679963) (lf 738678308946083848) (lf 679963) (lf 679963)) (node (lf 2089087) (lf 1044931877553012784) (lf 2089087) (lf 2089087)))) (node (node (node (lf 40133315338247) (lf 3162407) (lf 40133315338247) (lf 40133315338247)) (node (lf 12550758539) (lf 8265069165716397735952) (lf 12550758539) (lf 12550758539)) (node (lf 57729259987013) (lf 1004399483859370004) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 1062927584633257998) (lf 7852564549) (lf 7852564549))) (node (node (lf 13892837519) (lf 3293521) (lf 13892837519) (lf 13892837519)) (node (lf 11879686289) (lf 8265006123018195828766) (lf 11879686289) (lf 11879686289)) (node (lf 131405666967695) (lf 116009617293350) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307900154029) (lf 882806692772347960) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10330428896601853558792) (lf 864770297789153296) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1405158271937331224) (lf 7379562422871689527354) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 9003002018649834406084) (lf 1062965522885083192) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980628) (lf 8707655927592038826022) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 417827) (lf 105564055928896) (lf 417827) (lf 417827)) (node (lf 17114341567) (lf 9371954909019137376334) (lf 17114341567) (lf 17114341567)) (node (lf 2056347) (lf 7674593206973476683784) (lf 2056347) (lf 2056347)) (node (lf 8523849793) (lf 9003056039848619868208) (lf 8523849793) (lf 8523849793))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 1062953972912341052) (lf 1335429)) (node (lf 10847144912192639614982) (lf 123158389456992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 35738222010417) (lf 950352988990685192) (lf 35738222010417) (lf 35738222010417)) (node (lf 1040479) (lf 8707691939896383438856) (lf 1040479) (lf 1040479))) (node (node (lf 2885804043) (lf 3227955) (lf 2885804043) (lf 2885804043)) (node (lf 15906218155) (lf 7084387477402337886232) (lf 15906218155) (lf 15906218155)) (node (lf 128107668971721) (lf 122607895838776) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927719) (lf 8707655917696434176020) (lf 7449927719) (lf 7449927719))) (node (node (lf 11879587985) (lf 3162467) (lf 11879587985) (lf 11879587985)) (node (lf 8929061901273685835922) (lf 7527136367765052981292) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843418185) (lf 950367284923760682) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718443) (lf 1071984265401319528) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269899) (lf 864780749256523806) (lf 1269899) (lf 1269899)) (node (lf 67623924949035) (lf 1135009369001164858) (lf 67623924949035) (lf 67623924949035)) (node (lf 1827015) (lf 1044957721847988286) (lf 1827015) (lf 1827015)) (node (lf 13872483031964266987576) (lf 7674674290458467172394) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 2483200005) (lf 3375377) (lf 1099008059235991612) (lf 2483200005)) (node (lf 15637815463) (lf 7084261372214724771856) (lf 15637815463) (lf 15637815463)) (node (lf 1630403) (lf 1062972116733624328) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 9002947931467330224136) (lf 876645) (lf 876645))) (node (node (lf 1187973) (lf 3244351) (lf 1187973) (lf 1187973)) (node (lf 12819194023) (lf 927825093638864920) (lf 12819194023) (lf 12819194023)) (node (lf 8634004080183119200394) (lf 1004393987374891044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638241481) (lf 792724804620124198) (lf 15638241481) (lf 15638241481))) (node (node (lf 1243006692703223812) (lf 3244399) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1499191) (lf 1008900882047959084) (lf 1499191) (lf 1499191)) (node (lf 123709085573265) (lf 116010288382000) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856716849) (lf 7674638258362913259556) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10551960982613777399822) (lf 1135014320024813612) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 68723839311917) (lf 9298086860234290741312) (lf 68723839311917) (lf 68723839311917)) (node (lf 729113) (lf 1071984269629177960) (lf 729113) (lf 729113)) (node (lf 8389615725) (lf 9002947950159027896362) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 2617368583) (lf 3359007) (lf 2617368583) (lf 2617368583)) (node (lf 1044931881714614408) (lf 7822284257551779889168) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1630279) (lf 1004407180038225934) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 765690006005432334) (lf 1925283) (lf 1925283))) (node (node (lf 9731956875) (lf 3539273) (lf 9731956875) (lf 9731956875)) (node (lf 1450033) (lf 819742001116659742) (lf 1450033) (lf 1450033)) (node (lf 15906611405) (lf 1004417077119418404) (lf 15906611405) (lf 15906611405)) (node (lf 1941613) (lf 855780696961564720) (lf 1941613) (lf 1941613))) (node (node (lf 3691175943) (lf 3416479) (lf 3691175943) (lf 3691175943)) (node (lf 135802505322675) (lf 864791191529979958) (lf 135802505322675) (lf 135802505322675)) (node (lf 1990867) (lf 116010422599730) (lf 1990867) (lf 1990867)) (node (lf 16846348531) (lf 7674728330355460833316) (lf 16846348531) (lf 16846348531))) (node (node (lf 10805780625) (lf 1144021520219095098) (lf 10805780625) (lf 10805780625)) (node (lf 69823216672799) (lf 927851481917931592) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810643) (lf 87970057519112) (lf 1810643) (lf 1810643)) (node (lf 140204578889967) (lf 7674701315354766327856) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 9739988966106397196292) (lf 3309863) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 9371900831738748370960) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 1004407180440879124) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443580645) (lf 8781695092272004923406) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361898505) (lf 3473749) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953460909) (lf 900806794409476126) (lf 12953460909) (lf 12953460909)) (node (lf 8191291231262545068174) (lf 1004410480183771174) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104127393965) (lf 1098979474886524984) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10330573028832560988168) (lf 1008885487811190800) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 12953526455) (lf 8265006138411358617658) (lf 12953526455) (lf 12953526455)) (node (lf 778329) (lf 116012436029500) (lf 778329) (lf 778329)) (node (lf 974903) (lf 882796790993616934) (lf 974903) (lf 974903))) (node (node (lf 1466531) (lf 1144021520621748288) (lf 1466531) (lf 1466531)) (node (lf 140200551866551) (lf 9298167936022699835476) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241820749) (lf 765686707470549000) (lf 6241820749) (lf 6241820749)) (node (lf 8523751521) (lf 8707691962986127622194) (lf 8523751521) (lf 8523751521)))))) (node (node (node (node (node (lf 90117) (lf 8389533793) (lf 882806686598266936) (lf 90117)) (node (lf 1315106069256880132) (lf 109964249923656) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 17114325175) (lf 9372081019704308629600) (lf 17114325175) (lf 17114325175)) (node (lf 16980386013) (lf 792708305234821128) (lf 16980386013) (lf 16980386013))) (node (node (lf 9731907719) (lf 3260715) (lf 9731907719) (lf 9731907719)) (node (lf 59927477723179) (lf 1143993478645940240) (lf 59927477723179) (lf 59927477723179)) (node (lf 99135754527527676485877828) (lf 1062965520469164052) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906676901) (lf 1062937482922655764) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389090457605750792) (lf 3473751) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11289920815357227327522) (lf 1008893185466564638) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 44535523156041) (lf 1071979318001647654) (lf 44535523156041) (lf 44535523156041)) (node (lf 9298226494919463764140) (lf 129753110380604) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 6789122479188201341064) (lf 1134986279256612880) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953526425) (lf 8265042167208377647162) (lf 12953526425) (lf 12953526425)) (node (lf 581655) (lf 129756532932668) (lf 581655) (lf 581655)) (node (lf 17114783975) (lf 1098969576328626214) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1597575) (lf 3318163) (lf 1062957271447273532) (lf 1597575)) (node (lf 12282290311) (lf 139648916504688) (lf 12282290311) (lf 12282290311)) (node (lf 106115691389089) (lf 116007604027400) (lf 106115691389089) (lf 106115691389089)) (node (lf 1826975) (lf 1062924286098374664) (lf 1826975) (lf 1826975))) (node (node (lf 1269899) (lf 3506487) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907620) (lf 7822284261949826400280) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8560226109437932765320) (lf 122608701145156) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257831) (lf 1062930883168141332) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 3211625) (lf 1204243) (lf 1204243)) (node (lf 16443138213) (lf 9298023798844391161900) (lf 16443138213) (lf 16443138213)) (node (lf 62128917192777) (lf 1044957720505810986) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718415) (lf 6494019616045590200356) (lf 17114718415) (lf 17114718415))) (node (node (lf 12550627475) (lf 107212987826206) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 8265042170506912530496) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023575) (lf 1062965523690389572) (lf 2023575) (lf 2023575)) (node (lf 17114833147) (lf 1044928579018129450) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 11074084997) (lf 3195157) (lf 8707800059272789360708) (lf 11074084997)) (node (lf 11879620745) (lf 6863008529720864587792) (lf 11879620745) (lf 11879620745)) (node (lf 97926681115941660810297348) (lf 950349690858405902) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 765699907113009166) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 1679493) (lf 3547567) (lf 1679493) (lf 1679493)) (node (lf 16040419471) (lf 1008889886931681304) (lf 16040419471) (lf 16040419471)) (node (lf 12249124504285802504266) (lf 1004400584444756004) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7449960491) (lf 828755800662409258) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220755) (lf 3424627) (lf 1220755) (lf 1220755)) (node (lf 34638307680295) (lf 9372080991117006307372) (lf 34638307680295) (lf 34638307680295)) (node (lf 8265082710607389065360) (lf 1004410480854859824) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584194609) (lf 8707691955289546227748) (lf 7584194609) (lf 7584194609))) (node (node (lf 105014031999119) (lf 107214598438966) (lf 105014031999119) (lf 105014031999119)) (node (lf 1423205656265465900) (lf 9371900858127027437632) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 15101272217) (lf 1099008066416705644) (lf 15101272217) (lf 15101272217)) (node (lf 139105067245805) (lf 8707664940288851722288) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 11208302727) (lf 11208302727)) (node (lf 10994520700901422022666) (lf 7527172381168909221904) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 13893181639) (lf 1062972117136277518) (lf 13893181639) (lf 13893181639)) (node (lf 7315726437) (lf 7674638246268285353998) (lf 7315726437) (lf 7315726437))) (node (node (lf 13892722831) (lf 3539277) (lf 13892722831) (lf 13892722831)) (node (lf 1369129474381414416) (lf 837756399626174494) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 100949364644900102929465414) (lf 1071979317867429924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824881924623630630988) (lf 1071953479075741744) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10671546503) (lf 684626312694005776) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651826838) (lf 9298086854736732602422) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 102762974726248130400632900) (lf 116010825252920) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101522781798484) (lf 8707908128071660404772) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 15101075617) (lf 927847087293972544) (lf 15101075617) (lf 15101075617)) (node (lf 12953575611) (lf 8265069198701746569292) (lf 12953575611) (lf 12953575611)) (node (lf 2056415) (lf 6493992579054663139336) (lf 2056415) (lf 2056415)) (node (lf 1148555360443547838) (lf 8707746005082144538672) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 155655) (lf 925761) (lf 1071957873766400056) (lf 155655)) (node (lf 1876133) (lf 954876383787122766) (lf 1876133) (lf 1876133)) (node (lf 1581121) (lf 1004380791356112904) (lf 1581121) (lf 1581121)) (node (lf 1810645) (lf 8707655911099364409352) (lf 1810645) (lf 1810645))) (node (node (lf 10268778629) (lf 3178801) (lf 10268778629) (lf 10268778629)) (node (lf 59927477723173) (lf 7084324427007554584600) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614661) (lf 122606553661476) (lf 114912455614661) (lf 114912455614661)) (node (lf 9003074085041038983332) (lf 747678906030800916) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 14026940559) (lf 3539291) (lf 14026940559) (lf 14026940559)) (node (lf 12550856883) (lf 9372080983420424912926) (lf 12550856883) (lf 12550856883)) (node (lf 53331750412361) (lf 950357389318963242) (lf 53331750412361) (lf 53331750412361)) (node (lf 69826438324303) (lf 1044942876427747396) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7969822190145161576584) (lf 878307490654584856) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638710399003) (lf 9298077849736501100602) (lf 34638710399003) (lf 34638710399003)) (node (lf 1827033) (lf 130856849883196) (lf 1827033) (lf 1827033)) (node (lf 974953) (lf 7010555475006696325162) (lf 974953) (lf 974953)))) (node (node (node (lf 1335443) (lf 3211529) (lf 1062963868517138492) (lf 1335443)) (node (lf 127005875298439) (lf 7379382255796850196496) (lf 127005875298439) (lf 127005875298439)) (node (lf 106115624272048) (lf 950367282642059272) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709622460577) (lf 7674701293364533772296) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 11476787339) (lf 3277113) (lf 11476787339) (lf 11476787339)) (node (lf 16040468651) (lf 9371810764144247308312) (lf 16040468651) (lf 16040468651)) (node (lf 1663051) (lf 127558315409512) (lf 1663051) (lf 1663051)) (node (lf 16577781927) (lf 792723705108496420) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 3178861) (lf 12013707411) (lf 12013707411)) (node (lf 16443187349) (lf 8265060173910305767468) (lf 16443187349) (lf 16443187349)) (node (lf 101553901283135817486237712) (lf 1071979318270083114) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856946257) (lf 7674611236765148987428) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1319061) (lf 864785690951942188) (lf 1319061) (lf 1319061)) (node (lf 1126004372998078618) (lf 8265060184905422045248) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 5973385289) (lf 1062965524495695952) (lf 5973385289) (lf 5973385289)) (node (lf 17114816755) (lf 7231979454286396899370) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1613957) (lf 3326229) (lf 8781713156148537688168) (lf 1613957)) (node (lf 15637717129) (lf 7084387473004291375120) (lf 15637717129) (lf 15637717129)) (node (lf 112713432342661) (lf 1004396184921784334) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 936836692953399310) (lf 1876163) (lf 1876163))) (node (node (lf 17043571204107) (lf 3260741) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040583311) (lf 7084324430306089467934) (lf 16040583311) (lf 16040583311)) (node (lf 15906480331) (lf 116009483075620) (lf 15906480331) (lf 15906480331)) (node (lf 15906726091) (lf 1044928582776586282) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220741) (lf 3375481) (lf 1220741) (lf 1220741)) (node (lf 93696104730989123407855654) (lf 8264979114614571089974) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008921229187940496) (lf 1044957720908464176) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 62129454063665) (lf 1044925280483246116) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 8191210140627843072142) (lf 918841538850160698) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 69823350956091) (lf 1135012667536048192) (lf 69823350956091) (lf 69823350956091)) (node (lf 761931) (lf 7674485120582419595272) (lf 761931) (lf 761931)) (node (lf 139105000063196) (lf 855780690384879664) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 13355835527) (lf 3260709) (lf 13355835527) (lf 13355835527)) (node (lf 12550774955) (lf 7600977371862391160848) (lf 12550774955) (lf 12550774955)) (node (lf 13893165191) (lf 950352989795991572) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 882783596854083598) (lf 7852630117) (lf 7852630117))) (node (node (lf 10671480967) (lf 3457359) (lf 10671480967) (lf 10671480967)) (node (lf 11216124835161333661712) (lf 7527136360068471586846) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 100949364644899552838074382) (lf 1004399485067329574) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110016824881924623227781164) (lf 1044932980823097394) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1253401) (lf 837748700024881168) (lf 1253401) (lf 1253401)) (node (lf 4362543159) (lf 1135007169977909302) (lf 4362543159) (lf 4362543159)) (node (lf 134704738771141) (lf 950373882933149752) (lf 134704738771141) (lf 134704738771141)) (node (lf 16980549861) (lf 8707628905994274553894) (lf 16980549861) (lf 16980549861))) (node (node (lf 303139) (lf 954870336271843392) (lf 303139) (lf 303139)) (node (lf 106115691372703) (lf 1135019264605814860) (lf 106115691372703) (lf 106115691372703)) (node (lf 1728667) (lf 8707601867903835865096) (lf 1728667) (lf 1728667)) (node (lf 1040509) (lf 8781587024572645507120) (lf 1040509) (lf 1040509))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 882809985133166652) (lf 1106053)) (node (lf 1324087979878400006) (lf 1144027568137027662) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 35738356228145) (lf 950349690455752712) (lf 35738356228145) (lf 35738356228145)) (node (lf 1826911) (lf 7231952413996934955016) (lf 1826911) (lf 1826911))) (node (node (lf 13490135177) (lf 3326257) (lf 13490135177) (lf 13490135177)) (node (lf 130304007577771) (lf 7379517368183718068248) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107132035269) (lf 116010289201200) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274567) (lf 8781415872393642328084) (lf 7047274567) (lf 7047274567))) (node (node (lf 10805715081) (lf 3440993) (lf 10805715081) (lf 10805715081)) (node (lf 16308986035) (lf 7822257251347178405932) (lf 16308986035) (lf 16308986035)) (node (lf 53331750412305) (lf 122606955495466) (lf 53331750412305) (lf 53331750412305)) (node (lf 13503521126143666995278) (lf 1071971071261786192) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 3959644179) (lf 107212585173016) (lf 3959644179) (lf 3959644179)) (node (lf 67624059232299) (lf 9371873833230728282170) (lf 67624059232299) (lf 67624059232299)) (node (lf 1728711) (lf 1004410481794383934) (lf 1728711) (lf 1728711)) (node (lf 7852597305) (lf 801734196187250730) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1409359877) (lf 3391755) (lf 1071984262045827132) (lf 1409359877)) (node (lf 15637733541) (lf 684626315713904656) (lf 15637733541) (lf 15637733541)) (node (lf 565315) (lf 1004417075240370184) (lf 565315) (lf 565315)) (node (lf 1013431976714698912) (lf 8560226073697495678984) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1187979) (lf 3244349) (lf 1187979) (lf 1187979)) (node (lf 12819243151) (lf 8265060162915189489688) (lf 12819243151) (lf 12819243151)) (node (lf 15772262603) (lf 130856850292846) (lf 15772262603) (lf 15772262603)) (node (lf 7584161865) (lf 1044925284241702948) (lf 7584161865) (lf 7584161865))) (node (node (lf 1220629) (lf 3342701) (lf 1220629) (lf 1220629)) (node (lf 134152768077972) (lf 9371873825534146887724) (lf 134152768077972) (lf 134152768077972)) (node (lf 123709085573325) (lf 1004400585250062384) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856913457) (lf 792723698397610020) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1302559) (lf 94568939651116) (lf 1302559) (lf 1302559)) (node (lf 35738222026797) (lf 7822347334334842257472) (lf 35738222026797) (lf 35738222026797)) (node (lf 6510288921) (lf 1062977069569114216) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 7674728333653995716650) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1105927) (lf 3473689) (lf 1105927) (lf 1105927)) (node (lf 15637880969) (lf 7379562399781945344016) (lf 15637880969) (lf 15637880969)) (node (lf 8412634141899923931268) (lf 1004403881503293454) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 738668408241160206) (lf 1892547) (lf 1892547))) (node (node (lf 9961593089371192508422) (lf 3408201) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1071961176731369614) (lf 7084369466302363254814) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 15906513101) (lf 950367284521107492) (lf 15906513101) (lf 15906513101)) (node (lf 16040943787) (lf 801737501433020464) (lf 16040943787) (lf 16040943787))) (node (node (lf 1677910023) (lf 3539321) (lf 1677910023) (lf 1677910023)) (node (lf 135802505339063) (lf 7527136373262611120182) (lf 135802505339063) (lf 135802505339063)) (node (lf 942163) (lf 1071979318672736304) (lf 942163) (lf 942163)) (node (lf 16577896691) (lf 7231979450987862016036) (lf 16577896691) (lf 16577896691))) (node (node (lf 12953329823) (lf 102265521045562) (lf 12953329823) (lf 12953329823)) (node (lf 34638576148511) (lf 8265060189303468556360) (lf 34638576148511) (lf 34638576148511)) (node (lf 614427) (lf 765699906710355976) (lf 614427) (lf 614427)) (node (lf 8523735103) (lf 1062946276330930224) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 13745036271621) (lf 3211559) (lf 13745036271621) (lf 13745036271621)) (node (lf 15772115115) (lf 927820695592353808) (lf 15772115115) (lf 15772115115)) (node (lf 40136939708425) (lf 950360686377500692) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 1071934784022216718) (lf 7852564517) (lf 7852564517))) (node (node (lf 7600770206283894702214) (lf 3375445) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1581233) (lf 864777997390446622) (lf 1581233) (lf 1581233)) (node (lf 131405532717199) (lf 122606687060006) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590605) (lf 936849888300892216) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10330573011789929414664) (lf 878307490117713936) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953526455) (lf 7527136375461634375738) (lf 12953526455) (lf 12953526455)) (node (lf 8117540287063797563540) (lf 122608297689148) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2023543) (lf 801731997163995174) (lf 2023543) (lf 2023543))) (node (node (lf 1351843) (lf 107215269527616) (lf 1351843) (lf 1351843)) (node (lf 140200686117023) (lf 1135020364117442638) (lf 140200686117023) (lf 140200686117023)) (node (lf 9224371956932425629850) (lf 8707610875103090622472) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1040497) (lf 8781713125362212110384) (lf 1040497) (lf 1040497))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1071961172301299772) (lf 1597573)) (node (lf 10847144912192639614982) (lf 1135030264486920288) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362575929) (lf 1004396184519131144) (lf 4362575929) (lf 4362575929)) (node (lf 778271) (lf 855758700152324104) (lf 778271) (lf 778271))) (node (node (lf 2885902347) (lf 3277107) (lf 2885902347) (lf 2885902347)) (node (lf 11879686309) (lf 7379535382582227583000) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035209) (lf 14161281084) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 8781442893991406600212) (lf 6912794663) (lf 6912794663))) (node (node (lf 14027071633) (lf 3195235) (lf 14027071633) (lf 14027071633)) (node (lf 12416606373) (lf 7600923344060025405484) (lf 12416606373) (lf 12416606373)) (node (lf 44535388905489) (lf 1004410480452206634) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943823) (lf 1099005863165591656) (lf 16040943823) (lf 16040943823))) (node (node (lf 1532059) (lf 878307491057238046) (lf 1532059) (lf 1532059)) (node (lf 94905178124558541550665754) (lf 1144016568390123578) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023647) (lf 1062972120357503038) (lf 2023647) (lf 2023647)) (node (lf 2056315) (lf 8707691958588081111082) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4630683653) (lf 3440913) (lf 1099009158747635772) (lf 4630683653)) (node (lf 12416508041) (lf 711647913478176784) (lf 12416508041) (lf 12416508041)) (node (lf 1663171) (lf 1071979315988381704) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 8707908112678497615880) (lf 942181) (lf 942181))) (node (node (lf 1417361) (lf 3277119) (lf 1417361) (lf 1417361)) (node (lf 11476983951) (lf 8265096191712208519192) (lf 11476983951) (lf 11476983951)) (node (lf 1679437) (lf 950352990869733412) (lf 1679437) (lf 1679437)) (node (lf 128108541542600) (lf 91270203015206) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10182981044251920580612) (lf 3285391) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34638441930803) (lf 9298167914032467279916) (lf 34638441930803) (lf 34638441930803)) (node (lf 123709085556937) (lf 122607358148656) (lf 123709085556937) (lf 123709085556937)) (node (lf 7584194665) (lf 8560081973902582349860) (lf 7584194665) (lf 7584194665))) (node (node (lf 10551960982613777367054) (lf 864791194952532022) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1423172670715281452) (lf 9371873836529263165504) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 15101272277) (lf 1099005867393450088) (lf 15101272277) (lf 15101272277)) (node (lf 8389566573) (lf 8707908131370195288106) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 2617434119) (lf 3408159) (lf 2617434119) (lf 2617434119)) (node (lf 1044936279761125512) (lf 8265006115321614434320) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 5302198343) (lf 1004410478573158414) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 8560054940210190172174) (lf 1990851) (lf 1990851))) (node (node (lf 113809185431691) (lf 3375437) (lf 113809185431691) (lf 113809185431691)) (node (lf 35737416605713) (lf 9297978755151535980574) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854109071898132676) (lf 1044951123033391140) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930637) (lf 882802294725836848) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268893331) (lf 3383707) (lf 10268893331) (lf 10268893331)) (node (lf 7010591510958326464662) (lf 9298023804341949300790) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728659) (lf 1004407182454145074) (lf 1728659) (lf 1728659)) (node (lf 16846315699) (lf 8707745998485074772004) (lf 16846315699) (lf 16846315699))) (node (node (lf 12953329817) (lf 900825489529700416) (lf 12953329817) (lf 12953329817)) (node (lf 11732417495893935570974) (lf 954873079682203720) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 1810635) (lf 882793497022201864) (lf 1810635) (lf 1810635)) (node (lf 140204578889919) (lf 8560145030894435418160) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 9740205138888510980100) (lf 3326247) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 33538393350187) (lf 1008885488885170192) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535120437257) (lf 1004410478975811604) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241477) (lf 8781713106670514438158) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398543) (lf 3539285) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953460881) (lf 918821192918990878) (lf 12953460881) (lf 12953460881)) (node (lf 8781650092566125297806) (lf 1004417077253636134) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135037413930598604) (lf 104464342564924) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10330573028832560971784) (lf 1008913528579162128) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 12416639129) (lf 864793390553235514) (lf 12416639129) (lf 12416639129)) (node (lf 729159) (lf 122609505796156) (lf 729159) (lf 729159)) (node (lf 8523800631) (lf 936839987327369254) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351717) (lf 918844288233209928) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 1135023662652325972) (lf 12819325087) (lf 12819325087)) (node (lf 8389369941) (lf 7010528434717234380808) (lf 8389369941) (lf 8389369941)) (node (lf 8523751489) (lf 1044932977064640562) (lf 8523751489) (lf 8523751489)))))) (node (node (node (node (node (lf 155653) (lf 8389533761) (lf 936849882932019256) (lf 155653)) (node (lf 10773348923200854310916) (lf 112163273179212) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 140200551833759) (lf 1144052852273938544) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843421) (lf 7231916385199915925512) (lf 1843421) (lf 1843421))) (node (node (lf 110510650499207) (lf 3309867) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538393350181) (lf 9372080975723843518480) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135164195684672269221896) (lf 1062972117538930708) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443547845) (lf 6493992585651732906004) (lf 16443547845) (lf 16443547845))) (node (node (lf 9731956873) (lf 3359067) (lf 9731956873) (lf 9731956873)) (node (lf 11289920813158002606098) (lf 9371954882630858309662) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53331750412365) (lf 1098994318696153126) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413527748780) (lf 130852622024764) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7969714099905612644488) (lf 1143993478645571600) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1531963) (lf 900822187572265018) (lf 1531963) (lf 1531963)) (node (lf 974871) (lf 129749620613180) (lf 974871) (lf 974871)) (node (lf 17114783927) (lf 8707745999584586399782) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1204363) (lf 3350935) (lf 1071964470836232252) (lf 1204363)) (node (lf 15503646887) (lf 139651063988336) (lf 15503646887) (lf 15503646887)) (node (lf 106115691323553) (lf 122604673794056) (lf 106115691323553) (lf 106115691323553)) (node (lf 1843297) (lf 1071931485487333384) (lf 1843297) (lf 1843297))) (node (node (lf 1400971) (lf 3178809) (lf 1400971) (lf 1400971)) (node (lf 11879669927) (lf 8265006119719660945432) (lf 11879669927) (lf 11879669927)) (node (lf 8560262138234951729288) (lf 116012436684880) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16577847527) (lf 1071938082557100052) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 3228009) (lf 1543675923) (lf 1543675923)) (node (lf 16443138197) (lf 9371810775139363586092) (lf 16443138197) (lf 16443138197)) (node (lf 53331750363153) (lf 1062965521945559082) (lf 53331750363153) (lf 53331750363153)) (node (lf 1144045712696983758) (lf 6789167521225479897124) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 12550627467) (lf 1135014319085289502) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 900825486107148352) (lf 138001260109995) (lf 138001260109995)) (node (lf 9076798002143725928598) (lf 1062972120760156228) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980599027) (lf 1062942977796046890) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13221568645) (lf 3227925) (lf 8707908152260916215888) (lf 13221568645)) (node (lf 15637815461) (lf 7084369458605781860368) (lf 15637815461) (lf 15637815461)) (node (lf 97926681115943859833552900) (lf 1004392886386851854) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 792721504877281294) (lf 1892581) (lf 1892581))) (node (node (lf 1679533) (lf 3178821) (lf 1679533) (lf 1679533)) (node (lf 12819161231) (lf 9371954879332323426328) (lf 12819161231) (lf 12819161231)) (node (lf 12249124504285802504260) (lf 950360687451242532) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7181262891) (lf 93469226270762) (lf 7181262891) (lf 7181262891))) (node (node (lf 10268876933) (lf 3277173) (lf 10268876933) (lf 10268876933)) (node (lf 34638307581975) (lf 7084387493895012302902) (lf 34638307581975) (lf 34638307581975)) (node (lf 941365585509941392) (lf 950373882396278832) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 62129722499121) (lf 855774093315112996) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 8191075032088930599054) (lf 864793393975787578) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564735) (lf 1008911877164236864) (lf 1564735) (lf 1564735)) (node (lf 14564270233) (lf 720654014831771656) (lf 14564270233) (lf 14564270233)) (node (lf 1139548161054703836) (lf 828759092486406192) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 13355786375) (lf 13355786375)) (node (lf 10994736881380184383522) (lf 7600959357463881646096) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15503794375) (lf 1071979316391034894) (lf 15503794375) (lf 15503794375)) (node (lf 7852597349) (lf 9002803819577788989454) (lf 7852597349) (lf 7852597349))) (node (node (lf 10671480971) (lf 3359055) (lf 10671480971) (lf 10671480971)) (node (lf 1369155863667154988) (lf 9297996769550045495326) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 100948774286038799349235726) (lf 950352991003951142) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824881924623630630956) (lf 1098975076840013872) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12282224791) (lf 711647910458277904) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 9371873831031705026614) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762089264516544363790356) (lf 122607895019576) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576213) (lf 8781713118765142343716) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 123708011454617) (lf 927848738507571264) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691405471) (lf 927853680941187148) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826971) (lf 738665109706276872) (lf 1826971) (lf 1826971)) (node (lf 1148555359906676926) (lf 8781532981377116962864) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 155659) (lf 794689) (lf 1098979471933276216) (lf 155659)) (node (lf 15369347237) (lf 1008919579315667022) (lf 15369347237) (lf 15369347237)) (node (lf 35738356260921) (lf 1004384089891045384) (lf 35738356260921) (lf 35738356260921)) (node (lf 16980353229) (lf 801715504489578504) (lf 16980353229) (lf 16980353229))) (node (node (lf 13490004101) (lf 3211569) (lf 13490004101) (lf 13490004101)) (node (lf 11068316686594672508964) (lf 774702706307989528) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 114912455614601) (lf 122606687879206) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 6494019607249497178132) (lf 1892455) (lf 1892455))) (node (node (lf 88520417992841) (lf 3318163) (lf 88520417992841) (lf 88520417992841)) (node (lf 12282388627) (lf 7084369473998944649260) (lf 12282388627) (lf 12282388627)) (node (lf 62127843434569) (lf 950360687853895722) (lf 62127843434569) (lf 62127843434569)) (node (lf 69826438291535) (lf 1062957274937262148) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7969822190145161560200) (lf 927848735823216664) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 67624193466427) (lf 8265069188806141919290) (lf 67624193466427) (lf 67624193466427)) (node (lf 1777863) (lf 134154579509308) (lf 1777863) (lf 1777863)) (node (lf 7986815033) (lf 7674638261661448142890) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1597587) (lf 3227913) (lf 1071971067906097212) (lf 1597587)) (node (lf 11879637157) (lf 7526956208386795044880) (lf 11879637157) (lf 11879637157)) (node (lf 106115624272032) (lf 936823494854443016) (lf 106115624272032) (lf 106115624272032)) (node (lf 1013431976714764496) (lf 8560145008904202862600) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624270987) (lf 3440955) (lf 13624270987) (lf 13624270987)) (node (lf 12819243175) (lf 7600959361861928157208) (lf 12819243175) (lf 12819243175)) (node (lf 5302231115) (lf 129756533358700) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 90170691387428) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 3195245) (lf 12013723795) (lf 12013723795)) (node (lf 16443023509) (lf 918828889500385324) (lf 16443023509) (lf 16443023509)) (node (lf 101553901350691461298454544) (lf 1098994318964588586) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856946225) (lf 8560054952304818077732) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1810593) (lf 918841537910636588) (lf 1810593) (lf 1810593)) (node (lf 1126004372998013082) (lf 918839884616663104) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 729173) (lf 1062972121565462608) (lf 729173) (lf 729173)) (node (lf 17114816747) (lf 7674701312056231444522) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 11074183301) (lf 3375385) (lf 11074183301) (lf 11074183301)) (node (lf 12416589961) (lf 837748703044780048) (lf 12416589961) (lf 12416589961)) (node (lf 125908377247941) (lf 950356287928270862) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 1044923084010487822) (lf 1876131) (lf 1876131))) (node (node (lf 43431850270731) (lf 3293509) (lf 43431850270731) (lf 43431850270731)) (node (lf 855780697633505422) (lf 774706004842872862) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 130306155323589) (lf 90166329311268) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726059) (lf 1062942981286101034) (lf 15906726059) (lf 15906726059))) (node (node (lf 1745045) (lf 3408249) (lf 1745045) (lf 1745045)) (node (lf 93696104730989123407855638) (lf 837769593765707830) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728595) (lf 1062965522348212272) (lf 1728595) (lf 1728595)) (node (lf 7583965233) (lf 1062939679261163556) (lf 7583965233) (lf 7583965233))) (node (node (lf 8191210140077751713934) (lf 954870335869190202) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356211743) (lf 1144019866925006912) (lf 35738356211743) (lf 35738356211743)) (node (lf 761883) (lf 666607515668217864) (lf 761883) (lf 761883)) (node (lf 1139548161054703836) (lf 882802288551755824) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 7305658333200028598407) (lf 3309861) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11611234443) (lf 8265060158517142978576) (lf 11611234443) (lf 11611234443)) (node (lf 8486430125394151096454) (lf 1004396185324437524) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 936826793187835918) (lf 7315693637) (lf 7315693637))) (node (node (lf 113810124955783) (lf 3539279) (lf 113810124955783) (lf 113810124955783)) (node (lf 1450157) (lf 7600923336363444011038) (lf 1450157) (lf 1450157)) (node (lf 131405666967755) (lf 950360687585460262) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104127639757) (lf 101165807665208) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13745439023113) (lf 878304191582781456) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825655833) (lf 1144014369366868022) (lf 3825655833) (lf 3825655833)) (node (lf 134705007206597) (lf 1004417078461595704) (lf 134705007206597) (lf 134705007206597)) (node (lf 16980549845) (lf 792724797909237798) (lf 16980549845) (lf 16980549845))) (node (node (lf 319523) (lf 1008911880586788928) (lf 319523) (lf 319523)) (node (lf 140200686117047) (lf 1144026463994773580) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056395) (lf 6272640657369000624136) (lf 2056395) (lf 2056395)) (node (lf 8523849841) (lf 8707908134668730171440) (lf 8523849841) (lf 8523849841))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 936853181466918972) (lf 1138821)) (node (lf 1324114369164140578) (lf 116561319690324) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 4362592313) (lf 1004392885984198664) (lf 4362592313) (lf 4362592313)) (node (lf 794719) (lf 7674674271766769500168) (lf 794719) (lf 794719))) (node (node (lf 7379382255801213173892) (lf 3162419) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611234469) (lf 819738702581776408) (lf 11611234469) (lf 11611234469)) (node (lf 114912455598217) (lf 122607358967856) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 792714902304587796) (lf 7047274535) (lf 7047274535))) (node (node (lf 11879456905) (lf 3473761) (lf 11879456905) (lf 11879456905)) (node (lf 102816619585683) (lf 837764096207568940) (lf 102816619585683) (lf 102816619585683)) (node (lf 62127843434513) (lf 950363986388828202) (lf 62127843434513) (lf 62127843434513)) (node (lf 13503584177088541573198) (lf 1098992669026058320) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1302683) (lf 819741998096760862) (lf 1302683) (lf 1302683)) (node (lf 34638576115755) (lf 1008908578629353530) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023635) (lf 1004417078864248894) (lf 2023635) (lf 2023635)) (node (lf 860249) (lf 8707664936990316838954) (lf 860249) (lf 860249)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 1099005860212703292) (lf 2483101701)) (node (lf 12416589991) (lf 9297843639466133225488) (lf 12416589991) (lf 12416589991)) (node (lf 581699) (lf 1044957718224109576) (lf 581699) (lf 581699)) (node (lf 1013431976446263456) (lf 8707800026287440527368) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1417355) (lf 3277117) (lf 1417355) (lf 1417355)) (node (lf 16040583345) (lf 918817894384107544) (lf 16040583345) (lf 16040583345)) (node (lf 15772278987) (lf 134155385176180) (lf 15772278987) (lf 15772278987)) (node (lf 13282160193960349040712) (lf 1062939682751217700) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 46730922074131) (lf 3162479) (lf 46730922074131) (lf 46730922074131)) (node (lf 134152365310100) (lf 954857686519414828) (lf 134152365310100) (lf 134152365310100)) (node (lf 123709085573321) (lf 950360688256548912) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584211025) (lf 7010555471708161441828) (lf 7584211025) (lf 7584211025))) (node (node (lf 10551960965571011592206) (lf 94565516730412) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 68723839311931) (lf 8265069192104676802624) (lf 68723839311931) (lf 68723839311931)) (node (lf 729161) (lf 1062977070374420584) (lf 729161) (lf 729161)) (node (lf 9372081034555501134010) (lf 8560226092389193351210) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1006706695) (lf 3490073) (lf 1006706695) (lf 1006706695)) (node (lf 828759099600830600) (lf 7527136352371890192400) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670170696942895236) (lf 116008006680590) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 8707601871202370748430) (lf 1990891) (lf 1990891))) (node (node (lf 9961593097067841052682) (lf 3424585) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1071961176731336846) (lf 7600878300367170224158) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14832738501) (lf 1004410480049553444) (lf 14832738501) (lf 14832738501)) (node (lf 16846250155) (lf 828759099197292592) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691192343) (lf 3187075) (lf 3691192343) (lf 3691192343)) (node (lf 105015642841255) (lf 7600923349557583544374) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 1098994319367241776) (lf 1745107) (lf 1745107)) (node (lf 16846332147) (lf 8560145024297365651492) (lf 16846332147) (lf 16846332147))) (node (node (lf 15100813471) (lf 107214866874426) (lf 15100813471) (lf 15100813471)) (node (lf 69823216705591) (lf 918844282663174216) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608356753915930) (lf 792721504474628104) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 69826975227967) (lf 1071953475719888944) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 40133315338245) (lf 3227943) (lf 40133315338245) (lf 40133315338245)) (node (lf 8633913990596238000266) (lf 954842293356625936) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 57729796874311) (lf 116008409333780) (lf 57729796874311) (lf 57729796874311)) (node (lf 6778560549) (lf 1098956382189092878) (lf 6778560549) (lf 6778560549))) (node (node (lf 1187857) (lf 3391829) (lf 1187857) (lf 1187857)) (node (lf 1450129) (lf 9298023791147809767454) (lf 1450129) (lf 1450129)) (node (lf 131405532684431) (lf 950363986120392742) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127590573) (lf 1044936279357980728) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330573028832560988180) (lf 900799095143686160) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1515703) (lf 7600923351756606799930) (lf 1515703) (lf 1515703)) (node (lf 9003002018649834406036) (lf 116011630624828) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974963) (lf 828753594928267302) (lf 974963) (lf 974963))) (node (node (lf 1368227) (lf 1135014321366990912) (lf 1368227) (lf 1368227)) (node (lf 12819325111) (lf 1144027563506401358) (lf 12819325111) (lf 12819325111)) (node (lf 6510321749) (lf 6494019600652427411464) (lf 6510321749) (lf 6510321749)) (node (lf 1040481) (lf 9003074054247129382960) (lf 1040481) (lf 1040481))))) (node (node (node (node (lf 1138823) (lf 3260675) (lf 1098982770468175932) (lf 1138823)) (node (lf 1499303) (lf 1144037463741677664) (lf 1499303) (lf 1499303)) (node (lf 4362575921) (lf 950356287525617672) (lf 4362575921) (lf 4362575921)) (node (lf 1843423) (lf 882780298319200264) (lf 1843423) (lf 1843423))) (node (node (lf 5033517067) (lf 3359031) (lf 5033517067) (lf 5033517067)) (node (lf 130304007577765) (lf 837753101091291160) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107668906121) (lf 14966587452) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040927463) (lf 882786895388966932) (lf 16040927463) (lf 16040927463))) (node (node (lf 14027202705) (lf 3228003) (lf 14027202705) (lf 14027202705)) (node (lf 12416606357) (lf 7822284272944942678060) (lf 12416606357) (lf 12416606357)) (node (lf 62128917192781) (lf 950373881993625642) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452495) (lf 1071986464424575084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671579283) (lf 927848736225869854) (lf 10671579283) (lf 10671579283)) (node (lf 105015911276715) (lf 7527172407557188288576) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826967) (lf 1071972722542493758) (lf 1826967) (lf 1826967)) (node (lf 8389615675) (lf 855777391849996330) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 4630814725) (lf 3457297) (lf 7674728344649111994430) (lf 4630814725)) (node (lf 15637880999) (lf 7084324422609508073488) (lf 15637880999) (lf 15637880999)) (node (lf 1613893) (lf 1099000913752653832) (lf 1613893) (lf 1613893)) (node (lf 876647) (lf 8781713103371979554824) (lf 876647) (lf 876647))) (node (node (lf 1679505) (lf 3350935) (lf 1679505) (lf 1679505)) (node (lf 16040419495) (lf 954846691403137048) (lf 16040419495) (lf 16040419495)) (node (lf 59928820162629) (lf 1004396186398179364) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 936839992696242214) (lf 1925227) (lf 1925227))) (node (node (lf 1243039678052057092) (lf 3342703) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 31339772796967) (lf 9371954890327439704108) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556881) (lf 950363986791481392) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129722695761) (lf 8707655926492527198244) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 86441664369572064459407374) (lf 878307492667850806) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11658900736126696767532) (lf 8265096213702441074752) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 14564368585) (lf 1071986467847127148) (lf 14564368585) (lf 14564368585)) (node (lf 8389566525) (lf 8781713122063677227050) (lf 8389566525) (lf 8389566525)))) (node (node (node (lf 4765048839) (lf 3440927) (lf 4765048839) (lf 4765048839)) (node (lf 1044936280432230536) (lf 864770300809052176) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 6912860231) (lf 950373880114577422) (lf 6912860231) (lf 6912860231)) (node (lf 1597603) (lf 8707628892800135020558) (lf 1597603) (lf 1597603))) (node (node (lf 9731956871) (lf 3391821) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446957) (lf 9371765731446508404766) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695823) (lf 1044957720103157796) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 936845490254381104) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12282175639) (lf 3506559) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 9371810780636921724982) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1744981) (lf 1004410480989077554) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 8560226089090658467876) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 15100813465) (lf 900827140743299136) (lf 15100813465) (lf 15100813465)) (node (lf 11732696719620923932726) (lf 1008916275210747976) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 2056413) (lf 936836692550746120) (lf 2056413) (lf 2056413)) (node (lf 140204578824383) (lf 8707718983484380266544) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9740205143286557491204) (lf 3162411) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 59926672416811) (lf 9298167898639304491024) (lf 59926672416811) (lf 59926672416811)) (node (lf 48933166948361) (lf 950373880517230612) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638241445) (lf 765699907515662356) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398537) (lf 3359063) (lf 44533509398537) (lf 44533509398537)) (node (lf 1466419) (lf 9298077834343338311710) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 1044957720237375526) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135037413930598572) (lf 107762877497404) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 88520954912905) (lf 89619862257680) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581241) (lf 9298023806540972556346) (lf 1581241) (lf 1581241)) (node (lf 729111) (lf 127557509644348) (lf 729111) (lf 729111)) (node (lf 7986798647) (lf 1044926379994873894) (lf 7986798647) (lf 7986798647))) (node (node (lf 1315075282931302404) (lf 927851487487967304) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 17114325179) (lf 1144030862041284692) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 7674611221371986198536) (lf 8389369933) (lf 8389369933)) (node (lf 1024113) (lf 1062947375842558002) (lf 1024113) (lf 1024113)))))) (node (node (node (node (node (lf 286725) (lf 8389402689) (lf 1044936275599523896) (lf 286725)) (node (lf 1417381) (lf 1135019269370642508) (lf 1417381) (lf 1417381)) (node (lf 17114325151) (lf 116009886015530) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 7674638242969750470664) (lf 14832804045) (lf 14832804045))) (node (node (lf 10268778631) (lf 3391789) (lf 10268778631) (lf 10268778631)) (node (lf 59926672416805) (lf 7084261376612771282968) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877768) (lf 1098994317488193556) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443547813) (lf 738671706776043540) (lf 16443547813) (lf 16443547813))) (node (node (lf 10805715087) (lf 3391835) (lf 10805715087) (lf 10805715087)) (node (lf 11289920815357025861650) (lf 1134993975838375966) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62127843434573) (lf 950356289807319082) (lf 62127843434573) (lf 62127843434573)) (node (lf 1957999) (lf 134151156957244) (lf 1957999) (lf 1957999))) (node (node (lf 7969822190145161576596) (lf 878304192119652376) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638710399027) (lf 9298059835337991585850) (lf 34638710399027) (lf 34638710399027)) (node (lf 103367511432038938879508502) (lf 129757338239036) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577781943) (lf 6789194546121779052586) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1335435) (lf 3547567) (lf 1098986069003108412) (lf 1335435)) (node (lf 12282290311) (lf 1144052856904466556) (lf 12282290311) (lf 12282290311)) (node (lf 106115288670369) (lf 950363984107126792) (lf 106115288670369) (lf 106115288670369)) (node (lf 12986944728738600517712) (lf 1098953083654209544) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1663115) (lf 3211577) (lf 1663115) (lf 1663115)) (node (lf 12819243179) (lf 864774698855563288) (lf 12819243179) (lf 12819243179)) (node (lf 8560262142083443769480) (lf 122609506451536) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040911047) (lf 1098959680723976212) (lf 16040911047) (lf 16040911047))) (node (node (lf 3422724115) (lf 3309929) (lf 3422724115) (lf 3422724115)) (node (lf 12416491669) (lf 900814490990870572) (lf 12416491669) (lf 12416491669)) (node (lf 62127843385361) (lf 1062972119015325738) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856946281) (lf 765702100633337892) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1319067) (lf 1144021518340046878) (lf 1319067) (lf 1319067)) (node (lf 855786745484361882) (lf 9298059838636526469184) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777753) (lf 1099000917779185732) (lf 1777753) (lf 1777753)) (node (lf 16980599019) (lf 1071950177185005610) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1220741) (lf 3277077) (lf 8781695128555888640080) (lf 1220741)) (node (lf 12416491657) (lf 819734304535265296) (lf 12416491657) (lf 12416491657)) (node (lf 117111747322053) (lf 1004393985898496014) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 828750301896310798) (lf 1925349) (lf 1925349))) (node (node (lf 918828891648376964) (lf 3195205) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 16040583335) (lf 1134990677303492632) (lf 16040583335) (lf 16040583335)) (node (lf 14027432139) (lf 1004403882979688484) (lf 14027432139) (lf 14027432139)) (node (lf 16040960235) (lf 882798996190953514) (lf 16040960235) (lf 16040960235))) (node (node (lf 1253525) (lf 3309941) (lf 1253525) (lf 1253525)) (node (lf 65425170161703) (lf 7600896327959819272246) (lf 65425170161703) (lf 65425170161703)) (node (lf 1008921229322190992) (lf 1004417077924724784) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7584161873) (lf 882795691481989156) (lf 7584161873) (lf 7584161873))) (node (node (lf 8191210140627843104918) (lf 878307492936286266) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356244535) (lf 9298167925027583557696) (lf 35738356244535) (lf 35738356244535)) (node (lf 1008925627771322520) (lf 6272532570977943535624) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 139105000128748) (lf 7674674293757002055728) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 10134610055) (lf 10134610055)) (node (lf 10994736873683535806474) (lf 8265042144118633463824) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 13490512007) (lf 122606285127700) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 828740400788733966) (lf 7047258181) (lf 7047258181))) (node (node (lf 113810124955787) (lf 3408207) (lf 113810124955787) (lf 113810124955787)) (node (lf 1369155862660481040) (lf 9371783745845017919518) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 100949364644900102929465358) (lf 1004396186532397094) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016382146554406048989228) (lf 97867272781874) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12282159239) (lf 819734301515366416) (lf 12282159239) (lf 12282159239)) (node (lf 1515577) (lf 1008906379606097974) (lf 1515577) (lf 1515577)) (node (lf 102762974726248130400632852) (lf 1004407182856798264) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16980549875) (lf 9003074047650059616292) (lf 16980549875) (lf 16980549875))) (node (node (lf 123708011454609) (lf 954868679756480547) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200686117051) (lf 1008918474234003532) (lf 140200686117051) (lf 140200686117051)) (node (lf 1728715) (lf 7010501413119470108680) (lf 1728715) (lf 1728715)) (node (lf 1148553160883421374) (lf 8560226095687728234544) (lf 1148553160883421374) (lf 1148553160883421374))))) (node (node (node (node (lf 548883) (lf 7584096321) (lf 7674701319752812838968) (lf 548883)) (node (lf 1368103) (lf 113262784806990) (lf 1368103) (lf 1368103)) (node (lf 35738356260913) (lf 116009215262728) (lf 35738356260913) (lf 35738356260913)) (node (lf 1810637) (lf 7674647250169005228040) (lf 1810637) (lf 1810637))) (node (node (lf 10268844169) (lf 3244337) (lf 10268844169) (lf 10268844169)) (node (lf 11068532865974057410602) (lf 9371720692151699734552) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 128106595147913) (lf 116009886548010) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 765693304540315668) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697059465) (lf 3375457) (lf 114908697059465) (lf 114908697059465)) (node (lf 16308953267) (lf 819749697698054188) (lf 16308953267) (lf 16308953267)) (node (lf 44535523123217) (lf 1004403883382341674) (lf 44535523123217) (lf 44535523123217)) (node (lf 110621361578709332567834702) (lf 1044949473497514064) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 1269787) (lf 1008913529116033048) (lf 1269787) (lf 1269787)) (node (lf 33539064487979) (lf 927843785336537146) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023641) (lf 134155384815676) (lf 2023641) (lf 2023641)) (node (lf 958569) (lf 8560081977201117233194) (lf 958569) (lf 958569)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 1098992666072973372) (lf 7158066364012550996100)) (node (lf 12416508069) (lf 7600743184681767469072) (lf 12416508069) (lf 12416508069)) (node (lf 106115624206496) (lf 950373879711924232) (lf 106115624206496) (lf 106115624206496)) (node (lf 8302034753247350751392) (lf 7674728314962298044424) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11476885643) (lf 3178813) (lf 11476885643) (lf 11476885643)) (node (lf 11879637135) (lf 7822320290746845429784) (lf 11879637135) (lf 11879637135)) (node (lf 7181295691) (lf 129757338665068) (lf 7181295691) (lf 7181295691)) (node (lf 1908841) (lf 882795697656070180) (lf 1908841) (lf 1908841))) (node (node (lf 12013756563) (lf 3244397) (lf 12013756563) (lf 12013756563)) (node (lf 101167016476820) (lf 9371864818334892130348) (lf 101167016476820) (lf 101167016476820)) (node (lf 101553901350691461164236816) (lf 1099000916034355242) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7584211049) (lf 8707628904894762926116) (lf 7584211049) (lf 7584211049))) (node (node (lf 1810581) (lf 1008900885470511148) (lf 1810581) (lf 1810581)) (node (lf 1126002723126591642) (lf 9298077853035035983936) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 5973385241) (lf 1071972723750453328) (lf 5973385241) (lf 5973385241)) (node (lf 17114816699) (lf 8560145027595900534826) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221666949) (lf 3408153) (lf 13221666949) (lf 13221666949)) (node (lf 15637881009) (lf 9297996761853464100880) (lf 15637881009) (lf 15637881009)) (node (lf 8412670172896167502018) (lf 1004399483456716814) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 1098966279539032078) (lf 1925351) (lf 1925351))) (node (node (lf 17043571204103) (lf 3342661) (lf 17043571204103) (lf 17043571204103)) (node (lf 1071961176731369638) (lf 9371720695450234617886) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 14027432133) (lf 122606552842276) (lf 14027432133) (lf 14027432133)) (node (lf 16846282987) (lf 1071950180540858410) (lf 16846282987) (lf 16846282987))) (node (node (lf 1237015) (lf 3424633) (lf 1237015) (lf 1237015)) (node (lf 93696104703966975552176150) (lf 9297996782744185028662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 696403) (lf 1062972119417978928) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 1071946878650122276) (lf 7852679219) (lf 7852679219))) (node (node (lf 10805829785) (lf 1008908582051905594) (lf 10805829785) (lf 10805829785)) (node (lf 69823350956087) (lf 9372081002112122585152) (lf 69823350956087) (lf 69823350956087)) (node (lf 680011) (lf 7674512142180183867400) (lf 680011) (lf 680011)) (node (lf 139104597410012) (lf 936845484885508144) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 1122313) (lf 3326245) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 918813496337596432) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 950356288330924052) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 1044913185855340558) (lf 7315693605) (lf 7315693605))) (node (node (lf 13892706439) (lf 3244369) (lf 13892706439) (lf 13892706439)) (node (lf 12953460909) (lf 7822284265248361283614) (lf 12953460909) (lf 12953460909)) (node (lf 114912858300559) (lf 1004403883113906214) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104127639725) (lf 855785095008075832) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31337759285257) (lf 864780748316999696) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543129) (lf 9372080996614564446262) (lf 4362543129) (lf 4362543129)) (node (lf 134704470204565) (lf 1044951124375568440) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 7674638259462424887334) (lf 16443547861) (lf 16443547861))) (node (node (lf 352291) (lf 1008913531800387648) (lf 352291) (lf 352291)) (node (lf 12953575583) (lf 1008919573745631310) (lf 12953575583) (lf 12953575583)) (node (lf 1663131) (lf 747672308961034248) (lf 1663131) (lf 1663131)) (node (lf 8523849825) (lf 8781695110963702595632) (lf 8523849825) (lf 8523849825))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1044939574134423612) (lf 1204357)) (node (lf 1324114368157466630) (lf 123156241973344) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 4362592305) (lf 1004393985495842824) (lf 4362592305) (lf 4362592305)) (node (lf 778319) (lf 8560117987306438590472) (lf 778319) (lf 778319))) (node (node (lf 1138699) (lf 3195187) (lf 1138699) (lf 1138699)) (node (lf 130303739125925) (lf 9297978751853001097240) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 122607493185586) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927751) (lf 8560081965106489327636) (lf 7449927751) (lf 7449927751))) (node (node (lf 14026940553) (lf 3514795) (lf 14026940553) (lf 14026940553)) (node (lf 133603213631667) (lf 7379562415175108132908) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750395977) (lf 1004407181917274154) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541540430) (lf 1062977066146562152) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1269907) (lf 878304192522305566) (lf 1269907) (lf 1269907)) (node (lf 67624193450027) (lf 9371954898024021098554) (lf 67624193450027) (lf 67624193450027)) (node (lf 1728663) (lf 1044951124778221630) (lf 1728663) (lf 1728663)) (node (lf 860217) (lf 828755793951522858) (lf 860217) (lf 860217)))) (node (node (node (lf 4630585349) (lf 3293455) (lf 1071986461069115452) (lf 4630585349)) (node (lf 11879637129) (lf 9371630615761105649680) (lf 11879637129) (lf 11879637129)) (node (lf 1614019) (lf 1062965519663857672) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 8781587002582412951560) (lf 843877) (lf 843877))) (node (node (lf 1679499) (lf 3211583) (lf 1679499) (lf 1679499)) (node (lf 16040468623) (lf 9298077831044803428376) (lf 16040468623) (lf 16040468623)) (node (lf 13893197963) (lf 950350791846445092) (lf 13893197963) (lf 13893197963)) (node (lf 15638257865) (lf 765703206855852070) (lf 15638257865) (lf 15638257865))) (node (node (lf 46730922074117) (lf 3211631) (lf 46730922074117) (lf 46730922074117)) (node (lf 134152767963284) (lf 9371900847131911159852) (lf 134152767963284) (lf 134152767963284)) (node (lf 114912858284177) (lf 1004403883784994864) (lf 114912858284177) (lf 114912858284177)) (node (lf 7584210993) (lf 7231916400593078714404) (lf 7584210993) (lf 7584210993))) (node (node (lf 10551960982613777399830) (lf 107213927350316) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 68723570860077) (lf 927847083871420480) (lf 68723570860077) (lf 68723570860077)) (node (lf 5973286937) (lf 1071984268823871592) (lf 5973286937) (lf 5973286937)) (node (lf 2072701) (lf 8707800044979138199594) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3522841) (lf 2617319431) (lf 2617319431)) (node (lf 1044936280432230564) (lf 7600923328666862616592) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670172895966150788) (lf 122605076447246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 747675607495917582) (lf 1925315) (lf 1925315))) (node (node (lf 9961593097067841052678) (lf 3457353) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 1071961176328683662) (lf 8264961087021922041886) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 15906480325) (lf 950373881590972452) (lf 15906480325) (lf 15906480325)) (node (lf 15772246187) (lf 96767761154096) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691241495) (lf 3219847) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841239) (lf 8265006136212335362102) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728707) (lf 1099000916437008432) (lf 1728707) (lf 1728707)) (node (lf 16443662515) (lf 8707718976887310499876) (lf 16443662515) (lf 16443662515))) (node (node (lf 123708011454623) (lf 1135014320964337722) (lf 123708011454623) (lf 123708011454623)) (node (lf 69823216705567) (lf 8265069196502723313736) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827037) (lf 828750301493657608) (lf 1827037) (lf 1827037)) (node (lf 115457101795695841518534718) (lf 1098975073886765104) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 40133852274697) (lf 3260711) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 9298113855443775946768) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 122605479100436) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906709733) (lf 8707908115977032499214) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175854089) (lf 3424597) (lf 26939175854089) (lf 26939175854089)) (node (lf 12953460881) (lf 9371810767442782191646) (lf 12953460881) (lf 12953460881)) (node (lf 8781650092566125297862) (lf 1004407181648838694) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 130307497500845) (lf 1062950677867495480) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 84628054252196339615170568) (lf 900827137522073616) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416639129) (lf 7822284280641524072506) (lf 12416639129) (lf 12416639129)) (node (lf 9003002017000365523092) (lf 122608700391484) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040503) (lf 855775192826740774) (lf 1040503) (lf 1040503))) (node (node (lf 1400995) (lf 1144019869408149568) (lf 1400995) (lf 1400995)) (node (lf 105015911309471) (lf 1008922872280514644) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510321741) (lf 6789167505832317108232) (lf 6510321741) (lf 6510321741)) (node (lf 1040449) (lf 9003083061446384140336) (lf 1040449) (lf 1040449))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 936856480001851452) (lf 1204359)) (node (lf 1368199) (lf 138549404860528) (lf 1368199) (lf 1368199)) (node (lf 4362543153) (lf 1004399483054063624) (lf 4362543153) (lf 4362543153)) (node (lf 1827023) (lf 936823494652952584) (lf 1827023) (lf 1827023))) (node (node (lf 9814001136677396004875) (lf 3408183) (lf 9814001136677396004875) (lf 9814001136677396004875)) (node (lf 15906250925) (lf 9297996766251510611992) (lf 15906250925) (lf 15906250925)) (node (lf 8560262142083443769540) (lf 122608298491966) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577798375) (lf 936830091722719252) (lf 16577798375) (lf 16577798375))) (node (node (lf 114910844690577) (lf 3342691) (lf 114910844690577) (lf 114910844690577)) (node (lf 16443187379) (lf 8265006130714777223212) (lf 16443187379) (lf 16443187379)) (node (lf 53331750395921) (lf 1004417077522071594) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718439) (lf 1099008062188847212) (lf 17114718439) (lf 17114718439))) (node (node (lf 10671579275) (lf 1008913529518686238) (lf 10671579275) (lf 10671579275)) (node (lf 105015911211163) (lf 7600959383852160712768) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023623) (lf 1071979319612260414) (lf 2023623) (lf 2023623)) (node (lf 8523833403) (lf 882798990016872490) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1122437) (lf 3522833) (lf 8560172060188781084734) (lf 1122437)) (node (lf 15637733513) (lf 774698308261478416) (lf 15637733513) (lf 15637733513)) (node (lf 46734412161093) (lf 950340894765252622) (lf 46734412161093) (lf 46734412161093)) (node (lf 942183) (lf 6493920524759159963662) (lf 942183) (lf 942183))) (node (node (lf 13758734481) (lf 3375425) (lf 13758734481) (lf 13758734481)) (node (lf 12819193999) (lf 9298113859841822457880) (lf 12819193999) (lf 12819193999)) (node (lf 100344827939109294114947140) (lf 950356289404665892) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976939) (lf 792727003643379754) (lf 7449976939) (lf 7449976939))) (node (node (lf 1243039678253408260) (lf 3482023) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 34638441930791) (lf 1135001672419770412) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709085524113) (lf 1004407182319927344) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129722695729) (lf 9002803831672416895012) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 105014166282383) (lf 927848737836482614) (lf 105014166282383) (lf 105014166282383)) (node (lf 1423205656265465914) (lf 954868681635692608) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 14564368537) (lf 1071986468652433516) (lf 14564368537) (lf 14564368537)) (node (lf 8389500989) (lf 9003074050948594499626) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 9597689991) (lf 9597689991)) (node (lf 1044936280432214152) (lf 9298023783451228373008) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 5302181895) (lf 1004417075643023374) (lf 5302181895) (lf 5302181895)) (node (lf 8929278100447367282850) (lf 792711603769704462) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 113809185431687) (lf 3440973) (lf 113809185431687) (lf 113809185431687)) (node (lf 62125695672337) (lf 7084387480700872769566) (lf 62125695672337) (lf 62125695672337)) (node (lf 61028331806735) (lf 1062965521542905892) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722466349) (lf 1044931881311469616) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 900819988549009462) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 64327672045589) (lf 1062965522482430002) (lf 64327672045589) (lf 64327672045589)) (node (lf 2007157) (lf 8707800041680603316260) (lf 2007157) (lf 2007157))) (node (node (lf 12953329809) (lf 918839888039215168) (lf 12953329809) (lf 12953329809)) (node (lf 11732696719620923932702) (lf 1135017065582559304) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1810587) (lf 1062937482117349384) (lf 1810587) (lf 1810587)) (node (lf 140204310388927) (lf 7674728336952530599984) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 9740205143287027277830) (lf 3195179) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 33538124898341) (lf 9371954874934276915216) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729259970569) (lf 1004417076045676564) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443613413) (lf 792721505279934484) (lf 16443613413) (lf 16443613413))) (node (node (lf 1225023080250851336) (lf 3408215) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 63225878437907) (lf 9298086841542593069086) (lf 63225878437907) (lf 63225878437907)) (node (lf 8781650092016033906830) (lf 1062965521677123622) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1067481769849749676) (lf 114359947362364) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 101715094446217) (lf 79172353941520) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526425) (lf 9371810782835944980538) (lf 12953526425) (lf 12953526425)) (node (lf 680007) (lf 127558314950716) (lf 680007) (lf 680007)) (node (lf 17114783987) (lf 1062940778772791334) (lf 17114783987) (lf 17114783987))) (node (node (lf 1315106069726666786) (lf 1008916280780783688) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 140200551866527) (lf 1135030259722092640) (lf 140200551866527) (lf 140200551866527)) (node (lf 15101305045) (lf 8560054936911655288840) (lf 15101305045) (lf 15101305045)) (node (lf 1024097) (lf 8707718984583891894322) (lf 1024097) (lf 1024097)))))))
set_option maxRecDepth 524288 in
private def p34676 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xefc6f88dfd03de001c31e863f0d2a099c719887f1102092440b881b1c2a21cc44c833d217e084a866c6c31c6d20463e08e3487b7204400843bf9172381c1ed8e15077e432e20c8e1e877f0efc7159109014a07b41df8e2b07b6385400388b91c0e0b0415f8dcb0f9e21c4409888b115e0b948659054877f0f6c70a90cd102621c41df910b1be10efe1df8207000e43fc1198e33117243f470350ff843a2c3a1dfc2331c660f1410383db1c2a001c45c8e070676383c1918e1f1c720efc71a873f08562c8287ec2bd0e6638da868ce1f1c721ef41de50cd814a22bc44580071172381c86590cd0da6415417250cd915e081c00381f304ea0e141dd8e1ea197082c10381f30d9a09d437e87b7000e0e141de8e1e936b068c1d548b783da0cf418147cfa216016471590cd042d0f6e3e786d307b51f3e1178df103da092471980071172381c71b8733040e0ca418d8e1f1c72383c332874f07b61b3471a87c1136a1f3a1edc3db040e0e140f980a504e9205640a801087b70f6c42b48958d061bf21edc3db1039207e0df8ddc903b08bc6f881ed06520c9c71c8dcf0e9e049c18343db845e37c41248e330d2a225c40b887306010f063e083c0860307b410a82170686016471582bf1b95001e45c8e0721fa09dc45c8e0703e630bc70f827b051237f471a80a50d9a09d41c284571c5e001c21990cb1c720cb419483231b9e3854707841903e2049c8688df104660ae415d82bd1c6638ac6e58e3706761ccc1808895112e226c4098817103e222c45b881d05d20f6c06580cf002143460f8833d0602225c40b88732216085471590cd8d320b0471b50cb84ee387c45c8e07051238d413d8dfd0d9a07cc0528275070a30bc22b8e2f000e0efc70a822f04920c6c1938df10946383c6e781ed21a243321dfc0a50d9a07cc13a8385077e204c438889521fe383c1ce8e2b2216432c6f8510b83da0cfc10a82130d32016471b82c31b95432e11990caa1ff07c43a7910b06050efe45c8e070832029436681f304ea0e1445787bd077d001e0008005000e00ec6e7832d06420c9c71c8e0f1c2a1d3c1838897102e21cc3c98e33046637c419e821288af012421b84d708ae1c0c0a6876d21fd442e19d833d1c56442615c8df0a20f437c17451058aba15847179103886e440626b8456888b10cc3388561088943fe21b84570e06434c30485bd0ae943363a78127219a0c1a87ec6831c6a0a2470f50fb92aa22524a3c40f07120eea42bc31b1c1d209e413885690471d8c09e8823128d1f3e35f868f0dca190c495895512311f1e3e385dd0f9d43e670f8e3921ef1ef41e150f580d61692879c43708ad43c61638e2a9267255c4464825904a24ca877c95510e143b640d8874923f190c412891ea1d71b0413250e98df6439e36490e58d9617ca871c74305c9438617290df90e22554445422b8cbe00bc115865f005e1e1c86ec16706c5436e20e82e4a1b321cc86bc95710fd43561c48e1e917308b445c50cd912a204c420813c917322e470f50c1824e0c0245cd0d51c56433471c88b9070e0c8c70748b99be2435471590c11bfa090470a840d067e07b415582a91c6e372c34c8059043621d440d88b90fa60f72860c2411c2a43547158df1067e433471c81ed2182373c1c48245064638cc7078695024e0c0444b881710e6085286ace1f219a38e46f881ed2182373c1208e15054e37f412283231c66383c34a8127067a0e3c1808897102e21cc85782b31b95434e21b80510d12114a868c55d0ac238bc867c43700a21a2422a50cd8482385412290cb8f2638ca424c1ed0429208e4118848a193255443e50c790e643164ab8896a18704646ee50c18356377285fc00b060942f62c88362a17716f485cc60b0ae923264a488c8a16f24bc85ac94910d142ce36b80b104e942c640d891d0c851c162ff85bb0c5d1c0638086470e0942be0f78059042d42b641c90ab92b62162853c67b0d7542962c3885d12a22402807c7fd174d299653290a7214a14642818a7294cb403c8528a690a0e2992807d00f17aa14245ec500f8a4214545e84411a156403c2089004a157105420d9014a1531ff43f588011799429e293851b0a1e2f92852ca6b14de143453150a380ae1a5410b50a184ba095433e86baa13f02c42f9509d8eae19e43b848d7927e235a84dc61d0b8214fc31750998046004c3428454a12f187429984b109f142560ca81c4a0e7187c83950939a8635042d25091a10e1c92847c3af211b1ecc3d8865e8953067c01744a389521634251508b886e15bc3428456a11310dc2678689029a115a843c6d10d9e17ca842c5c50311420e0cb8199005d42064ac88f4898312b4260507f896e13fa83ec6210b4a1f6c2f9507b8b82187429a90710bb618b283cc61f08c612c429884f8a0ef1ea483ac26b075941ce23184fca0e3118c30e853509f141be3d787e4a0db187429d86010c5941ae3d487cc92bb05e41d4c85912b621320c6c861122e25720c1c18d0b22060a1d3c3a90be20e9a834c6c10dc9419e0af819d0399419633c86baa0c7193c3229061817a02ec37f505f8dda1bcc32f505d8dde1bd432f505b8342071a82cc7310e5640c22e4c381031115e62a785790b92159a82bc195038d415671b8e350e5a381a829c0a3014e17ca828c1ef07120992827c1eb0401413633686751ec9) (ReplayFast.packedGroup 6 0x37a40f582b3224930be42b80071bd20e141ce8dfd1c3e09fc8289118913f19fc3e44857a24e215c0038de9185e30cc0cd8e1f051609fc71a8dfd074a30c4861889f00b638540038de903d602940638031009638bc33a910521e343c44385129854a43446fe5121903e446242bd127070a001c6f481eb224237f442b8df1225222ba42bd1211bfa449c1c280071bd207ac11c8e330cd20ac442b8e36a2571b24618512992aa219488c512785e607e470f88b900b63854715840d113e2c441c48dfd22434464432895510e2448245cc007117237a2892d1171b95448e20a8370a243016c8828e14a21b1b0c886511f9c6e372c88ec6c3222d227e44f8df1055e372c1488dfd0132227c6f88e1f055a447288cc0071bd207ac88c511d84ee001c6f481eb1c560e241318881129221a40ff866f053e38d244fc2911bfa09dc02d8e15000e37a444f82b31b96446e02c81eb2236085c31b863d03fe422c88b511b83d621c4439895512ae219443f81ff0c72445a44fc0071bd209dc0f58e2b067e387c44f895510ca44660ff831d03fa19bc71c83911c6922d649d88b4a22f0264133510d8d32443288ac847127621aa889c5ff0ae944460f58214a20b0a941538df1221638aa880c67f21fb18443e450f192aa219410150d58c121f2244fc87110fa227a868c0071bd209fc0f5881104c638dc04c82b71b95432e31e821aa117432443248cd921a2332834d0ef10c94146432895510fa001c6f481eb056a373e86682649863132c26c85f2985b11942534945899217ca45cc27f051637f471a80a50d9a22e2492c0590435227e1c4826504c618f4004821a80b70c7c71c805b049e227a45cc29104e922ce39388b8913f1e3c719476388ce00ba2afc4330ac2110a02dce0700b6157c703805b000e37a415e82b91c6e38ac70f82850e6e1d8a42bc6c310ae099240ec0991039215e440894910d207fa362c0990d89157e6fe8e1f000e37a413c855f10ca255443e86c50132372c16482c51c6e38ac408c6c320a11d8e2af840f10ce24cc17246c5800e37a414281eb04ce2074361838921e238da02dce0700b625544328e1f0abf001c6f48285063a0c7c71c43918cfe001c6f48031007a00e47178dcf086e15bc880431d83d619cc0ff405b9be2381c1b382fd03f2001c6f481eb10e221f418e831f1b9e387c71c8039050a07f44348949125e215c4088dfd115e0e4c1c4839111661ef40038de903d600e40fe886b127625143398c31185a2494133863d0c821b1410a82170ec6016c3bc855f069a175444f8959120d24960038de90ce607ac00482170c7e1a543b18e330ac219dc717804b220922ce0038de90ce6381c1428e350f821d0c8344811800e37a40f58e071c3e0a1401c81fd10d22524497867311661b4c3668811124922ce70f80071bd207ac7038285007207f44348949116624bc33980a504ea0a6471a87c1124a0b04715840f0785249671a8e3720aa22e635f86e490af001c6f481eb1c0e0a146e7803903fa21a44a488b31be20e1445788571bf922be43e887104ca098c31e8009042d215e1c2839d1c56103c1dd481f90d2252445983ba903b07ac13c8262903707ac3348204902f013c8454007800e08cc719822f0f2e3852409c9491249069636386fc834706940d1802e800f215c18d8006877f1d2417240079be2215c1248e330d2a0efc6fe81ef1c1e207443f881710e6085485783431b9638ac00386c3059638da003ce0f1be20efc6fe81ef1172215c1248e330d2a207443f881710e608541a18e2b215e372c10b8053126e21f4409888b1036001c70382cb1c6e1ccc173871301ea137440f80f2903b37c442b82491c661a541df8dfd000e20740f7826504c61904004800d042e431c1834857877e37c46fe81ef000e385442b88af1c1e0cf410a8873102e21fc44b8e1f071e22dc3208264915f0efc6fe81ef1be222e442b8e15219638ac19f821510e2204c4578e070826001c19190d521a1432e45c8e151c0e432c42b83bf1be237f40038e1f064638e487e8e350d821f048868813115e0f0a87ecc3303e622e412e867d21fa1a7436382070dfa444487b86fea22317b43d287dd0cbe1c9421c82cb09f143f671b88b91c0e0efc70a90fd000e37f46f888570d864434409910f911643e2886c1ef10e221f410b90ff8012099a87ec8b9083e381a87cc73705c942fe20c82e490af37c434c8e370c7a0efc6fe81ef000e215c132826721aa026487f8e2a90af385442b8df1077e37f40f7887f102e21cc1098009217e383c19187911c71215e1df8e150c7a37c434c8e37067e38ac6fe81ef000e215c409887d04ce026487f50f78c1a1f2242bce151be20cf47078e1f064638e445790f6903743e440d8856a1ef22e47038419000e43da87cc8b921fa21f440988af1c0e385440d8e0f1c3e1064191800721f143f687e8097077e37c46fe81ef000e098c13390d50c7a1b0c71590af221338dc87fc2cb1b9543f640d8e0f1172001c7038871102622bc18d83231c2a387c20c90f89037025c1df8dfd03de001c40d8873102e21fc131881d871e387a40dc097217e0efc45c8df11bfa07bc0038e07042a42bc19c833d0686372c70a8e2b01ca09241658e331c6e1ccc361826710fa21fc4408813102e206c445893711320b94388840b0fa210241c2881ca17f)) (q (ReplayFast.packedGroup 6 0x451e30e9146a29718843d1878507da1f8a85dc5552175452601f80c6913b256c44e51478b8618c28a2c7192275450e308819b2216450619581b0a27f066c899513d88b623f64ad88fd0b0d44ee3bf87830cbd44e63e487cb0d8e19fc37f513785fa0d3285cc555217144d60a391338c2206c2475c93f11d544c63d187e2a25f01dc0bc50d58eda4352896c37f030544a61bf8430a23f0fcc31187af223e1f8a82dc62307fe416a1fbd08d07ed0fae0ca83eaa24f15642f943f787ea0eac1d6831707ed44963d287c8a243160c0b951198c46446288fc59b0b4644661f2905aa227155488948639186218a888c5f10f9122864a888a090a32544428510d8c22442e3d487c8a21318841f981c70be21f8a6e5c62107e6415a42ccdcb10b144163d687ab0cbd43fe2ac87ab0eb943c631087af07fe1fa2875c5550ae915c62238570a1a319dc37e4eef9dde106476c50cd8aaa15c2865c1e10c61430e363821aa0ab0ea40ba505182a2247271cc7a31c6f180c3e44e338e321c7c32f4e2f80ee1212707c6110f9537c618583aa9b97256c48743eb8c460fac0b281c6922f077430281b0912f16bc2a788969183245c46043f9863e0eaa1fbc2730cbd08561fb816520b505161fc8214828305140a0802e91ef187447b492588c6129a48ec61b079206440db48f78c0a18c247ac489117f23d4457c95911a5226e4a888f6912f159c0ba884f91ea2564427487f8d3a1f8243ec0d1020521d6301863090e321644ad88be8e0b18743824201807a0802434c5bd0c1615ca42bc607088e15ca42ac36f0b7205e240fc4b720e11f3e03d86c590e2255441442158f5e1e143f14205800e37a41028e07115e446410a8e2b040a381c70f840f00b6207a320c91710a90efe20b83be860318dc31c8710843719dc37f405b842a38ac02d88691c1d081610a8e2b00b6383c434805b1c1e081471c874f000e37a433981eb043637f41808df105620abc3e78e371b96026413488811292226448e8307001e215c3214301843637f402d8e0f040a38e43a780071bd2085471581eb06860c0c44d893b10ee220c3208dcb056e38dc36186990601190604c8059219609a210dc05b1c1e081471c874f000e37a410a8e2b03d60aa415282ab1b9637c471b834300b21a6418190c7043508160038de90c82081433086750cde38bc71a86c505261b3426b86fe8d8b190410282151c56016c70780071bd237f41ca887d1b960abc6f88875068622044a486c490eb0854715805b1c1e0e5443a46c58c7607ac362487d842a21f40038de90c8208143348e33019208e416b487d8c82081431b82151c56016c70780071bd207ac15582b1056e37f46f88dcb072a0d0c02c8099043643641344641842a38ac02d8e0f000e37a40f5863d0f9e37c41a186411c6e0aac15b8dfd1b960e5402c821b10e6255c43f8875a1a2387a320c05b1c1e0854715864110d30e1c70f4641800e37a40f587cf1be218f402d8e0f042a38ac1a186c31bfa0aa46e58059043621cc4ab88970c820c0a3e7c2a5056243346fe4205842a38ac02d8e0f040a1f3c1a18df1056238dc42bc68f047238ca3e7c2151c56016c70780071bd207ac3e78e3705560ac415b8dfd1be2372c1ca8059013209a4440894910ea084a3e7c63f042a38ac02d8e0f000e37a40f586991be20a941578dfd1b960e5404c826911022524362c899060508161028e350f9e1b1471b47cf842a38ac02d8e0f000e37a40f582ab05620adc6fe8df11b96215c1a18059110243b410d46c5840a38d410a8e2b00b6383c0038de903d61f3c4ab887f10ae37f415482a51b9637c402c8343043621d44a489390d89215e0f58395050243aa3e7c2051c6a085471589370d8b1f4c3948710872321d43e9894912721c42102c391042a38ac02d8e0f000e37a40f58e1f040a09fc6fe82a9054a372c6f88059068643c410d420580b6383c0038de9042a38ac1c381eb040a21944aa887110fa09948948dfd1be20aa41a189251b950c0610d800904d108560038de903d608546f882ad05720b1c1628e071bfa38dc6e58279223a22044a488692231085670f82151bfa001c6f4827f042a41446fe421580b6383c0038de9054e0b047038e370d320c04438895510ca22bc88c405b800e37a40f5805b1c2a215c88c886512aa21c43628df1042a38ac82a8dfd057e1f3c6e55055842a38ac3628df110ae414688c886512aa001c6f4910d2236442210ac6c51be2215c88c886512aa21f4438805b1c2a001c6f481eb067e442c10a82131bfa18f487f4dcf808e00ba362c6c51c56215c88c886512aa21f40038de903d60ae416382c5223e37f242bc8571c0e001c6f488af850a387a362c05b1c2a215c7038413115e001c6f481f903d61b146fe82bd185e38d482a866f050e0b9449981fe985f1b34052829904e91b1602d8e1510ae381c20980071bd209e488c886510ce25544ab887d111a0b9461782c91b961b1470f4c2f9c0e1cdc71b49339266219a457c05b1c2a001c6f488571c0e0e144578e2b0826387c142912091730cfc34c9110915f0e140038de910ae381c0f5839d1bfa09e488c886512aa21f46e780071bd2215c7038dfd04f24464432895503d60b1c4578df0815f02bc2f9485783f230bc42b88b91c3d215e42b82a71bfa4464432895510fa215c15a90cd000e) (q (ReplayFast.packedGroup 6 0x2c642fc854f164212b406891e716221ea48ed91aaa3cf186c0c881b510b623fc3cd879f23b62c928f2c19b0f5247528f1d17f22ae2c842808955147a2a2c29d8533162e2c6c03b85b708b61acc24388d1215623948ef81d51595478602f8094a3bf054449ec0d1127947763d787e2a3b71f8c3f083c50e0e06ec27391d991d6217a8ebd1670be547563e587c90be619fc36586fea3a7134c06351d18db213128e7c43d239b1abc25251bf89b6012c22a484f8d0a1f1a0b8c84f02e10c3e3c0830f0eb945fe5908a8b22ae2c8c30185b912aa28f48df8b190a4242243168b1d0b8217e458b80770d6610fc8cd84890f2245fc46c51cb84e20eb28e4d053018d46fe545915703aa2b2c0a88b211646180c2dc8955147a1fcc836862d164a2c5c2c787a3237e01dc3f183c50376217442891af08062c328e3c919124545fe413917ea37f03248df51c5874a17ca8e1c67920ca47063288770a37f034458d84b10e4613ea8cdc489117f22fc2b1416182c2466a8dec85d11d224f28ddd13b0fc146e601f80c7003a02528dbc5bd0ae946d684384f3097146ce23184f8a36302dc01751af82aa0db40bc51ad88b613928c9c67f0df925564aa8501232524fe0b3893ea34b10fc2b284bf11c3238447c4955a326455c5458955234945be2fc843f22de15928d5c7f3164946a60a68770a34b2c8429f8b170d6614e458d853d16462c5c58c91a5163a469e2dd9162a34b116c2db85f9087e120c46988dd09812c8e5918b20915f120c45784be9253181449451a392a206da8d0c15f005d467e2c89094a33b2c5c2e08634a3370c3409851998d0a114a8cbc4b109ed46563018632a32725548ab91918c0a18ca8c7d04f12660baa8c6c5d309c9462e0ca9132a313066c0d8518782be04c28c2c57721a60cda8c1c7a30fc92c8e3fe8b2292a30f144a89151164945f630191178b8218b24a8c3c507ae254458850dd8cf6114a865c21d06c5430611190dca11317fc2dd862c92b71acc24449598f461f824abc4ad09c525560f0915692a308744a7c30b06b52526300862c928f082c10490f2928717fc3184041808201142b9494180ca169249fc161005d24f630b917c92771b1c37f44578542115a49ac27b128d24b60249088840319d410049298c3a432a459c6631165246e0f6911683e307c486041b98c3606e2109c1ed04250c260f88308860b07c4182430383e20c0a183c1f1060d085e0f6821684cf07bc133426383de098a132c1ef04c909a60f78268888310cc22044438866110a2b4c54f0ad107fe0f581fe89cb185c27245678a9e159a2b1c54f0ac506f630d81bc836b186c0da41bb8c3606ea3ebc6190fad13ae30b84ea89d3185c27444e38c2e138a273c61709cd080e0f5820283fb07ac0fe401192920042422c949108920b64a4882c91532524454490592ae241240ac9571029231e4ab88c69163255c458484392ae210a433c95710cd24664ab892c91c324fc470483d927e20f23a8c9510ea120ce4a88832921b25444a7490792b2241a47fc95911fd027e4ac809e91bb256446e488792b2221a480c95b120122f645e893c921722f449448cf917a233a478c90d11e120de4868836905f243441748bb927622ea455c93b1155211e49d88468c87255432143db92aa0f6a484c955126920d64aa88348ea3250c3a8490792821d42321c9190c85241648d86428bab242c2ea490392121752480c9050ba923fe48385d48b0f240c2c348339202161a40cc8ff0b0d027e419809e8023206400851818d2a08660f682188c4f055c0dbc61b036d18562d986078c2a189a2b8c5bd0c0e15c243fc62110fd372e0e98dca90d3155443448758c4221d2222c03b088944760f7911ca12b188c84a506f8c4241ba83fc61f20fd113e21b844e88ab10dc22a475d8ab21d72098c55b026118ce30e86328c631874318462f8c3a18ba316c61d0c5915de2aa85768ae715542b944b9887612e2228c43708a1114e21b845289f3187c27c46358c3a18d2236c43908d909d60fb827489f7187c27d44f78c3e13da27ec61f09f913fe30f84fe8fd318843f447e18c421f823f2c6210fc937a60038de8863307e418c41cb8c46072a82bc62320ad071631181c4838f188c0e341c98c4607223f1c6210fc51f9e31087e6a2e317048b843eb83a60faa87fc77f21fd30be0fb8c2ea16707dc859506d8b8241b2833c62320cd45fe0ea917f02f1073631181cca2ff0544565517d836a174c2725157a2ae2c7a8bdc15506a121fe3c1887e8aeb182c2aa814d0ae945e68998143029645de059802ea2eb187c23185a4a2e715846aa51718c3a180429d862e890b116c2608485115f22bc46e516f917e120a8b6c4b122d7180429984daa2d3186c0a881b6a2b71fdc8ad51678f4e1e9432f51658bbe23562f887cc9183254446a486190c2230421051638c3a21d244cc949113145863578798a2bf239446845658a9e15928aec6c72275456e4058b40a2b307cc19848218022243441041458c420512429c8d710a5230e2938fe6907f230c41f48e592b623922bec75f0f3105ee3fb8a4082e305ec2be81708ae315542b848578aaa215a8abc8091641455630687caa2a712c42f9435d8d66120a1adc35b0b460d728a8c7852263188489845758eda15d210ac6230429453e06e8120a29b05741bb8147030d) (ReplayFast.packedGroup 6 0x147c2948ab4945b28cc28e8a2ca4f3139c93bc5cb0c0d03b63f287e70f064412073c0ed01ce00ba916c3c50e0e41ba429d22d1221173e42f88eb10ba186c2e744898b721acc03b817910a612222e7c0d108b620cc2e784e4a4eb1c8c8375273a0ba1f2a938c5dd0bbe0eb2937c2210d5912de25b802e90af16f442b526d82aa21444508175069a04cc17e8130a4d71b2c25c52698c9e1aea933c047009615ca932c67704b112a692981cb0392058c2545263a2761f9a06cc0d901ba00ba930d105228b1f8c8a287e4a4bf1ad492ec90b10dd496e2f684daa4b306840e448598b221684252461590b2185292bc6e11e0545de05c9176a317074c8c5525591c211028c3c19d230d494e0af9056a4a306540d8524f83be10ba926c60d0df21f2a925c6b500f649264178926a48f13c42a35245895a139a921c7f510122b22562cac50fe62b0a920ca7b0fe629fa91fc26b074d48f62f687e4a343058c8d052378c0248da884c5ad0b6a2aba4a8c9510c62163c2c89108a47748fc91e49518bbe17741f98951247548fe3f587f3150148f654287fd150548ee1f987e2a27b185c89e523991821e3c24145878906235c2c352378a7a18ca91ac6550dfd46960cb84b90be513162fc843f09892c4622d8b10a2df09d416187ad0fd12aee13c8287050a3e924a6c27f05023f4a23bcb950fe62e5a238c5b1157505de2a7847111e623ec84088fd104e25340bb84770f3141560a8905522d1254e02790f28af3038c09045698bf212b48b7873b234911c62a785790ad248d40bb884d104e23f44a98470a46b11cc23f88fd12961e62588c07716212aee2d685b91575159e2fc8566a4671a8434f85a4a45f48bc27c52318a3223d2917c2cb09ed48b646e84c2a4572da43f98b66a42719e4909522990122c22913c15502e9159621f8564a44b1ddc3bc8b68a34f10fc8d3522387c641d2910d0d71119479e0cd91e6a43f2164900521d8f921f2c376867f2275005600a8094a43716ac8d25219815600ba909c6770f8d22563668894935f01cc0f189aea40f176c31649af935e01cc9039213242f2ce43fa8b40a42b2274426521387e226cc4db91eea42347b430887a30f9619fc310819b07ce41bc1d691310d8e07dc2ca913b241f10ec2f9520d80de128a905c6870ee148261be825ca40f26bc903447188e21e62903cb390ffe2cfa902c3e90855480e1f1842aa40317d430349af80e6078c4d751ff887e407a8fec5a3039947ee10e90c106b60c5401751b186660cdc186820923612cf688287e0935f01cc8ab8809135e26c63f98b3c935f26bc4d883f123dd47d61f091f4a3f3087412b51f78112023401751f583361ea46f851f38d6e1ae432f51f1843e09528f7d1ed0f4618443e5867f226245743f251ed8f4643f28f5c6c70cbd47a6179842aa3571e1438e91aaa3cf1ebc1d5495581a2255427351e384e60eb28ddc0d1036946ae1f691050fc546760c8919ca25712cc30784db034e44aa8abc8090ffa2cea470c8cf10dd01ce8ab80730b8623dc03981dd22ad13162b188e10989469e2fc84c111c2158a8d1c79d12012b2e56581b4a2ff1a14227515f8f5e1fa284ec46309ed2c9602584509647012c590c68508a9255e22d895681bf037c01740eb839a039607280eb005d235630888d4963f1e4c77b48d591aa44ca49ec60f210606c23aec45b1279023e0478182862f0c5c3ae4b1d8d1243ca58dc51f0c0d2c66197909d066d2c5e47589149597160c2724a8b8942129c33d8a3d809643ca313c3d30322189a4aac5d30369250e2dd894289c7018c12b44ab8f521f2a202c59f09fd071e20281c680e701cc2dc8a8a80e7455c2558073234e2c8a255cb1d16422c8c8ab91a3162e1acc5458955147a01dc58f8611095617c42718b19087e17e48cd875f0f91138e54584ab032a2b2c0a885f1031e2c840398b2322ae468c58b86b312aa28f403b8b1f0c2246ac2c787f30c662c9429987e316360f1422d81b7090e235c42f44ab964201cc591915723462c5c3598a8b12aa28f403b861d163e18448bf88f5163246ac2c4858f0fe618cc59285330f461f8458d85f30e0e116c255848722be138a47ac43f0bf223d42b251ab80e6458c59151a380e62c8c308845ea33b0f5c8b4517f964601cc0999132a243012c2294b1f8a0201cc4aa8a3d0a52149c8ce8b1e962305440688173161b21448de49ab81da42524d4c0a1018d25462d181c691b3116c06891bd1182121a314c489090e1584890445f8b8218c222ec4b323750e6611287870d59027e022809480e701cc58e8b2322fe455c315857480e7455c0ea91a30b2a478c58c8a8b0b722c8c8bf91570c521874590850112aa28f4565815123ca2c440c88073163614d458b8077087e1acc24488d111b242ac41381b702f246bc1b38951161901ce56591570c3a45fc3148b2323c6468c2ca895523ca2c440c88a8b02a2186c3b98b190bf2153c2dc8501147a26ac4d484ad01a206d442d885d10be23fc42888a1106623ac3cd879f08ba117c2738b250e0e1e143f28b0d078a0db48d78351069a05d40398217024e0e64439809f1029468e8ab81d523c62c642fc8a8b0b722c8c8bf9157164214044aa8a3d159605448d58b1b0a6a2c5c03b843f0d6612248cd88d111b21d7c8558827221a05e48d78b1106ce2c340c891a2a357)))) (q (q (ReplayFast.packedGroup 6 0xa646a7866f03fe219487782bf05720b046278ceb1aa60f0602c893484c717942f183c520ea098a1c5c37d04ad098e131829107150e3602c82128717098c1a582771a760a646a7866f03fe219443590ef116a0e2c675838d067e34dc27083431a660c7c1e08d5689c3188431183d507a60f1c1be8af6871b2124109869900b2354c1618c4e871709dc14c8d4f0cde07fc432886f104a07ac30f86210c460af415d8d53189e0874521838b071a2c041ea8ad4871b187c31083d707a62d921c5c62109be13846a3838b07ae0f4c0688c95023629221c5cc091a760f1413b86210c460e2c56e83c7259d0e2e1c6838707161afc309862307aa1f543868709132a190c37386e50bfa1f043a88902948719bc0ff886f104a21b441786210c46290c3e98ae6920f241c40c4a438c4232546428b4701a2290c1ec8a50968f187c3108b9307b22d1a642c6bf0cde187c30e80f50226046c60f8d47006a015403d872b09be1b9c28b8b8c84c70d2c103827705da34ec1518d09071222c443290ef219220446a9826504c618f40048099042e313c1648cea916307ac2cc859b0b3a162c10081fd063a424c01c8d5709ae205c63847bf83d609dc10081fd03fe00d401c86690ce619bc458829f0dd330e46428dc31b4a15bc95642f185e209dc30f861d1a260a7c693866f0d7e07fc43788250f7e1ba437284bb0e56151c68f4c1580b2085a458c29f1b690d2e1038c1511620d2c6718cdd19720b6415147ef8c4218745e68bcb0fde2f1265cc69d0c3e18843638724869732f413b861f0c3a1b0c661840b05de333c1518cc119aa334465c8c4501320d2c07a8cc69973102c361861f0c4602841628cb90d3243e407a80f300a6436410b50f986960b8c00492b699ab1c1c30f8623078a204416982cf21920284034888b01e603d41714cc39986335466ec2ed19813356383861f0c460b6416982cf014201a496880f2998732f413b86210c46337466090f9199e33541c2838f08120d5466150f984ee32f466e8cb90d32330413b86210c46333c66a8385083a102419c884921b343bc8874cdd855a436434c8cb899ab32f4361827704ca43244458ccf083a43e2663c0fb251e336249ac699042d22c61038cdd182a32f413b920119c20a7c6678cc119aa322c663842319a20efc49a88b11119331e3cb8cc68de31bc432f4cd5840e338466a82070c3a188c05d838103d2322a66ac29f018202ec05a80c51982333c663841919ba187c30e862304ae097c10f80f3188a322c0f4817d01260cdc2a1867f19b2114c07d92db19a94b7605080f2a5b711e452952018db248028fcc37523f14b561ba90caa4030bb415150d9855a0ad41598cb919c6311485790d922393056103827705320a446678ce1198248041378c150532337414892d519814b6602c92d78d2a085a96acce10e7e333c2f1861d0bae1f2c3df92d38fea2ffa60acc1519720af415c8ce30fa6334260ac61f0c42305462292d319c61a7439252d38e5a1a649694c15814a187c31182bf05863344671840f0e5a1a64172888f21da085c029805701e6041460a52d380b2085c877888b21b54b460838c8aa403081c1488cc10532338466780a504ee166c310859d0c4609ac90092d119c60b0415e8cd11972103c57b837d06c6331c19f8adca5a318843118ccf04ee1afc39692d319720ae4668840f259f4a2457b52019982338466780a50c3e18849008b9325a2338c35f872d25a632e415d8c4501a2137c64592cf14a14b4e30f862325a54b4630f86211726330416082c3057a3344622840f01a22dfc6458a5106fa044c12a520199c2333c30f859b0c4216749688ce305820b0c15e8cd1188a32e41e9840f00b2084c877888b05c603445dd920116c94b46052861f0c461afc39692d119724b4e34c871112722424876888b042e0b9c029805901ea03cc62252d18c3e188415c82bb043a334462283d316ca322c06884df14924b3e08d8cd8a4030dcc1b145a98b5248022c2c5851b354b36416888ea597085c964c6b5258f242c43d52c580be03ca95ec5e50bae06c22c2cdbf058e34021a5d2bd05c50d261a5858506914b0e01a904ea58342dc37352bf892a434a95ed22104cd4aee02c869525730b9c95bd0df042d4ad622d850b09c94ac69588bd50a162f925e8c51d17a14ace283850d17a52f46288852317a14ac6282851717b14abe27b84ff021e152a8ebc60d23ad4ab624b867b008a1152262c5ab09894aae022867b092e114a954c6cd0d060a5c37f4f199e3a3b8c39f8f18a3df18448f752a386320cd2950c1490ae547be3d18621254647bc21d91310b2a4a842f952a786fa10b2952c46f0d754a8e94486590c9a1e8c95186ff1c1d4a8e3d1860d0f9644c42ca862118624a861be81a70859213e340884ea53f4a7c7d18f4b04f23f4294fd29f04f60a14796529f9e7609fc7c7529d8c1a1bcc3e5529b866e4a660958318a52f045c2a352958212047427c529386fa47a2948c7a31c1d4a3e2698546a51b0084011913a9e6b3e2c79a827f1f954a2e945928d1eae0a247a2528d850a0a1c80c528b9e6a3f741458fcaa5130df4943c2f908554a1650c89ff0a1a2832941c37d08554a069408395070e3e8a940d017071e3eba90fc5a9243d49fe299862ca4fb07948b1408b8116021c017527b8032006c89d4a2d945a) (ReplayFast.packedGroup 6 0x1bc16c81eb04ee0a8c178831d06aa32e412c43558c3e188430e86231b16340c02b8213042e0ce431e8265070a0e246cf840908160b8c07a80fd07250c7630f8623063a028403480f301ea0b2416282e31b16103c6cf431d8c42188c1bb8d8b18ca03dc40e82e3070a0e3c1c4840b1ac2367c1aa840885e3344c6958cb91a46428c67382c70592345c625840f01ee0b8a006c00504c60b641a58207001a0a8c13b82f11a56362c61d831d04ee0274632911b1a06187c310861d0c4608fc6dc866903fe219443390c9111a20741c2838f071235846cf83550812102c172874b07274a3c6d8409d8c3e188c04e42f18c3e188c65c82f11a4630d41c9809d18c10e4e65c911b06ee33f2178c66903fe219443390c9111a0bc460d8c250726302c88d881d182e0e241638c28872718741c9874b040a134c085924687270b9420782cb18510bc630f862306ee0e5c178809d81420272178c66903fe219c44682f107260b921cbc61f0c3a134c94b42f18cd207fc433888d05e20b9c1c9c74b1a3e317c88d8cfa86ef1b1c30f86210d521c92178c0f5072d003614c800504c60d2c13b82f110ce223413b800d01ea0b9c178886521de02fc61d831d822632ca006c2770c3e187400682e505e2219487780bf187636fc39f87451b7236c424d8548817f187c31086d3057a1c94161868d0d3a02fc39f8c63182a340205fccfd182a3182018c61f0c42361c6c5873f0da61c9434e8d7e801b003420582770c42188c135803105e21064432837709c243bc15f84090582319419c838c8063362c1608d72801b102c30e8623081e026c1c98c24800b098c1a582770c3e188c2c28005053202940068031017e0b9418e80f3057e017c614840f18490c761a582630b0a09dc0028299001a00c405f82e508161874311826b063a1ba431d840f01360e4e1c98c9c8c7702fc172840b0d2e18ea374c40b184a103c34bc41906ed02fe39680bf187118ee67982b91ae50c7618e906905e100c607a803105ce1cb461c43778c42187431184e1057210246778c8d06ee07a2270c61d0c46327c61483931acd0c7638382d90c42188c10786990782212416a8c6306721cb4204840b05c90bc60f5820103fa07fc18e80390cd219bc1784397872e315c07d8d7a872f102c30e862308320e5c07d8c410726314a1cbc61d0c46329c6b68393830207a2018c0f5022e00c417340bf8c3e187439687330062152424d8db48137103c2098d64801b0a642c28277001a00c417282e701ee03f462f8d7b081e0afc6ca40318e721cb46d6400d84ee00d40fe886d105e0a642c2800d08de031401880f502160b9c03d872d00aa318a018c61f0c3a151a006c0c5072500161a582630b0a0b64103827705460014432886d21de432448488cd105e00340188675007a026c05f839708f61384269839289c3347c6bd86c3223a20441338c5f1b2a002449a82c519f50e5e30f8623088212ec1c9839701ea03dc07e8c5f014203cc0298069126a33ea1cbc2e700f61ce40048d1f0d86099a1c9c61f0c3a150205fc06f0c3e166430e858b08de1284269854701ea046c085807b00aa310204dc277006200f433a86d90b0a02fc23788b1013502fe13b8397088218ec39c839309a602fc270463b84ee187c30e82e701ea184c270850f0a4a2fba309c61f0c3a134c2a144e18c3e188c27043978c3e187431184bb07260b9c07a8543072e138668f8c330d8644741338c5f012e4b121cbc61f0c3a147c284851b17ad0e4e30f861d0c461ce42a08d1f18661b0c88e826718be025c04ec1052589026e018846f088611042a785f90c261384361911d04ca099c004809d013624d431d87390986236c4808397072635cc62b82c519e518ee30982e70c76130c46d88e512021e7c38a87110d2e139231dc61f0c3a147c2848bee89c3344c60d8d230936347c39c82e50832094c68740318c761b0c68d400d800a012c26b86812206114c237800d116200c2002c1fd000a07fa018c6810096135c22980310d86440c432886b2192211c133800309c20534374400d88de22c401886c3006a003484581fc8063348c3868030916319a4399868f24be07fa006c46f006a07f4435886d10de211c417890b001a19a43eac7330f7f1a3c35a400d801a348c386c4931a3e1ce407e82e6801b11bc2ae8267001a002403d80fd029a32042498c7e8c77346c6bb911d04ce204462d80091b2624d41628cf889c3012c26b910308a6157400680319836125c691400d84ce003409e40058ce619a433a863b0c7219840188003000a00d401c84e104ce220444c870d1aee31ec6d383251aba0e3c183470d89ae114c37488171b764aac61e46e9981a125c640458583d609dc447888b216a432410081fd03fe000c01a80390cc218e433486730cde0bc414c826709c3346c6368d2f09ae15bc4a942f18dd236d2131c4e105220d2c27087bf10ca4324131827705e21f542c2911b0e1a316415b8d9e8e1b0ad41598c648b0b161438647d59a2e0ad4695458584ee026413386c1053e1612178c7bf10ca4324877827705e21b0c88e8267001224d4386c70d05660ab4623470d98b20abc67b44e184c60d2c10382771a7e13841518d091162219487790c90e1a354c16382cb19d6446c627470d8d8644741338c4f00120b1449a8cea89c3098c69f834b04ee)) (q (ReplayFast.packedGroup 6 0x2ec22f0c09b0bca18742ce877b07b21fd44f68aa5005e16e493689ff10ba30345bc4457987a33621c9c09b0bca1664310861d0b3a188c0f9820908ae0e4c1c0831b064e08bc12381e90262041c059806d14a10e4e104820b000a026c03980bf0bc21fb445b8323120630e469d8d1304fa361c8818915072530e66208d091a5e31b41448d27220630e468d4c4184f60a0c6388d571a9e440c61c8d428fdb115c2f08209000a17943108623014a311c3f684091882058462d47ed988e0014617809b00e602fc1af83230bc6175c3e687ec988f115c2f0820903e627fc04d86210c3a02946208a5194a200ba620c61d0b3a188c2c58c3503d2021c0c44c358226041c63d48b78bc617941d78005013601cc05f859b0c421674311835f186a0d8420445e18356115e1058005013601cc05f85e1192a327413d8289192232bc3668c2f08ae0e146238c99257a0c841968c9706be32d415c82c1057e1d3c6468cb3188222dc86383c0988f328c04d85d70b160c9c1948c670ae632d461cc56107250d7e2f285e307560d7a61ac005013601cc05f85e50bc6188431183af06be0874204435f8b3616741af870d1a7e30e46b9491598ee363c2b08d768727188430e8bc30fea2ef21aaccd91a3e09fc6bd40bf85e602fc04d861d0fea1fcc5e240bf85e602fc04d8393122a0a9c62c83550232327a48ac393000a026c0398c3506aa24546254c358c42187c5dd861d19022f2248ac6210c3e2eec30e8bc905ea29841aa851318ae317c141839718c50e4e002809b00e602fc2f285e30c42175c15982a91a2e35cc1d6827f16fe33441c783b71ab62f3c19187c8817f17942f183c507260aa405f439381361884179861f07262eec30e8bc90c462bdc61a82d9000a175c2c58c65190a322c5308513188e317c34b80a5020220f448a85a91786499c2b984cf018d322e64281191881321604d82f30726188430f8bbb0c3a2f241aa8c81979a144408c811d194d319604d8c3505e60e4c6258355023232421c9c2f30726188c30e809b0fea2bc21c9c2f3078a026c30e83d718ca26541c94c6587b20f142f285e30e1a0eb415582a916b218741ec8b570c3e2d543848511196631946d880d1023e2912623c9530552324261ac3c50bca178c13080bf875a02fa1cbc61f0c3a4a3a1c9c7f516f10d5630f86210c462bdc5dd80d114c102fe1e2859b0b3a0bcc05f409b86aa0e5c1aa809b0725307e163825c982307e40fb83ae81370d5404d840b0c3a1674311858b023207a434b89ff0312090c19781f9186927ee64a8c9d050a322a270c05925710d566088381081618743118c47013630442f285e30b32175c2c580bd016602e427081ab0226046c08389ff18f60d543e490d5063e1dac87983af094207dc0178c81183e27ec6a3841d1af5307e60f841d184932062cc859b0b3a162c849841d1aed31fe0f690a293f711ec4fd4c7b8b32167463cc21f00d927fe2f2859d062204c24fdc61f0c3a27f44fd850513fd30461c0840b0c3a188c127824d046a090417a81e9191a322c6088cab03da00d433490a318c341a41014c17982e0eaa61ecd47050a35ea04dc40b0c46188404d8c3d06ea102262dc1f704ea195c0174c5384f2333a623c1e909c130f631186210816026c204859b0b3a08741b081f9061a0e4c17a8397186b102c30f861d0b3a188c2c5869703d206240498549187a299405b8c35101a4a1261ecd7b083635b261ac40b0c3a1674311858b0d2e07a40458188903b361c69d8287199d026e205859b0b3a026c6b980bf8e1a30d4865409b813602fc40e8c9e817f026c2058c35193d026e205861d0c46026c61a838103d2046405f4c39851209ec61c4c3586ea1c3204dc40b0b3618742ce86230b16026c08c81e90d2e05ac0c48c350e1a30ee11b8362986b026c2cd859d046e09441b18d99048631e46688337065e00e43ab83190cd2048c10191150271026e04d8c34981330241014c399b3630bc68b4c359ae634fc20c8d6698670afc1d74c298d86099260dc6970311305e15383ae981b06448b44c0b908620aa604c82f10d92d9632786fe968f137c41a80d296030ca43e447f989be29ca3f6c7ed0c4218745e38bcf0ff22f2a56ac2b908551ba6310861d14a10e4e374839295a3051c0c44a5193f21fd44f74a4980c6017c168495381a23102386c6210c461c344a9834b04cf099c57b49538e1a18843118ad316ba1fbe1eb8b448fdb1edc310861d0fda254c3f788071801254e310861d100a254a3f6c7b70fda1fc43f74a438d7e1b9a4cac5e50bc637c24a9c8031791240e2eb858b06420c8c8754901a0d20f0204dc09b1a76103469b481d881a3262386c6230e1a20461e883cf07962b42386c6210c461c345a883c915b91c363108623078e0f3457340bf817e34fa374c41b083a34da34bc61d0c46051c0f4463b8bca178c31086230812161613583ae89c3327420e8c94872f327420d8c988727359420f8d3a86970f641ea8ade85e3015c49a426787a62dfa131c33f109100c6433888d05cd003604c8266800b081c1a58263000a003413b803503fa219487790c910ce2234178829900610dde02b821886ab188430e87f7063b20344008c02817f10746b94031817e0b8c173841d006102fe07b80bf05860afc6c58dbf1b3e103c87140bf98ca315c05f90da85e3) (q (ReplayFast.packedGroup 6 0x37a6cfc60b1a5742ec6954d9b8cfe1dc26ccc46b09fd36563d187ca9b27182c2f94d8f895a35ea6c5c6d9098935fe3b084c49af703448ed4d7781560b526b9c0ef005d35b630585769acf0f9c83744e389c6097a6b2c58f2179138e271809482c3065c0b04d61840e47e26aec6e10985356e3bb8b6c9aaf10f4357920c8253065482b81c9014204a26a9d1b706aa128a69fc58f23b934de0ed8147225930ee61d84289a6713ec27f84630a9534be31087af213e0eb2695d0d30aed349e0f9832e9a47145c5344d1ba10645e25a8c611029a1db48c24ae784460972552c3cd07922d42408c811154a2b9a492c5c10a6a249268bcce71a13181430e8d089a2712b406881b523b213922c2c19b0f521612687c6050f461f2c87e86ef0dea1d9c89d8e330fc134261fe91e50b2a4772681c19b07ea41da42ac3c902a230341d488549a030fd44a74cfd8dbe1b845cc45738c0a16ec2b94cfb8806454267cc5bb0ae933de79e894d1f2133be8048f9b071e3fe2675cfbf207209fc7b34ce787fa1ebc670426d85da087449f826d0599338e6a68db30e6636f2670c19b20e933767388e5504fe397266cc375040e09521c3c3871f623ffc1c79018870f33647d283871f2933661ca83891ff9335621c85570b493346012855b2349333e31085550c121e8c8294cc785620ab43f44cc382b604c2660cfcd1e6e0a2c7f14c7988ce31e265ecfcd1fae158474a4add88ce01b2552c3c915b916fe25384a10cf643ca0a4caa50c1616fc0a4868524ce114a538c19703f20c6432d9082917f148428e850714e1120e2a785f911fd020645f848280ff01fc000808091eb146435988f4996b06448d1408f8702023a659c337065e1d5c18c4caf81d241fa138c27104d6031a655c381030505260a490b89947474446a4c9f8f46101c3f14c9da266050c6e74c99829a06c22b2c5372365100630285bb029a43aa0b2c1650802415a0b1c5f90ac904a60b18129005d2b761e383cb15b9325e055916e992b16ac91848f58b5623d2633c5b918cd22de36688b686970f3c1a54c8d97a24ac2645c5112565253613c894c8ea316e48d745538aa61d4234bc6050d2d15be342856e990b180493f4c818b7244220e3c165038d08060f5820098f7181463646138b76184a04dc1dd013525462e1927c83af075c4a84c778f524352638c31321fd12de27e84fb08d612da112c30b0416082411240ad8be602b48da4c6d83c2426a633c77906da1e62632c4370c1615ce0a6857298c71ffc40689f4881f3bbc206840f1da9317e0ef8c5985ee10c2503c7f5144926e67db8fe904f640aa4d6c9ad1372281c36f8a2098af0fc421749ad935a1b6c37089b6935b281436e89ac954b182c5524c53886e10ec8b54c4f8b7617fc8664c4b887610e429c80e309f1311e21b84390b8214fc04884a0988b18043184c418f6a17ca61ec61f103930e68228fe70e5a411a61ac6570c96418260dc7c90be206c25bcc5f10f952d5e177920496a717c42ee81df03610e7e1cf85f295e3146c26249538c42155c21c878512a52076308843b0aae2072576c7a90be52a962df92a090a717dc28284ad10a616a2528c50323fd27fe3f6865e935f0fb421649958c1615ca4a9c15d0b49245690f81b69207184440e48b785261bfa40ec7a9033617ca3f6c80b10121fcc3fe8a1d13de286c386c3f123dd1ba64f0843f13d508961ad8223044a068c84683aa8d2f14e40f086328c2717fc2b9456f8ade11522f0c3fd23b90e4e34e86cf0cbd026e3029146800b0e4c04e80bf086200142f0809b135d17861c9809d017e062c2eb859d0855175e2eb85e11a260a1465e45e184f6314a2ebcd3b198209fc684459d87c630ba1c9c37d01390d7e009801d018d062e40e818b050a0a2c6a7418b99820a24670409d831602721aac04b0d02440a0c5c0bf000a026c039839306aa34ec660827f051634240c58d4e86ab001404d807307260d54667827b051232f40c58ce086ab02fc002809b00e60e4c1428279103a344c0c5cc2f07ea265204ec5e1017e001404d807307261c3434b83550316024c04e861f0c3a02dc2a184570fda1fd452d8bab0a362e8a0c5c59d0b16306c0c543558c3a188c48a409d817e001404d807307261c341af88b7073a1a5c18881f90bc2179430e859d0c46175c2c5809d04aa087c374802f008e06240f481b0813b07e41c98005013601cc05f861f0c3a188c01f809d120600bc4f289ef133625cc4a9851301a207a41aa8c4f188a024c3098aba92070e4c002809b00e602fc30e862314a122de05f8005013601cc1c9870d0d2e0d7c189831103f217842f285e30c3a188c4ff83ad116e02941398903007e00bc528c087122b07a44fd490384be0954351821f0cbe00bc33c8047066d1c36310862308121c344ff4697813602e434b835f03f20c4405986e9005d22de310862313f2266c1ec89bc8d2f17841c980bf010647c21afc5e10726001404d8073017e0cbc45b835f0572095434b811313f51a5e1c98005013601cc05f869713f517861c98005013601cc05f89fb07020d9c1c98005013601cc05f861d0c4607a40d580b9023602f405986e908ae1fb44818915186a17824ffccd11ae60a1469f49158c3e18745aa8b570a0a2d4a481c61f0c3a188c5768af10a0a2baa3f6c61f0c4218745e48bbb0a0a) (ReplayFast.packedGroup 6 0x145c5418b9b07322db41bcc3e906f247a21ccc19102a21fd440483d30c4e245442e8bfd10a246dc3a8807717c10d3e0b981db0c22145c3fa88090b62174c5128a2315922a0c5fa81510a260344272818f0b9a06443038b9b121e244c3d4910d2156227447288510f9606ec8ef875d12aa19fc1e284590b022f8438383ab075a1d5c36691f30cbe0e6417e815116da0c8c1b68751069e01bc10782f304b11396068851302a216c41f681b517da42ac272890f08b616a45f08bfd0eda15c2272c85f215623ac487927709c9174e38681728b971f843f18707078a24440dc85cd0ba6181c58b84e687db144c2fb8607121e42ac47291ca82e7145c3fa880d10121ffc2d88bcb150230140ed8ac702a205cc5cc8d670e0e47543918bf282e720243ff880d1796076c56387f5180a145c54085b10322172c5f983ed2156243c0b98beb0bee2c6a0b9c7ff10121fd4602880d1796076c5638517150206442e58bf307da217442881510b6248b46ab92b517be2fec03b817287db189c6068b6b078a49e20b9ca21143e1d440bc817316d60d9c099878507da1f9c86091b10ede46aa95ac19102a224541e283d316d649e63918db89aaf12c42988d56a45b1ffc4048517150220345e581db158e06442e58bf309621fd460285010a4a2f7c6abc7232139172e0a888090ffe16c428980d1036a217c85588eb121e16a43038bfb0b9617dc95a8beb1aae2f7a893c65f211a449a8eac51301a24754488890f036a173430351d581a242ac47281bb245a25528e5c4ad1597034456548578356215a8a7c6af18cd355e0a688569223217c85588eb121e49e228bc7ff0a2e077c406885390122f2a28bc1df101a202428b80bd1759145e25d9061229e1e8c31084bb0c2224440ef81d9101a20245df90fd0f961d7c3b586d90a2e066c08d80bb10a6475437f8bb70b26179c36384f68a2f20244068b590ef22a9c1b68151177e16c495c8b7b10b621740c883d3210224344288517122a47c43cc8179174a14046ab514f901a077c8a7491183be24448e550618eda053483087c6a39720348a7c7f510122f32488c1df101a20243ff8cfb1795145e2fb85b10a2e181c4878911215642048ff8aa3181a2dda18ac315026106f617a914e831b06340de41a38346472c01752b996b2189c5bd4c118336304295bc2811d894ace01a92b18cde080a684c66f03fd1f1643f910920ca1f122b7c0bd1a11013e027856ea54322f443d529ba0be1f32047c147011d4a5e0ab83cd03754a3e4338202954b0f44552521f8616487a209c40d08263b5a68dc0b91a352b761118adca50b103c77d527f83f207dc1d3527d87fa41ba866c6810cfe4332938c8ed10c606d25c0c64f0df9142e5c085230a162e3a5c0cb810a222e12936c6590df925760a8895d0369499e02f802ea4bf05440ab8a96a47f11ac84b5235899e2c9288ad115037148361fe920ca4631e1420187e29933182c64c521f87ea48fa86cd05309712ae621f90d912af140c4ab4aad9c66443a517c36f20a911362268c4e945728ac28a8527155928ae515850d145d2ac65588ab90a1e28ca6e7c53d1b9d48361359270a40b0dac1b78a96a4030f345a647ef87b21fba86cd0d923e147fe21f91f0a34712b48d151f18b5a17e42b14d2f9a5e17ca628cd6b1a6a03ec62851af81a212b48d751d9852a037a8e8c277239146d6340844ea3671dac3b3865e9a1302ec68448e3843a0962261c52111c6130a885c5c1221546be0dd91d9234534be3d78d2f075a469636b84b8819f033c1ed51a38a1213928c2c5950fc1444e2dd9112a2f336346aa82891b8145be2e084630a6a12823b1c4390ec5238e080883f11c545ae3d483ad20ee09cc37f5169907204028a8c375043a34028a1c5bb24ce3e5286dd16721b5328e46e8ca2a25b02d449f511b8f361f92261c5210dbe130a88ad0ad020135861768d6099b30bb466c457f8c3615fa887c7850fc115fe25680d10a12344c0da857f11fe216a885c5350c59442633b86ba890712b42414cd9843a3362881c0d1036a476492250ff843e096287cc0dd043e0bd461782d0a1c71dac3b38e329043208443c50dd8ed21bd43e650db8f961f243b2905ca1b323ac47c50cb8d520972863c6530cb61e2466a4c418cb6195c21d8c40a17b192c32986baa14748cc35d42fb86fa0bec84d42f986fa0be4218509f909e113a84dc1e308610fe60cd86110f52450c21183f92215424e00e819922f1422e33f88b68af314dc2bc4567a102159a83ad29b06611ed632386490f6941863058577217636b48905047985e0b327ffc64d0cb21bfa7fcc6450f113efe81c8ff5050a3d9a7cac5bb222646643094f91892a01042294f37835217ca77bc649246934fe3668274972f097c8f98d3e96972d2c1eb83d316d12d2e5cb83d9169534fe12f82550d4641921f3c3e71a7e18c2777c49321b93a0e17984289cbb066c3d783ac9cab19dc35d864f0df537c623380890949373e29c84b89b7736ec77b4dc385421c026dfc6470caa1dc26adc7791ab536ee741816f1bbd28f63428a3c9b37369c6cd435982a246ea1abc35906ae1692695c60b065234aa6dcc7850fcd36d614f87008b17162c2f94db18c4242cc05285f30f5a09d26d6c67f0d0215da6d3c6490caa1bea65ac61b1969369623384a681bf029406340db81b6))))) (q (q (q (ReplayFast.packedGroup 6 0x291a5afd33515b24cb454a91ef254e2db4997885d10a22d7a997d19d07c62d325afd32d152a4cbc5b3860503c6117c5af933515b20544897836705e610c299cc34f059641e2953c3f123df4ce45b591ef16da1fd49538b66a6734af4953c1e3254d4cde0f18942a66b074c1f792a6a667164498853318fea1c345b6532da65a4cbe3fa87ff16da1c345b5532d81362d9a995c80d16b14ca60fc81f506b531e63338c789f6706843d783ff0759246e87790c9215e18f448d4dfd9f6611fc6fe4f5988fe3d624a7cebf1dae09fc75548538cee1bea3f4c40701e21fa42f685f109fe16840e644298ffe214a1f0c30b07c2253c1d382a5085102be85986cd015e09d20d1c25f04ba082410f81a282bb076c0ae43b183f207dc1d84185830a09340c341c7832a071a993c80114414c9616d89809957051c6554d5d8bfa3572900c3c924014c8e0ca899b1332420a990d0d90be502a6054819501e505260a48450970319145c0448d891a0194236531f8b6e489a651c07710a9234e099875f1946234a8a6d14d20b240a4393902aa29b40b4819873d206d30ee08c81090389253661d8abb129a3e2261dcf331e9a09f4793415d82ba0dfc8a68d370b1e30ea98ec1471a6e090c197419f833e071298dc7970f2240d298cc43f233529de53b8f5f0cda3d6253bc6750cde410a056c7a30c22065431181d510ea16242c785910fc202b484a4a758dc21b6c59a4a5994ea296453b531786fa10c253ac7fd14e904a60a58128a62b0fbc0e98428a2bb38e430187a90f9619fc898915d20dd4c4e2998910a62318140ea8630a61f075443a530d8f52066c9864a798c4606546184a5994ea29643f98a78a61b30c48ef528582aa0db40ba4b798c222de252cd2850e1a2962942c80b14e9172689d89588827165c2c485c8808317fc0208f94881f4a1420784131dd94c2e172888f21da0f02984c3e304e94c1e33d8454801b1b040065305897a11ec22053038926113a980c5c30c694bfe13b86fe8a571cac26f852a90471d3c0938822a5a34b4496d88090fe62f22631cc6325fb27bc4008a1a9203240410152fb8e6e1d343a19048a5f312ec06352f789fe151253fca7f0fea1ffc5424a7f94fe1fac53e4a438e5a290a97ac72b14854bce9798039007a3a72979ce8700763d1a978c127027519ce33980390405221604c911d01a620dc44252ef8cd2080a1bbc33d06ed4bb62f881cca5d7438c71c522786d2489a897c5b7225d4ba61f991ee833b06740e25169832a07326edc4bb0aba10fc5928dda873303441cc9168a28f07948a3417182e2058a973c12702714b9623284a4a5c700a400d80c6a5c3009c00c80c6a5bf1a1489044b5896a13fa96dd2d1179a1fd45e252d18fee202c4068c00a59f2c0c3f98b04a59b4b3403f52bd8ffe1ff45b352b987fe06848ee906f0b460b0c0e64377a1de43ec1bb863f06094ad63ff87eb0ffa3002947c1e1128504a60d58128a4f3198c34a84810e7a1ad293bc66718fe49c622088c710e548b633a928ea43b152c0f18ba4a41f3ab413c8ec49a5f1ebc3108d2ea3fb02b48fe4d779aee09d2905c6d504e947ee6528ca70be547d63118195163547a6302862ca3cb06540e451df8c2212aa472c8e521562b2a8eac60503c618c28e5c1d520ad31e623f8440974703d448a8ba30a4e2f12548ca91066506e60c883c903712e4e3c2872308061f9a556d10515592a9655283d707922eea552cb7507a22e4a384cb7f0e122dea1ccc8e521560e62538c08918f120460cd8a708f032a9440843178f020c5a0b1c5ab02c546c61fa91fa82ef16dc0bb46298b6e18a2112c1f30449122629384888ad314342b451ab8c2247922e7c50f0b9d466e2d5919a890b140c24240cf880a1f9a065c0cb019d46363ad8332986730cc1d544e781a249c4273516b97f6203c5e0515f87fa457a8a9c3e3252543066a085f29ae7239485580d1037606e42c1918c9aaf05440dd49538d06081c37f46078702181a2e2c5c512a5256e21f895a9a4f01248ec4b1b8aae483a58bc2db02012a46905832e922b245452985291749255681c8fa904fa3f5a48ac5250a462972489c1f91a4d244625884fa921f0dbc5484857908e232a3aec2e105b62c3a303c093210917de30f91528ba7134c26584f681d303a46b945cb89ae1f1a2d8c59f00d916a635a84410a2f231c491439981a20e62272c93f06c505860a18160873325542c184e8840b01dc102434f896214c484e4173901220343fa81730c220d3c4f989f1179a1e8c1cc910d0f9619fc1f6c3fd22890e660b987f5101a20241a78bcd0f46145c52e85b116f606441cc8bad0bee147c1f68607176e243c85592b90f0a13921ccc517101220341a78a5d0fea2f340b985a9176e144c1cc45a98f4627c44f986110f964a74376913b09cb1c8c3f043998f4627c44f986110b62034490e85ca869f05cc30885170fea20240ed834f0c3e174c5128a2315060e643d4819b221a1f2c33f84e50a02147c2928bed17c212c4376846310ae42742f991270d3a16242b8c355093d139630887a90f96443433f819b09ca0f8c8b544e583361ea4564861f0c2212c42f983f923ea2db41b684d31ad50e663fa88090ba6145c541834f0732140428f852517da2f84258907908c642741be922f056e10aa1ccc5d30fea20240b981db1592) (ReplayFast.packedGroup 6 0x28fa91cc80b247228fc0688acca473202c51f85b5101633ec17d8acd0ef24a5c0ab85ce810316ac21f850308b6020290bc49b0a95483e0ef8430967701dc7084331848a0cc24d8cb3b136143de3d290f71ded455e1f4842c9677455c8e7880d1675480685b8200a2af455c59d8809167d47be91c88e898f300dc63c4b3ba2ae2cec59c880b239f1c340394cd5804600b40b48cd4a38b051c48951578ffe1edc8ab8b38890b10fc24251b583224152597cb2f0fe62cb28d3cb290fe62c9a8cccb370fe62cd2773c1e300e505960ea81649d8306444ae4b1f9d822c7a44cc07310022262760c37d00e6456c1be80731dce180c76091310f461e0c3f287cb0d8e202c4d989b7236643f24d8d217101226c285dc1e1232105c603b8170a0c307542044ec19d823b9e1be80731016203459c4ec186fa3b9c039880b0fee3b02773cb1f06fa01cc40587f716820df43d183fd21aa2cd41ba838100e626dc4d9875d9c721d9c3af87a30c061f2c9758959151a1d7458a858f0b3e1e0c82888551252417c42d885d00de28fc5969081121a01dc8f88c67239e2c9a760cacd080e2d02528c46f236a294258fcb1f06fa20040394b1f86fa01cc44cc80b167d0c263639192801f07bc1348881113242c40078308963b133c777404f963e013c36c8db6814719ec890404fa0c23b04027827d050609dc77e8ed71dda090c122822d1bb23c0475d869500ae028c77f848124f2248449390ef105e086419e8ee706423a04496c16f006601f2051c049023a133c58e80c7125a182c05181b0a0c3013c13e8283163e1b646db82411dad3c7e22891992226152a783c68f0d6a3be649090ef18fd3b4634a86b5258e42ba4a2c04b128a4722761c1ef013201541ed4ec1809e09f41418b1f0db236dc76b8243048a08b46ec8f011d6f3aec73ec69508fe00dc336927718fe1b7c964455f8076157a027cb1f1d52013c6e982431e0d013e8308ec3163e3aa4027846f1df23b4419683231cfa3b14760803302de0a240938ebf045a3adc02b8f1ea0c32c7c75482411e0d0dde09383769df32c7c7548ec505123afc12287931d95013e58f8ea91df2374c7838245045a09047658eb71d864184763804f0f263b42027c0510d1211542ae804f064639f4760803302de049c9788377108141867838b1f1d520914765822d1d6e3be46e9805704823b0c01b847f0f263b4419683231cfa3b040b781271e3f01f41bb88289df33be4783cebf05123b1277ccb1f04863aa21c4c445007615841c44ef58d2a01649654ed9892a3b360a480949c87002c09c4db79d523ad41418eac9b3f0ad44ac4c918096114c85d90f2929f253c58fc28b256d253e766827f1e05215e04d854a909748b449148458cd21a3c24086b50efb248c43392ee8d633c5c23f8f0c8c873c7c58f8f1688c3056477c87971e3505663c8878f1de9025e04b8159129e09ec907438990ae04fa108c46f0129056604b8ebf1d520a14762409784ee2db40248683018e066404b81591d8e32648794159812e09dc5b680490d06031c762819904220cb489981b102b21c0a108c0971da209dc02480c70142390c75f819916da1a0c97192e104223b041908e7d2266367c2b0870314b21b1c07b8dd304620b42108ced10ce2323c64880a703321a0c13b804905fa0e24381864f0d92423c2f9860b035e39f46db83330ac208421c4c19922660c9c3c88ec2812f025c1968327071209ec77287911da90e2677687911e0d025e13b8049018e06645b6868322661c0c04b81b102b3182c6df409796da09dc3418049018e066489987030d8e1b2435e86551b3e2c7404b8edb04f63bf204bc1992266028404b802502b20e2413d8e811c923b9c18d8eed1e0e158452c80f71bb2092c98d43899c8a39fc7718ee51da600ec2b0831b1dae3b54230888104d20e141d98389076e0c6476c83e9178111868768845078204fc75c816f046237520acc19905fa056473f8ee50ce2208c2b083af1dae0ccc108c3b9076e0df45bb4159812e09ec7408f070e9e19c421981ef0076049c2b0813d14b2210442590c921f60f6c32188cf04d20c140ac82110efa1184222855f072a16d4038851b0d62121c468889d0f220d425b6cb6d20c23b3413d8f02a0c30a2413e8ec49b6f39f46cf8ed110462c747634b6d9d7e3b841418ed69047158401d882296d7202c5f64b6783ba4c025afc5c10a6a481c84e4b59807e02525a6c3c906d6218431344e988b6143c2744b0f9a6a34c419e8ce895b31cb439f8db6952b0f341e98b7a861f1e941874085810a45da2e5c6110eda05342bb85cb20c1291e30686f90955270e1d191c493831c8c067d23d019d21c62da8761234d0bee17d8b590eba026c997475da3de2db42c78b5f16d61d7456c930f25791d7617d8b59152a2d9c5238b6d23de0dbc3bf878316be2dac3d1859b0b2a18444e089c321fa1f2c8d9905d21ca2c3c3ae8b4d24020ecc210c42110e24142872c611033643948ef4b67a3de2db42c78b5f16d64a9c5b381e110e94cbe4068b66a65b01dc897841f02054cae3d190d496db2db495ecb67254f0bec9954a798c221e8c0568a790f952db65af8b6b05f62d644e089c30fee2db43d192eb0fc147be5b682fb0fee2d62368c6d109712d7e17d880116b10bee5af8b6b05f64af25afc2fb26622d9a17dcb5f05f6)) (q (ReplayFast.packedGroup 6 0x289e30e843b0aae180c5764a1381a2399a504c27701bd25de0168976931f207451349778cae196c32e86530c9627fc4ea489983ce250a0dac7eb141100b601681b50fda11860ae8a18836b00b40da87ed037328643fa870d1449057632b865b0cba194c325815c805b06d432d864b0c0a078c566845f217a00b43b8837d08c100b60da81e30c0a117c0dc802d11321e5c1be81b302ee10dc00d80290046317c77880f3012a391c6eb80d108fe25da44cc1b503c6181422f90bd02b23c6c44c8f01070a0c7c8a08eeb16f20e3c6178eca82b3078c1be815882bb1ffc4ff8a20805b06d401683e902b900b61c2802d0cb60c640ed837f263a44a24bdc0d11c9d20f63ff89a48dd31fd44cf45d586fa426a2e8c9a70fd626922e2cfa11f1a0a1479543f383ae174462041b9836a06e40e1c37d113106e60dc899f1012268a0dcc1b50372372c2d183f303a61f9c3ae842e837306d41be83eb0c4606e486381d30b8a070c74145c583a60fbc8f241b9836a074c2c883ef20ad06d658f883d036a05dc509898f01ea1ba40d987f7037225ec2e28a1c837303440dc88630fee06441e48617086e10e42e08b2f03ba202c51289930f0a16e442a8151145e01bc09984a10c26140429d8a15140a153c2fc84ad0baa1e6c8ed4b2f8c0a117a4c7cb1f107a263c0da4a13963e20f40da81770dd2263c21b843901a206e442e890d0fee202c17d8a19144a1de41b588010b82026c51089930f4616e442a90fd00de1d7c8b084a48dd32c7c41e8a1313461ba450c498f901626046238a1892f706d44c7897b06de05dc0148023133e07a407980d106ea391a594c06f23992c9e4058a20963f20340da4b1b81a2445241ec83d036a1fb44068a18959f0da4897483d907a06d450987f71449284e40581b4907b06d441e880b140520f60da883d142618143d18c350f95284e4059326907b20f44f2c4072666472a41ec09b02ee20f44058992907b284c828885d10be214441e89e5101626024f2c50f13c9284e40589a294231fdc4008a26937b05346b646e98b824c420dac9f3036a25cc21b86570cb61974329864b137a27fc62390bd13ba078494792370dd23c2a507c613065a313a4dec1b512e61acc4ee8c470fd906d60bb89f3141e284404d898b1426188421d86030aae1e8c2f9818f0a2a006c011932301a2054446c81b513ba217442f906d121a23ac4f084ad248a38e48ed872f0ebe1e1463389bc959b16ec6324a138ffa27d2508c7ed13e5283e4f987f313f128360c881511a250d660c8835894170fc494349fd87e210aa2b1c5030ac515fe0a8857e8ac717f42a7843f0b5632d446d88f3097e1eec2b149e582a20344996499d8c3a18140cd8b1a82ef05dc4f2880b141d26360cd840882ef05dc4c68a11133a28344dfc61d103926760bb898d14224844566498d965205dc0f1860507ce2c9a0bbcb1f14221ffc3f58a0d142605dc0eb899c82ef2c7c50884370ae6282c3b0865b0c0a078c56789bf02ae186c3bc802d0632026c4c6845f06da27f40bb813306fa2a4258fcb1f0e1a284a58fc7f3141d2b3e58f8a0d165e2b3c5084b2f963e2ca63ff8a0c963f0dcc58f4b278fd6284a58fc1e322ad2b3e8a58acd8fea284a4a7c94f1b6d2a3e2f485e30b491c5e35f866f0dca42dc961471595062c240688bf48c7b1c5431e8716951b0f245cd431d863a2f3c3ff8bc8936f05444db4a418c0618b251fd0e721a126c615f842a92b71d4c7fc8770923f07b434c891e8f8b1e8c3e2444b894e128c225876291ab17cc26391c8861f1d9c187408f83b2023a469c43f1c5d1d7615b82b523c9113e8348c7e87c30dcc1f0417b936205ec22787f700e61d7459a91a6889f26c40bd875d165217045a0880b23aa01ca0bdc75d22b626c477389b1128605ec2da875d01361814319850111aa113c59b8b330a7214cc5208b2f168201dc21f85f90ffa1acc47a895b1686234c8cd444f8fee01cc3f587f3164e05ec4d8809b0c0a18cc46a894308de1d7458f8a3f23322cfc5988077213614cc84f8b2f087e376c22782510f2e3c2a46ac75d151905ee3ae89b1013605ec46a8a8d951e1fcc546417b93621814280850f02f618ca46acacd159e01cc46a87f3164e28fa46ac9b1159a05ec4a1845b0b6a1d745208b37246e2d0459787fd0d6615a4256843f0bf22d0c04088af02661d7c36c88d4959f1d748ad417b8eba26c40f181e102f601ca566c75d1362236456681d503c644e246cc0770b6a054446c879716192b363ae915d159e1fcc566515d9362181431885910eba472c1f7915b00e544e603987f7159d2cbe3ae8b2e890b17e424245d1a2c616441f791ca8b9f173c41985d1237529e6064911491330bcc84d475d8eba29e444c4b0d81a2143c22d8151161a44ba62cc1510753189c1d4912e966b17048ea4b279362079c58f8c58889f3bc48bf844f0cf6118253cc2f314f12c562c787e094f326c40f18b1f086126de2db807711b11d768e787a31362180c3ae892903c2163c91b913912b11d764d8875d13674c442c48a788ebb26c404d880b0eba2c9c4d989b7151a28fc566807710aa2c541fe915c964f26c430189b1164e442c598475d901626c491c8acd247a2c9c8368a3f10162cb425689b101362a340a889b713661e8c30e850923b616543c291ab0b961d7459a523d81a2) (q (ReplayFast.packedGroup 6 0x2cdc433888d10ca43bc206827705e225dc67282c51a291a462978d290d3a442420681fb054514be01a8b3710ca43bc296c2e31a1a0bc411e8ce489d717642c4862c82a703f401a86690e96120459086b50a5a01ec03f852f0d1e1a4c34885b9095a054c41988e909d52cfe176840c966f103413b81fc96670adc1578d2905e23392558c69d1685047e2ec8589023d271e2aa8b328e1311fc4e3411f8c62047c316440d95621c2420682e31a1a093c12682351a4230646728b11889e4bba558c17b15623442206cd071a220a140bd42e396223394688840d1a0e10641428aa5166e219c4468b3f05c52d0e2ac85570cee47aa59fcd07167e3124688841905920b945a0c7371a512cfe07b823f18312cde2068d071a220a140fe81ff0e1219bc69247098aaa00f43844aa58f2e3482384c3551a3110361798d11162233941568d15081a17ac2f483ad0b2e0abc0e68c490b26179c15884ff1a5216546638709154a1f4c57b4aa5954a0f5c64784df01a2347408f8a608e131c245ba4b3388de11fc2408d19246a3472590c05501ee01ea588c555166e2c4459082b316662cfc19e8d0b0ab20ce42ad83191a220e1443588b516812c865998b3f067a342c2ac83390ab60c64688838510d622d45908b419a0e106414283ba96432ccc5908d19007a31244808d29056a2c4259fcb3310ca43bc588884904261a6402c8d2905963122590c86f121621b4417855500962cfc68e8b211a424ab49838c1908de00d402b896d16612cfe0258555163a133c6908a3d0f2634b2590c55506aa349402586950e7a1ad42378793164234b2599cb330aaa2cda588c55516222cde33a866f1a320d546924b11962221cc4338b33840600e4598cc6b163f06ac6474b119a2a0cfc2aa8b1121f6219458f91810432348431b8203007a00d468c92ad18312c7e2aa800100ae080c9778c190cea34849568d189623345419f88491a2a0cfc31f8b111a160c1400582129623345419f81f90426016402b8c4918322bb601f85570ab602849334add8a8a299468e4ab39562337c1418cba95630a2c13f8d24946331d40b78c22945f31bc0b78c1c8b1716242c5452b81f212f42954a2d8d320f04950871294570ddc414483789be0f0443c883701a5289e5b58bb0943714942948bd4940f15546c9431d863a281c3fa8a1a943b41742554a1b8fd62f1a508ca110a4214745334a1194c614a45e94a078fee0c724f7cba50a362972181c873218a0c0a4ecc86711df00d40fe48c984022074811439f87420e7a295c9a708f62324477852a93af275c7f7873b1fe5275e394872f1fd9274603b8e30939b11fc71a49cb88fe110a4e4c6630d1e22cc8e386b487db1ebc1f649c7806e49da4dfc0392459226601e8898935b16e494248238ce2208a040c5f9010101062dd8040934f19b498240278052009a4cfd1b716a1003613e800c912b0a5c44a437f86fe47122afc6710abd25ee0b3897a933b312c01640b1816246924cbcc53005908ae994822a89870b7c261422586ea08924c7ca2b1561009e0139092930f17e490d41bd810606f24bdc08915b917fe2ff91428fdf0f443f7414d829a34aa3d8c25703020962114c22906c50c5e3d8831692ef105c172496d82de01f244cc67524aa080240ec66f209d1fb62a28c450a911fa639582fa8a0b141453946e9945a28c456185211565190e33792c28ad33c642b4872d0e663c5a2b4cee10e4e3b7a1f9c66f12010f8601c8900836722341724177a0b6168c878415d8e461fa20acc207163100b63748159005a15a40ae4159805a195c32d865d0ca6192c4ff8a18805b026c2b4865b0c962b343b8802d133a1ebc0f1861d07e606cc32983e10f1233542e08159017602f461a90bd135a0df4321415980460fcc0d9802901e600b44ce87af0cb6194c2b4864b159a1dc40f183e10f12187466a85c102ee42f491d815912f51ba62b4802d163e1ba44fa89ef133e2672374cb1f0ad24bf42b4802d133a1ebc50845d1803600a497c4569805a15a437492110ba207960f28a188dd315a42e88a07143117463f68569937e00b20f3c58f12b1079640689f2805b00b40f289c7101627520f2c3f3036600b40bb8029004627542e881330dd2272485e85b50a1a1acc4bb81e701e625b40688b1103ca39320f3c9c90b6a116c4ea81e7113248dc4e6856913951ba601689d5166a1fb22e8c02d13aa1fb401689d507e605dc21b8613139a181404d91d503c6261c2e08633139242f428086b31e16236421f896d017a272a0f2c1e5130d0fce016881d0dd227442e8860523ea0fcc4e389970f46263a4cbc02d103a0fcc4e387f713b10fce2e8802d0dd220744e881d50c0a0654311855707e5207637485d10c46265c40e8a1b134e074c3f5911f1439269e4cb86e90ba2188c40e92fc842b075410a49978ba24ccc4cb49a58ffa27ca4cfc7af1335265e2e8899707fe472a4cbc5d10342289c4cb81d5223227d44cdc7eb13f1265e2e881a1144e28424c7c80113ad1ba637485d0907b1de40aa88fc8dd3189432b865b0cba194c32589ff101a27cc3fa87ff005a1ba44eb92e913b11ba63fa87ff0c46263c31292e902b917462e8899f005a265c41e899f0dd2269c908880d1335174601689970c3a174440e89a48ba31744400899a8ba3187401689970c0a078c40e83e70ba1) (ReplayFast.packedGroup 6 0x294570cc2f24161f2a56bcb4b15ae2b841ea8b04983b091c2184c19814a09d260ac03d180f19d44804bd397a63d047cb82791f892f4e5e98f87050a3c925e9c27f04f63cc23b2c6090f4a1d943e444838c2e120a5e4c0a518b512a607284a89763180c2c59162930f12b44c34b6b9e2e3c3423c8f108c8b19148e04b6584d605ea5a8c71f0f06457a0f3c1e722c52d3e597854490230cbc65981b1003e20420c6c5ed0fba13fa0c1c4f709f21c1c064818d0fad022e1c1808b03052d0e39587391dc12d062ca91fc935706548d089ab19392cfe8d9916721f92cde59980071c9603dc76e4b33966603ec07e8dc49667375407c8e44899b090c2668b328d8b01e436282f09667433c12284a6966319145b24b1f805a4984392400d84fa03dc006922105cd0e5670d8df9072a3832589c7fd15792b763d587ad1c66498a568ce270f76388a374c16f0dd12a963fe8bac88db1a9c2364a2ba5023fea4e3c5dd0c6125b61e483cd169d24c6341926491e30a8c4a6817a915330f401648a78a6612c48df48a587f603aa424c8490e5a1d146d748499b7a1ce46d54821979a1fac5e546eb8cf64c0a349c059104119ae3358db28d23320c6e085611b4519ae6e087931ae1155e39b841f077b0bec1b68aa687770cf417d4297852e05ea1b8c7bb0dc90ce60fb85590aae1b34341865e84df09bc0bd4305883a0eea175d06918290b8e34c8848841b17a48c24073841a05ea00ccb1f1a220b8c6838019197617ac2f4855518d60bac039841907720ed4686831b06520ebc69687c11a4a0a841aa8b130ac23462039c2eb060a31ac68882e31a0e006465d85eb0bd21554103807305120edc69283551a320ce418d8329075e34b42b08b76867334441758305003232ec1038073076e31ac2f585e90b2e162468683711a42092c60c818902de229419c8a9886e31e5c6864339875e0c8c69642eb860a34441718d07003232ec1758d2505120ce46868419040e01ca19ccc6b05d634941718d071a220a2400c8cbb0636342c1948d2d02f600643488cba85d731ac00c8cbb0aaa0d5468c82eb06360ca468588231a590bae00c8cbb1a1a1a4c635801919760bac1918d0b024e34342aa83551a3200ec60c816f027221043cb83771a4208cc67242eb9a220b8c6838d0d083215541aa8d19060a31ac2cb85891a5a23c42b08aa305d60622182cc6b003232ec2f485550b2e17642c4840b06fa343418283231a5a229c47883391a32158417581890f922afa175c01905d632ea19cc01919760c8c6968d1105c6341c2ac85550ab6251c1aa84bb099e349468e82890cd61d14375892f126222a445a83bd070a0c6419c837091e334346968019197605bc60c82eb84960baa453cd2d114b1ef4688430598d60c141be8d0d003232ec0b78c190d27092c552430598d6342c093837d1a1a102c3498ce5067a0dc445288a721de43ec421830525ce18fc00082188d270df46868019197608cc55246918aaa208c68c80c5128d1536103817a8a5f165c2c48ad08a5b15542c98589094a129c267894685c70b8c60c8019197614b41968c6b006608b4120824519ca343469080570d2a14bc68c847f12da20a48778219067a0c8c685452f80ae006465d832d18d600cc2aa90cf08de0c8c4b68a2b1a1514b66968019197614b41208d0c8a5b006465d824505d71e4c69042e38032090c65d401996620b8c68680190a5a312401c82eb1a422cdc43290ef25b208ec672452d80720bac690801905c634340828c8f03022cfc6838b3710de242c01f8aed23c207d42378ce50e92109e334840d8d2a1ad21e1c4450a36157a175c01905c6094c686411190da233422240198222006468382e3049e3432088cc191a42271c6908c19006a2cdc437890b0cd204441758d288223348408880f5183200d459b886d105e006468383c305c634342f58597081a312402a807d191e05ac21381e9056a0732206c0191a0e306401a8b3710ca43bc5994111983200d459b886d105e00646838111138e3062175c68f02a71cbc35a411180f6015402b8c49055e339200ccc19006a103413b8b3710ce22340888d1d01fa0064694873905cd006660c81111a3a03f401a8b3710ce2234437890b10da23c4417840d04ee301c2a680191a421d2c0a9880d05d5006660c81111a3a03f401a8b3710da20bc2aa869d0a5a2d0c0fa801919ca015c03d846f08f64c1c68c452d9832044468e8035166e21b4466840d0aaa164c2c48d25134e346433d804b08aa03142df4111983200d459b8867111a14bc23789c70a5a044462480f7081a09dc1738b6b1a421a7488441118a5e14b423783c309e204442a4452d983214bc4e3852d1a4114be60c8035166e21b44178b2118920f0c085852f0d22491c60c86931a511a469238b408a5f103413b8bb08787306459f83c31a42271c60c8b3f078634843348d07006a2cdc437890b10da20bc590852f189104460888c8e8a5f1d2435a86950d1e2d4467243c39a0e1a441e1452d8a5e34a21e1c035166e219487783c30a5a34a21e1c035166e21b44178b21189213ac466886b116a103413b84f10592339402b807b01ea323c0d58c6b07862b745d8c4bb099e226468c43c3881a09dc2ac85550d72124c68c855f1a5a1dc43db8d11083a0f0a5b5c7431a492d461648d288d2311bc3484693806a)))) (q (q (ReplayFast.packedGroup 6 0x444481b82f110f622f431e82bf0fa64a2a888c2871e9e1afc5eb50cd8a8603cc054860503aa06c285bc0570dee09dc85b8f331faa00d4464886521de24d285bc277219a1d0c13b90cd216e44447398f4f167200d449988c8a2230bc443990ef10ce222c3218b391ca5433681b8f4d05e200d483488c8a16f09dc85b8f471e9e19b435f869905e242f6439887b21de246445e888b0dcb1b9438887f105c942de13b88f1006a2324432886721de22341788977057e406a798cf3102f6427c37b88f1047a0aec4168fd31f8a0ae4945842b082a322c71a482da24242dc7a38e531e8200dc41650b782f64444872509fa19a3c8282dc1d506393cc613b909f1e623db47bf8f810e5a3c8a798c6f711e208f47988f331e9a3d3c396905a9e631a8c37b8035119221bc4128f1b1f9a397c7e98fd50cea1ca41b8867900aa1bdc7e692a5216d3c6e8908f1b1e620ae485e4e418356390289cc16f25cd427e478909f22530aec790509f84ee1bdc47880351192219c4468f191eda3dfc7c0872d213d44863a18737206d447e8b38e0e905b015407b841f105a0ba288cc11b1e05445608d8ed6a22300d40bd80f7050e4024811841f0cea43f6174888f21ef42d410150f19d4606ac78150e59cbe0a1c73850cd9eda0a1c7bf50c79cd6397c7398e710cea290a791cf6d1e423dfc72b8f230c8542f67358e5f1cd23fe6100893312ed0dc67e98fd51fae1afc1b84e759ce23fe43dd8e74a16f0804436882f006a2c8479e807ca13f25dc849c2bf1eed416e7998f471e82394c07b803716720154416c88f105a01e40b78e8703563ab27fcce730e2e39c278dc0352046400c7e68e6b0cde107c78d4f3d9f8a05bc76b81ab1d293cc61008f2390ce223459c4f1b81ee463a78cc2bb11e13c2e33a803d00ae11ec93889349deb12047834ef19242248c87788c7042e00042204eeb8a2e1f52773c2c7163d3afe63c85170f7d3aa686a89469d0719a434a84271242248c8778867042e393e000904e9c9b00dc3338b2124921f52719c86f12161efa691c4bd1131148e2918a1b8a3e286a645c61123be2c12282c50514dd2fa60b0802e97af0bc49508c9c967303dc17347bf8e4e1efa531c91b10ca0802291c5230a3a348a291ca6f0a46298a34dc6812241017634d805d042d2cae13b80c695d7180c6ca46358b8218d2571cc8b17ae14645f14acb8a3229b2546c03f23910f5e57586db15e90f2e1e583d7151a2f321e5caf316120f2c57143d787a20f5c5bd49af95962ffc4d78be8959738cc59c86db165523fe30d88ff10b6239c5654e4784ee41ac3e6920b129939160278f0289c700fc2714e338dba1b845f34ab784ee38d471942298f0e08a255acab7158e1b8455a4ab78dba1b7c55b4e359c6a1b7436f8bae9c6b2f2c3708bac9c671c047514e2f974a10fc5d64c538646314a6edc6c31baf015c6e5c699042e4a843884dc58be21f8255cc80b10022ffa4abcab923de255a6e0c6ef20ba47cc9724dbd901628ea6dbc80b1499243e1b5890e9b171d7c6c54daf85b60b74541491f923e21ea6d5d1f30a7647dc2254d938cea080a4e4c7271391327634c8712896f30d425b4c978d4a3272295c0370a55272e33389ca963b0afc64b481b806a206a4d3c037134d1bde0258b1c83471bdc0d14b978dee2e5a528c4bb14a1212e01c884a907b16e441e4a0d8a1228326b6c6691de934b687b87c69a571ecc87248718a0621c24dbc50f136d2dbe26f8a2c8edf200454043b1a3420ec2226c76f08992b7621c843b1625088e56e914482cf059c1118360914b0f345b7483f907e05ea102c52704090ec60d083fb076222925fcc555219a43a2401c40b10062fdc4028bf89a5313e40164d2583ea07dc1664d21a1ce1bf206cc02d01b134762ef91109a33107c8004d15896a1512453c601114d31c6299919681df03bc91f46f783ea07cc12a46f18dee1bc250ecc7116a2483450e45c98c1a1e8c94e87cb0f921bb487185c898e31d9c63841cb8d02128a046c08d04b10576203815d24a600b4254415d880e057407885a30395344e0c687e09a232564377913a9a1b046c2504d0b898e13442f94d079a0e3bb255dc2a31575341e20f8ed699ef1c8c0168e3299cb3f147e5833f1ed93356176817a971b051417d4b839efa1cec7bf450d95ca0f1c56d450b8a162e542858b830a1614345c64cc7a29e0962580c50f176529d612c8b0104b9291e2f0858f129126be36f817a91db17b42f7922291831cfc78746358a6a18d241fca750dbe2fea1b9c373135d16de699854689d3176c2f687c8890f291c0bd41038a4e16dc03b80d1136e1cbc293845b09d223a447688c1107e121c3a48102997740241438f40962713fc016440589621c8c202915e900f4ae47d94803a2d6201c4018bbe957f2c4c55f4cb58c0a075431948d98a1e2362623c613188b133c84445c58b8a311c13f8c44988f311c7a44c9d8fbe323e3a9878898d7046c7564c6580ae1a549254c5f9c0609fc6fa4c5b8b1a163c3564c538f520eba625c1df1893092421846378c6e18e43894c478b8a09ec79c4c459f4209e47e74c41987a310413f82851d7d3106755827b1d5130f67568ec504f23b5a61ac439087613dc0164abb82f625364a68abb186a09ec1448f2e986b3cf41418f229577253455d828b19ed26d618889b4960b) (ReplayFast.packedGroup 6 0x2dbc1c88e528fe34484478823d05762b52385c031017a03340189121018a05ec143902b01fa23c41a382bb057e3dfc94582f1082e441a1a3d0e512221fe2066c0310976133c1a38f331fa63f547e6866f019a3f4423f8ebe819b0d1c0188fd509763ccc7e986bf0e520f7c3858e5f0cde00d406689011ed903361a391150062131c268834709763ccc7e98fd50d7e1ca41ef870b1176397c2678fcd08661a8c25d8f331fa63f5435f872907be09dc69c8d3b11e202940618c8b05724a2c3e980cd11321fc245dc43916252266323867904ea3f5c83787bb15091fc60fb91430be6087c84140cd80aa00d40f58d391a76029476b81ab228a3a5490583a51f82049c959886512120f6c066863c8e173f4c39486438d7e23c415d83911ed90f7e33792c10c850d1e01884cf09760f7c385817b068e3cc43f88f4b1e8e1c5c72947f1850e4394818871720451c2e26784bb04ee249c8198f4f204a11fc44c43dfa24200c426784bb126605ec798834707be3d347a38e530d7e19b407b870b1e421a64178887310f643bc48c88bd11161b8c38887f105d11c2e7a684cf1e8e19b426384bb017a1a8c7a686bf199605ec0c588f1014a07dc15c928b0fa6105c174888b111a242448c863d0dc613743dd802d1ea219e48a18223228a10bc53043df82f6133c01a828721ca408c33a83df095f24047bf43df899e05ec14390230cea03dc0bd803511e20ae4945841721f90d1e0bd8f312242140447883471e9a0f7615d86bf07223c821a3c17b1e6244844788035050e36146c090230cea0aec7bf82f1222221cc463844108e611f41788877117603240bd80a5057e0e4494586bd095e1c2c20b8275235a0e1447483df07ba055c1a3883292670314018492784ee448447889271e9a3d1c35f866d0dce24ac41290ef11260bc459c8f210576394a493c277224223c401a88c910ca21bc43390ef104a22341788b39218e14ac387c2bb1efd14ae3378a42806323c4295803102f61c3c8a6877d1f9e3ccc7e98fd51fa2120401a866f0f7e248c49388c7105e269c7e6804b01be03d4632807b213e015415d8e5e8efb4534798877d1e9a3d2c7a486bf0cc61a3c24087d5124243bc48482f1213e0aec72984df0e251df601a8287205640c424086690efa1f52387c8f10e1e3ccc7ea91151fa619bc01a8fd101be012c7e6847f105b1df43df470f82f623c4798870f1e9620b472987171e8e012c63580de909711bc229482d9e9a3d2c331810b01be012c7a3847f0faa248487782f10576427a387c17b11e20a1c818870f1ce21c5c811804b2232037a38bc47f1c991c3e33482870216037c023804b1d46408c23f884b0fa900c629588f104ee1c5c890870f105a40dc8168f4f0c8603f4018482da24209dc4168933225209dc4df902b20621204334881b24ba1f524dfc2770cde190c437890b05763df47bd84810f7d1c3e29582770e2e01bc387820f04b11c5e7998fd31faa3f444eb866f0e2e190c3dd886f1fae242c3df846f08fe4b7c7e6470f84ee14ac3878933206639cc7a7881b00aa03dc01a886d1e0a20bc08d807b08de11fc06081ab0a9640947ca8b24926744844df8f4d1ce240c459c8933103526fe89086bf137e3d2c729868f1672222c446890912321c443f588b2937f4484337864310de219c485888d167239bc73a87bf08de11fc96f8e6a8e1f23c48ab912104ee14ac4df870f206219a440d886f12161f543c7846f08fe40e496f9022937f44a4478470f84ee23c43218867111a25dc78c90928a5723c44df852b0e1e05ec78d8fcf1fa63f5439586bf16de0e4472f4f1b937e14ac387817b00ae448479882f110f220bc85b82870d7e3d245b78f1b1ca542de8158f4d01fa00d403d8f2388de11ec05190229e3742dc0bd470f80ae09dc78d8fcf1e663f4c7ea872b006a190c35f866f0e2e1a64432886d10de2424466882f104a269c97a8fcd014611bc03d85090fd61c3a78dc057224220b481b902d1e9e03f401a864310da233441789a700f6409423780a2905b0bc443990ef10ce222c17380fd1e92190c815452b937e01bc478882d1f9e3ccc69d8fd31faa3db43518f1b04ee0aec72f8f230a563f3278dc0351f9e190c43688cd105e269c7e680a308de0aec72f805501f201ea416c9bf11e23c6c0bd909f05761a8c0bd818b00de23c4791823d10593c8e61a80a50cf6012c05190f32286037c8398555024202c48a24f1ba24226fc13b90cd1e463c6c81b8f4f047a456a78dc277017608f478d515d81fa03dc7364f1ba24226fc4788ad51e36456c051902b1ce241cc07e87f895ab394c7a08f4901f2107c56a8a5ca2b7448447880351e3619bc32180a310da11bc4178b211cce39b420f80fd231d433647890cd22af0aec7c050cd937e23c413b912105763c847bf8f7b006a19bc38b80fd1002463a85bc6bf22ad3cc681b82871e9d26fe79886f711e242dc8668f331f9a3f548ad8e5f078221cc88a80df008e26fc74a515ba19a3f4c7ea86bf0e5205ec8abc8f107231a6415f82f107224a2a8a7c4dd17ad45160d681a70be5450e0fb908d2415433689086f7219a450c73890371e9a408c01a8c06a28705ec1438f4f1ca61afc34c82f101ee21ec87788bd11161c443fb82e8a19b23c4052810b01be004c023911109ba03cc86684992622151a888c17b11e2)) (q (ReplayFast.packedGroup 6 0x3f5c4338817103a00e474a404180620004701803f1fa63f5439486bf1e66045c02e80411cbe033c7e882e700c63db45168e8309ba0c06237854485cf19bc76c83df1f9a11bc7198200819f1bdc11f8fcd12663db202ec66f0976133c37392011f99010601880011c06017c08b803f1fa63f54799866f1db23f34100886f1216190c237849b0f7e3f42000c03111e244840208c35000201740678f310602332c7a482e71222394c07d84df017a29ca180c0cf1e6223c401880410002017461a9121050e360c81582e7019a02f41a342e784ee00fc0fb805f0c1e322c84182bf25161f4c20b80d3179a30140d9c5d52569034e8378db0819f1c2c00040cda05603ec738405d904a1c2a000c03111e2000413b8893104a044c75682871e0500060209121006223c40bd80011e9a379405d803f1e9e1afc7a486e51ca603ec26f8b6f14de29cc79084bd20e6018c7668f4680030104890805d019a000481b902d1ce6033c0898f04819f03ec53784bd204a4aac81992bb1f0208ec3cb900a8003010402e817b0176033489080cf000240ac7bf8e710d3203ec27040018d7e19bc18080d325562a141c8881d000200e429582e7111e222c8768909126a1c4c26f8e5681a71afc0d980d31ef22dbc73543018cde3dec34c83910402207480f803925560c02067c0cd007e05ec61a912111e202940fb8063005e0d148158e7101f6137c539826b057208ec0679067203210ac1e54345868a4aac28b866f0572249c40e8001000600e421787970a560b9c11d888b168e399a295c0fb1c823922217d0171cde3a8420b80fb035610ba28bd0290f2e08ec8024345847e19bc15c892711d1033601f912111e204140669037205a0aec7c08383204a4aac81983450293041401f8148870712f46918a6f08de14948f0809b17cd033601f88f1186a04148908f19019a4aac1c190311efe3a0c2378148870719bc35f92ab150a017c08280a503ee0e4440e800100720c0415f838301e613743898939121243b4445893512ee3dda1c1c0f1025229947458ea1068b11bc7414301a0523a7c40b878f205d033606690230402219c446897703ff0afc80c40cd857e0332069c66f040212f43f88f7a80bb010489080311c3e388c712805d1b9203ec26f82e7111e222c85a8835103a000400180d280bb00c48908e231c4a017478c8dee83db11e4691405d8cde1a641c881fe808301043be804109a2131c890803111e20c0413b818b0706379402e81ed047e3d2c11d87971e8107b666580a505aa0e7c90591451d590176478827719963d342678f470cda10cc35f8ccd1992134425d82bf05764a2c79087d3082e14ac0f686990e223d2c49c893721da42c448c87950f161e3c171805d0dc60d0c1a287b9120d0e0e0c5827709a2131c267912111e202940fb82871b06388c811803f022e00f433a83831176109c03182b921064a2c46a87d3082e482c3d78bcd047610aa213d0e51202427a1c1c8f104ee0a1c6c18117007e133c81184d1097607dc02f82bf05764a2c84f87d3082e14ac818842708de47841c18256884f19d401e84410a2e109a1c1c18102fe0e0c4f9893c8a570afc02f8117007e07dc24d91e104a6026c4d8854913e62f3484192751b610c063858040836714ac495892f21de42d4100881d1ef2000449a4041a24200c44788301206e3d3c7988e25007e045c3fc8e73036640cc44c8f8125b221cc43380409133018c76c90250402219c44683bf0572406a3fcc0310602389408b88f1007e3cc47a7912105763e04321846f0936125481990250ff2109a0d9c6f7204a094c10081b320150c0601883010236045c6ec4301806223c4180889382f6037c01f88259bca0a1c7114301a24200c413b83011e9a37944128e5311263d2c3cb8f4104763c841e0930b10e6200448c88b2912708fc790930b083e094c7a0482586023d3435f8277224223c4372c2bb1e421a6415f8f450fa625dc38888bd11250c0613b9121006223c418086e5134e20947388f7f20620f043c78d6d10e63c0c81c846f10ce06ac96f92f311912096542866f07220106100881d0072209444c8495164a152c02081ab12852a1634786991ef9269e47882770dca269c7118a43a0621e5c11d9008937f060478149a7818209dc33782b9124e080440e8039113220940318ed8885f10bc52e492790ce0e44446868f12ee405a412cdcd03563762372c6f70dca20944938e71204624ce1e090690401249e34c86f70cde0e44474c201103a2266979885783563bf2412cdef1ef20804433888d05ca107c1298f748dcb1bdc11f8e1d0402219c44689770572386a180c277224223c43728f191efe0afc80c87d312ee223c44590b521da242449a83011c9d06ce433841f03651b964788031018209dc89086bf0cde0aec15f80cd087a1b9434c8391103a000485e8934819b19bc06647f9a4ba08023f8c69907211b967bc8def092a05260a491e08c87017c1efc8570129033606686990722080440e9013000225dc86f893487231afc432886f10ce2424412888d0dc903367bc8ff91eed00c601880cd072202f425d8f331fa63f547e7872b0d7e0f7c3f886431fa51fc67e98fd51f9e1cac72f80f9068d0e4601883910efb3cc4385c0c502f50e4601880bd019a1c2c7a48f4d0d7e23c40189121018a05ec3be87f11e42) (q (ReplayFast.packedGroup 6 0x24fc20448218baa3f4c7ea87290efa20843e88fd31faa1afc394824b0466380c6eb8f6c90e30b9c00680011fa63f54394860f08ba21c494880bd0f961e943d3872906fa0e0c0f98fc50862076c0e9879707223f4450c8ac3049647cc701807717b921c67e98fd50e5211741be8fd30e520dc44fe845c85cf003400082e7104320847e8482586521ba63748fd090431e3c7eb879710070ca47e246e98f2e3f1222ed2d1252210be22e842e85cf003400082331eda092c70182491f8a1ba42ea86051fa63f5435f87291bae1f443be87c70f961e943d382e71f9a00dc178887310860c8c1968802903b0a5458246e9801a00047ea8249049608cc7018f6d1f8a20747e78821241e10c40d581db0dd23a52410cfd30e521afc40e8fcf16de397c02492d10fa24a446ed842f1f12341c08391d8903b3f4c35f8729103a483c8a78546903b01247e9872925a21f449488ddb085e3e24683811b23b1200e74a91391f810d5e1918fc083db31c42c68c84801b000400681ed06fa0d5a3cac0ab07bf03cc03390f486af0d5c1ef876f83c248da1efc3df018a05ec117824706ae4484124877d0ede464426786e68edf02dc062860f03aa069c0d58c4704160834024822f132e41b430e81f30f2a03b4453862d11aa1ebc3ed920b220a0b44356806b01e50d5e890876e83db003400083572242483c218842b1006031421881e303a6076c21581f303da1f1c64591df25221db43438471072228645818ac3172a447c1f4822105a20bec12e80c90dca01bc7604803816e012489081f30cfa092c0f181d303b6183c0f687c725221f2c3b687670bd2178c3d3839114320e44561838323e6171c851893f05f61b9459d8bdc8dcb0e441b68ac286af00341ab800088bb203455c4357a2420d5c3b7809b20da02f4062817b103a012430781f308ba1f1c64587cb0d0e459c110825d1492025222ec20b22421df41ab876f013641b405e80c502f6207430781f308ba250c3188d070b1e1e5452e8bcb154e2e943f0823100ee1eac3b88ad088bb083404d906d0c3a02f4062817b103a012430781f3034e1174118809523c21e54032806105aa18b4263907c88bb06ac05e80c502f6207412e88210dca11748a2476f817a0314401817a86af02f4062817b22421abc33e880320da026c1ab8b790f8e4a443b6832d114e44cc0ea876f05b62a9c5db8ba5136e2bca410cd63083e28c4553435783e6448405e80c502f619f4401906d013a08cc125881d016e42843be864f0ca21a8434f887f24c6457c2f485ed24163914836867d0c1e06ac62390cf1522136c31590a306ae04b418c480390064a44968481da64a27ca401c04105b610ba3fcc7f516151fc605d817a8f770df490747b9880636e23cac58d0b1e1ab459e477d90421fdc4008c048edf2a0c389c7f714b9145e3b78a5c829b05344a344279f063de42b08e8a811f163427f4083882e3462006c00d011e045c61a8113224200040f982470106483c68380bb1a362eb45e5925702f5023e006808f000107b61f88370811f08c4213405da112250c95f81ec801b000402e808f001a09741ef800d04ba0df4006825d017605ec28b820b06520c9c64886e79e0237647818eb71df9145e006825d017644840f9811b020e069c0f081ab035a30d418e820b06520534648842f10060d1416883ed1b610036117920f001a2de43e386110f961e8c19685170361003611780bb02f61b8c890810703c20032372c221220900362178417083e400415c800c8dc710c46838e350c8740c4270c7972011023e02e8001049208cc04784e116f21f1c30887cb0f460cb48998b530a2f078496844e1a242138434b8c7b251e07842ea8d07175a2f2c5db8ba510e22efa270c0bb02f6448427085170242077c0d58643083e2a9c71a8ab702de388a321d00b20123dd473390050a571afc5b74517817605ec08d84311a0e38d478144e1820e10c4683842f88522f1202ec05d084e0002033c06701e5109e02491d9044e0b421efc3290f8d0e460b987f516110e0e53d87f515050dc695a92d318090d1e0df81e8868b36346ba856118e9089e02480a1044d0b9e0f9843723e6434a113c207018d07b60d5861283674384178414981ee376206fc801101a29f2069ca5f0ffe296a067c22717d101760008233045e01248ec9121040e031c050805d0f2e00367088e67201200347cb405d9f463884818800d1cdd010653d87ff150100c61439030800323c401880011fa63f5470186bf0e52010413b805d019e3f3c0698e5f1222137c5b7909f04760ae47e2842b251610545db40d3819e30d413b805d007e3f4c7ea87291a7223c40fb805f0c1e322c84182bf01a64a2c3e98c05036642a2067c27700ba00fc7e98fd50e523ccc3378d3911e202940fb8117099e131c2688c8b1f9a00f40678e5f1176109c03182b9005e420c945906701a61f4c60287150a664ad2067cf33007a3f4c394866f0d7e23c415d82bf1eda4a2c34c87d30e2243dc49c405d807e23c406f81131dad010600080311c0605ec0208fcf018a3f4c7ea87290d7e3ccc02e8e5f16de3db4067823f1fa1033e7e98fd50cde07b47e680cf12461e3c3df8fd708de4b7a067cfd31faa1ca43378867123220741b88039102e3a5202ec03f0e5219bc08283831f9a4aac0a48fd108de27243df87bb1246) (ReplayFast.packedGroup 6 0x1ca4819431d8e5e1cec81b400180020bcc18e48259f2e40241408f40904320243fe8a7c88bb0aac0528d6704e90c76968845d252205660ac880b063920762938a108dcf0bb497192e108c61adc35c92d104461c8c88282b3195e1f8425a927b018d05fe0bf81b08dc71b8c373480f9e9e0a047d347eb8e123e0a3dad11d1ca51d0637190210dcf120470e46e388f211ec71045498a9240c2367cde51c460a046fc426d84da40aa353c5cb147917567ce8f45050240622bbc1ab1c8909ae1358f7e8a933d2c1408fa28a2f394c1408e58891b1f4c6e544299ef637bc07c8e56872335e48a28efe86573d1c1408f9e84db3e841408f4884d73c84113c2811ed1033616082228107069c84380de80bb069c848400180ba000411380830c221f2c3d287c7252209b44124083844e0334041826b0e3e0fc43918719163e19f43438fd10f1e3f5a135c227019a34e47e98d3b06e21cec7e8869d0cfa0924119824b0d763f1421584311eda380c23782c10596076c02b8f891cbe069c0d681ab21223a5499c816f125a2ad448d8828844f22f406640d390d241942bb40cd9fa6020c22e92d10e761d049488fd11f9e318c34e80cd0cfa441439180d3017602f40bd89af101e38d2069cd391a76151c30788991dad03367e9845d0e763f44968929118c61d047e7808311e21c8c16082230d72150405e8548818b03e472f408383e607dc478405d800203343e392910c221f2c3d280c504da23a402e808306f20bec2ea83830d0e07cc8ef881d01a6089c166889307de091c21881db04d6447c39082eb87221b945818a1317dd089e02e815d85964a4a069c2c90462224a041c32d16a501763e39291018a2de4968805d03c20cb4899405d818a07cc3e38687252218443e587a504da23a4195911f0d4a020c96882eb0092026c8ef8b79044e0b34194825d00ba41b4191832d012a44cc0b3906080bb03140f987c70d0e4a4430887cb0f4a09b4474832b223e1a9c352872101064b44175809b0bc617a48ef8b790e0e097402e8a3d065a081c069913302f6170424f81d50b4a14040a7815d083e402413e8f9682bb2eb452e8b7b15e605745db432b944a1fdc4f940838f8e1a1c0f986a9045e0b1c88f808313e5089e02492d101360b24113906d23c20ca412e42eb8c22477c40e426d8d0e07cc367869d0492092c1c9872520ca10dc8b792d113fe10c498a826b87222862062c61123be23c458280c104ee0af416080a5058607dc9488b79018a192c909884f039a23a412b837d07963d147bb9017203239a4809803d05d5031630891df11e22c143e586cf05824a443e38b792512031413b88f1057a0b0416192d104d628f413688e904ae3584195914105f64bcc0ea89071e8a3ddc80b90191cd20bae33782eb209d09b634e872520f64192135c943211216ec0d586130dee3e4412c415d8322440a069c7c70d0e07cc30887cb0f4a081c97191b9223e0e4c86540cd8002033405e826b01a641b404d872304da0314061817b02ba0b7416f83bf8ffa297a0aec51705b627c45db8aa7174a236457981d502b9034e13580c502f6034c1f8842b02f60df4069c42f05be034a135c0c5017a05ec13585d50efa0b7416f87ea84d70dc416f8a7e819b09ac066800084db078c62b4159901e10a2066c0cd0f6a056413681e1251e02ec8c8894702f6045c371822f0dcd09b60ac81f30f6a181431087230e3e1c64016820b19ee44142ac88a7169e46420acc7b511e21b4c0ac88f1014a1b4c0fb87b50baa181406688e90c42145c15e82c105861c8c38f882104b200b413a803f04ee0efc23780890b8200bc3168cd1091a1f64547826d05f62464988890692333d1480b8e831eed241e20b8a9515e50efe2a28a6520523dec7369015077e437c96c47b5819a23a43da842e819b188434e80cd03e619f412486bb120e1814597910b005a441438c8cf70ab2229a483c9fd085e1d0c804841f08520c763fe8bc6819b1a7447881f70da61ed418e82c105861c8c58f86b902b2151453280cd0e8640aa0acc0a5125202ec2c785e104e9033627185450a2e464406685ff035605ec12981588f6b0fc4941431d814a1b4c0fb842f18c61d0c3a6902b054602ec13a872307da1ae42a042a38e46151a135c00104d605ec151831d0baa1df416f82dd11d21fac34e867d18f61aea18ec17b06e20c7416f88e9189629fa151c8f10da60b04161928b082e0a8c2ea877d05be23a43f5869d0d2e1c92151c31d249e241a135c26b040e0a8a135c0bb0da60b04161826b120e187430285d50efa1d0c3a688e91b0640ac34e8725221613b435d8f030f6a4512483c371063a29fc3a188e9085639c412980f71c4523a63a18749206123268d09094839b46840e648bd91e20b0494140cd819a0a1c7a480fb1ca522ee80280fd1c2122ce1298b1881bf06b445340d381be034a453d0d92289224e438822f059a108c0a44871983e10aa3f5ca610fd6297a410c8f1058609ac0bd889301ee439472945ffa2ba387c07d8dc88293052472444e3928606ac2ff42eb8d2a0baa173c78f1ea10036271825e80030b9c438800d1042000244cc049018a069c46a4821932e41b43008fd31faa1ca40f9882116f21f1c8ef92910f961a1c2f69167009202dc19685d52266311c19481d5219e1ba41e584db0d421a7c7e5862b151e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5743d1842f0716188433b90c304ee0a6404982cb01421f8c2d18595251a03cc06f905681270b3420380a30382031404981e908773bfc4108ed68147028c5328f7b203e3d247368a631f410de600081050d8e057401587a3085e0e2c39183790d3e0964048811305d63bfa1bcc10506f20002217c1f30d06254c30687c923661d9c0f2438b8002134c01581050546000408286c709a6254c08b825906f302ec86142eb991a2f745f3850317dd095630881970be5070621788091016296a0bfc9370996451461e415d80560fc4949402b80564b440ae810480574b444d881c104aa091c21583ef06f210c4000868303e600ac1b881050d8e0a840bf893b09a610ec34f82eb0e42417c8d98d2c85d70bec96881db05d60e0a12ad2d113620e2c015c1c113620dc49688001020a1b1c33b869d04a60de439291090856024c044849d091e126c1f7843b09f2179c2748c97005507064d8810500021a8449886c70d3a1c94884907912760a84968825503820e0c2b2857911da108c82341c183820a641664735a052387c23f901e8d3f1a7c3a687471fa11a7e7e78749205110a65e88ae2833b12ec26b84d3203e387c4d7842882bf057c0ce445d832a263221dc439087634a2082c001020a1b3434f845d0e6a359c3c1887f86fa282a3c1c3f11aed1cd634f810513920afc34f8001020a056456e81f712b224ac3bf878320be1cd222ec69f00020414366829308ba041434f82a713911cd661786cd0e69208607d8e488d3f000434f81048e6b1bfc372c67f2219005600e80148d3f30bc8a992d0873f0e7c16a45d3814a45222e3c69f0ba5043e15080a123a5041639a810513fa043a0bfc1131839043e41081050dca05fc2e3873500021a0c0f982d102b2043408787a312b230d4887859f0efe1e0c89d82470122435482f86cb10fe4abc34f8d07176e2eb45d28a51177d2086082873513fa04140bf85c700861cd400082d102b225643bf8783104121fe7b68fd51fa23f1439788b105f63f5c19e835683cb27fc0f2482183e60a8405080c709a630d482f410582fe171c39a800125a20dc408282d08ba73f543978fd0820b017c021868303e60a8408280a1048e031c21584d30dda0fbc61a8b3f01e611a42e946e58b8e092c0bf45c78e6a1b944fe85c70e6a1b940ac87a30c2229d2372c5c70e6a1a8690492d08d3f1cdc3a490328b8f1cd40bf85c7189605fc39a85c70d42000416881590f46092443f90a102161a7a350c17f0e6a4b442e3892305a1010641080408d3f25643bf859f0b1e1e8c0f98c350942417c75445c78b8e1cd44fe800102fe0a8402485c70e6a0b440ac80a112b224f406386110b1e167c26984a10f89171e39a817f05a20924968842b086206fc1b8838300021a0c0f98049054202840bd80c703b6069c2e584d30dda30d459f83790d3e1adc35085c70ba6019c5478a1105be22ec37282fa942334ec69c8c309247041c62448b18f1e3f4239ac2f5000205fc14e81f3009222c405080c709a630d439a48b1800205fc024829d03e62b7439ac2f3017e4b440ac820d0b921e8c2abc61123910bb605d870082ff05fc17682d1020e02ec61e817a89df1844668917682ff1cd417689fd02fd0706491825482ff1cd4106862105da000416881590142460c3d189590b3e05fc37686f31862174c94681c101e505fe39a815912b2167c3d1918305da0b4405084ef04ae0964524803f018e184413b87c90aae03cc0bf85ef034e4abc2378f011e0a3ab44588ed682ff096412b8a110f6205fa508c3472281155e0e081bf228113be39a815912b21e0c3d1910f23060bb41688001221213bc1298093068e3bb478285571dad13be000873502b21e8c17682d1041a18843e88a110a8e13bc8a28f051d763b1476b8dd90e6e376a508c9590f0644242cf858f0f46128486a835493fb0fc416743838706490239ad2d105da0b3c1f7837900020dc44fe86f909a605ec2e2873505f628442118c3c942305ec2188bd303b61b924fed2d106fa0dc496882ed059e0fbc16880a106f2000412a8257086200fc5248677242e076c06380f30c2230d404a86ef0d6e127484e85e70bda1f24647802ba2ea05a40158b3e8e6b1cd43a68fd485db0bd417982ed056626c44e4d18302b126c617992d08313165c0c449af8e1240a24d3c4d30dcf16dc3738611113f17b444f46e78dfe1b2c2db442f94ba203453d42ed85e64b440ac89590b3e163c3d1820d0c420bb4000893d134e134c2a3854b0c221b9c54684a482b3056421749a7841a188417680010f4625642c7859f0f0613f449e8941093e18444d39053228a1b2c26584b8934f0004176893d12b2168c2c787a3041a188430887c90cfe269c25d86ed018630c494681a9030a02547828ebb1d5a3bfc6ec8f0b1df9269e5328efe928309442509108927b0d5426b804b199e031a49bcccb1a7209e400c4933869e03ca1c1c809070524be05b8141127924ae37a8d10924f0fc43f24923884605222ffcfcd08fe3f42062c5ff018a380a2d8c5a30b61246e738827d1cb1246688382f0888f111c85340c5818a3f3a0a4c1491dad22f63d1924c80c301844a04371917a0dc2483d0870d4a1f6439248f19f5240e41408f5091d32b1c3ff8ac2917b1fcc40487fd1805229e19e8d5891270c7444948999462358a449d03110d3) (ReplayFast.packedGroup 6 0xffc0bb487d85b221f443f46098c1243724bbc5150a1e2e924abc545148120264048fe71fda1cac7f7480990121cf43988ff2901320247f4487f98721ce43a2904a90fb1ccc3a590488fdf1cdc3a1904a8a470a0c72844779fc23a5c2b08ff088e311c4142828b1dc111c675582891d690be665d8fc481b3038c06c42ef8fde148c5338acb14f5081e15087c6826f04dc103887f05de24da103c13710fe21f44bb837d0b960be40ed817311fa11c423b815103222d5c5a59225245630341b6885d20aa081c4ab49c18c06465422f85449363182486d49af8bd2178c9199166934f459c939498da24a41d23f7ca1b0fdd033e99480ce8fdf1fbc5ee851b17cd10be5ca8bef085e2f9a272c0c12259033e06784e492ef25dc09bc1e305f1004609b8135002125de43f83708ff305cc3fc42ef86fa0bbc98a49578266228489b832e92831cf47e8493d8112369243ec37d10f924de45d92ce8f631ec423b493182a214246b991af109a15ec0bc49238be245020d9c737036523f69218ac491db119423485448b9f03442e748bb8fea48a243ec3e3250d21c6306929a8ff31ffc3fc417f8a5205fa41cc513176d20860fc915886f30fbc1bc48098e4e3faa3d8c8090f610e2e103833482ef05dc1c58fb2903b17e498c474d8a061d32080c50702011b9e28486e6802b09dc00a48118e623bd2214c0451db10bb61b682ec85d710a417547ef81ea2072087c10b021d09562ad82548f7f198c3df469b89ae1a6a3dad18910211336266894681e31cdc4bb40e581e200b407247b38f66478a3d8c7f517351e0e40489f08f033a647f185611fe91dfe2b08eda8ecb088412c45cd85b62d32261c7910911040616f80d1095a040426188390b9a23922bfc57f174d10861e484208aff297c2bf8aa88e9b10fc2d5845b12ad1d061fe92748e6b2ebc4058bea8df348540bc44bf895a116c28188fd11b612fa374c033227112162d584848dcf03446b98839162d1b8e0c888fe8ac712b42b146a190161a822c1c583225d1aae30d81570ef2429431346a18ffa1fcc5e745cf88b616d430d81570ef2173c8de469f8fe62ea22fec72303d9171e4008b0684cf1e04133457f9772236457a45658fee2e922abc7fd16f5150655387fd15511276032909686b30d64856849c8a17200456344ef8dba1b8457d42e5818e4724050859721290086390926e802b0b7417240138026008c5ac401396b20054009802100be2322254d2550405127628a887c891f14842938b9c887717f4217c1910afd102e0688ad2879f05bc6ea434b8c8e49a2133c34b04ce2d721d3caf507b22d6a1a5c7ef06950e2e161925886f3494c254434b86962b4a176c77922f50b9653782db16590b261e783d115b50b1e6ea8edb08fe3b7a0cec60503aa467c317417f8a3a2952015c7410e6900060158001058a0b24082802b00020b1494940a383360eb2000c001014600ac15882ad020b272496840a385e60006082800102b101060d58cb2800304140158001047610ac1f8837080030414051800100820dc406283f109a627042a3410580560bb411080a303ea000408292d10c421e8c01f817f15ba08344ac892b0efe417c2ab417fa5a21e8c363910102fd041601582ed047608c4110819d03ea0004205842b058e0ae4082817b253e1e5c5e941058b8e2b7413b905d0eca0d5408282e50dd10bb6051802b03ea000417692d10382031426985470e462b7449586e685db067405180010e1a0e0c062837d09a6097c43882a10dcd0a8e2828a7a833b0674015823f0472028c0fa800105462b7496881c102b2031449589a68547067401580010cee1b1c0bf92d0833b00ac11e823908560b1c1f8802b04722b7411f80010d46028c0fa83710706031426986e70b6e1bbc8d984e8830b134c2a540a385ea028a0aecdf904f23792082c88f111642d4864810504024094735911d1f3d04167a787b51e4d033601b89ca8147028c066815d041a2b74310802b03ea00043d18959230624ac2c7859f0d561dfc0bd905f043e0ae40c2823d045e08ec2e381050d0219fc25284e909fe150417585c4830b000401580cd02ba256435581f515ba1dfc82f892b0f46443c8c1820d0c42087c1fe8185020b1bfc3658104830b1a0c33f907482bb05740ac802b058e493a0bfc6a903ea1c8c773415d819a1e8c01586a900021b1c31081f5043e1c8c163802d163e1bcc27740cd819a4b42082c25522ed0336015924f019a483c11d84230241033608d931680570574015815881470004049c0bd05d900ae0828093056e0004082802b0126033414f87a30c421b1c0518251022a00fc49e82b50fc6163c2d185950b3e127c30887c9239219fc2658c31251a45140d481850129028e00081050056057404980cd053e0aac3d186c702fe24f4391871f056a10bc0e087e30b1e167c4a084a704b618443e4867f063e24ec1d3819d0a16028c515417f85ea024a066c11d09a60a8a051c74709461b8c5d2880d17b9024e01581050e3e024c01586210f46000437c817b020a1b1c0ae842f0de605fc391802d03ee0332049c37900020414363815d00561e8c21786210e46024c12c80a30596028402f87e3258a18440548b408147000412c80f30716057401582cd01460702079c2990ba5028e203843b0f6207a2049c10500561c8c1bc80010d8e)) (q (ReplayFast.packedGroup 6 0x140c21f85f90a9e121426088db11be44f444d816d02c50de60e182c4864b4c348d542e596f2362c68e42c5876a454c0c18bff076a04dc0bd88a9172906de094918a83070ed494983b5036e04dc1fc8b950b962fdc2d68be70bf2153c1bc8c010f3e1ddc30c8a17078a0b942f687a70f4a0c940ed81d303be10942118ac3160629ec8ce819102a210bc42e88631066257c22c87d703061c1c2a58d33130226a4162803f04b90c9617285f1078a0ed489a913302660fbc56181b707f22e542e58bf70b5a0de46008be7160606448ce905510b61e442b342e5876a0b9417b83b50f760b9630883b5036e1f2c09b817b07f22e543e48a171662273c365867f12762f9c2e58bf70bf20de4600879f0afa29ec1af82e523160c9458188f9034e00fc69b8ac3085e025c1598d3285cb29ec1da81370356011c0a3832d13522b0c0028d3305ca10bc5814325876a06dc50b81370afa0fe45ca86110f921f2c59889cf0d960c9453d867f12762f9c2e58bf70bf20de4600879f231644cc58181db08462b0c197842f009226a469943258c2204dc0bd8323064a001489985f3084a09e2357c7a907c6028a2bec611160a477c8868b311dee1b3433f865e86f31c341da41b7876a06dc50b81db1a6e021c49741b7876a285c0db81d301860de20dbc3b506fa2b0c581815107f22e540c88a0b076a10ac1e281b710ba243442888a10afa0fa417d457d94160ed421583c51586172c5fb85af0ea226b4176836d0ef201bc099820f069a097417e86af0afa0cca1fcca0b076a0fe49014a0b85e60ed2014c1db00510ed65168a2518020ed4505817b142e4a444d1892a945b289460091ed076b2ffc5e283b5144a3004505817b19ce2e521dac3b5000128963fb8bc4840f081c19a4a0b978a282c5ff83b90001282e5128bc514162e52430c3c910c22472512d10d23be19fc50b83ed25a1288688691df0cfe24ec10691aa925f030c497419f833e00ba2b2c56517c109e600c8a2104f609e46654a219a7209fc65f4a1d9c8e029455d4a1b836a099a50ccf771c36404c80b8e7d2031285602381a918624722509d0090f2640c2502c2831f15280e5028a031fd9281613d82891f75280e1418f8e93ff06bc79b49f9a0563d241438fce93eb05bc604807c88e311c47818ead050e3b5a114c6d30cbd006e00d822889cb006c27249af803626ba1d8c01b076126c600d89b0934f006c4d340cf8036033a074c01b01d121c600d887081cf006c073437980360de24f9c01b155924be00d892e81db006c07649eb8036450a464c01b1191073600d81cc93c3006c6e049dd803636aa4eac01b14391bc600d86f08b93006c2e4492b803624aa4d5c01b1355274600d8b3e81d7006c07542238036088a06dc01b01b5068e00d81a2939f006c8d94085803602124e0c01b23410fb600d83ec934b006c8bb49a38036438a4cec01b224d266e00d8d1a932f006c5cb4129803604a24c9c01b1a1d24fe00d893e8727006c1c94225803608924c5c01b23ad260600d91f292e7006c8d849698036459a0a0c01b0281245600d913a91f7006c882422b803608aa47cc01b2105235e00d908c91a7006c84748bf8036417a32fc01b0cbd00be00d802e91530edc00048278c9a49b23fac7f51ec609fc7dd47f585160a0c79640318fea3d2c0188fd08feb1fd4142828b1fd91fd67b182891e751bfe13d8de08cbb3d447b382891e7d196e48a8ba314b5166e2ca859b1861195e05b80c30a09194e6a0917318dd141600d91a120ad13be27785048c9700e409f45d185f61b7c36e8b608b0733f45c486dd1715141658386df15f90a8e2c18505054614242898be685470a8c2c1c8bf0b06144428a8a6c8b0722fc535852917c514165f785050a3e2f92047d1d503c6023c4e0419d821204740ce44618b1618ba21cc7a9182110de4b489cf0a52274a0f2c1e3232902d605a817a837333840bd41b58c0a075492840c799ce05ea045c5dd24b500b600d81f7243100a600d9135028e0dfc0cc81970115006e014802d0036195c32d865d0ca6192c4ff8a1914421fd49958a24805b1ffc3fe8a1900532b3400dc029100200a400d8b268053031c01686970052006c4fa8137018e195c32586fd132e4b8a014c1b9036a00a43fe8a04805300a406341b5818e006c32b864b133606d409b86fd132d06e64d280c7133a04dc2e840c78cb6192c00d86570cba194c4ff8460805300b432d865d0872192c67b8c708047180c885401b804600a4502801b0372079200dc8a913aa00b405e89810a6641b404d801b196a280c4c989f31946268a014c6530cba196c325865713fe00b421c801b005231c439187f3101627e2014c80b13c1006e0168697003600a409b81e3232214cc0634023805a006c32b865b0cba00a4329864b0976160c4ff860322161aec34b809b1016008c09b80c68047006c0118095086e27ac4ee898b12e61acc21f89d08b0712ec37f802d14322854301910b140610fc32586530d7616b401684370036008c34b809b130202544c9851b00ee38c43c7879723e223e447d88d7104e160c46946ff8cae196c32e86530c9618944ff81e5026e1fd437f92911449284623c8e2c94170ecc00041e58cae196c32e86530c9607924fec4d31291272e25990e709b527261fe91e687ef133c6f8422987ea08a41fb43ff83aa) (q (ReplayFast.packedGroup 6 0x14748084731994a303c6548ca119621cc44c8412f825e0c6255ec501054641cc1774ab99d923bfc13f8eb0956f3ac4788828b1dfd2a3642785f294fb165c2c9855b14f917562c6859100d9148e54685d48a2f337428b828b0a4509b61368ab705060a2c7954ab79f6e09fc7af4ab39bc20a0c6f545238a463372556c27f1911271e3f387e50b1e271a457cfbd206e09fc7b247f5825206d2274c42f0d9613a43c5c67f25fd15263fa8548897f22bc3c584be88471b343418422954f180c2c58a40953f4c6c803878f201900964f09108802f009400b8b2a953b0a147944a8d951a0a0c13f8f56951b3ca41458fb0951303a43ca496d8956261a48fc0b124d62aea305c41b0001086648f821887cf1cc41f344b38c8e12ca286c96d0a19173e28785ce81a7182c06941c7806e071a31dc1370c7528160fa8a04845307dc114410f8092043a431c863026d185e0fc87570cbd16f6150857589ae1a6c1aa85bd0aea10ba25fc617097d1cd63b78734834726d40d14083835a020a4eec5c113b925364b487ca8c9b19340f9865908462532542cc5f1bc51ece00c83f587ea09ec1418d4c87eb34e413e8d82862f17041fa893f062e1ecc18a89dc95072c045d04a7f9b920a0c6e34a7d80da00ba53dce19050637da412c82514f63c941458f9a94f709fc1418f42949f29ec2bf83b315ca293c54f8b9111b22e1a53dc3b9076e2dd456f8a4b16e2236454c4a6f94d632fc536ccdf0512332a535ca6b050a0a2c6a64a6b9b060a1c69c4a67956600646c182811995297e26484491339296e4ea889a94af33fc68287c119e129465998edd1c9603dc6ee48e191c2157a51fca3f1fd1052e0a58143005d28f65288a57147a378a52bc28705123792528ce0b1bd60a147114a3f85163ce251ec28b1c0528ce0a1814b005928b627e84fb0b1a481a512c6c3013209a2502c0a100d200ba4c8c03707cd1f3e02b87cf05e1248e6a190c08da335246a585f2831316240c442298d3a08a228fc4ed0da1081623780f502d6081224ecb5900be1272102c4b1190a14cc2c6820509f2030c8f0451d88fe11e470a417f8a3a05fc32d451d8a3a296c29082c48a3b147c28e8a5c82ff248c41c834f02fe2eb241cc51110722972491c2c517560d3c2884529922a457a288c511176a145452d45118a52144452b48e985b60b7451d48bd826200ba051c7a901451036331840c90ff1b4c13a487d8d060ed2404c80910fa3f7413d8fb090fb0a245024809a0323e7413e8fca8caf3f6439e8fda8b9b1a0c0d245a99d4238840b790068a17202443e873f10fd12ce32784b313150f9e33384790d1e16a21b9c68303e6069c0d690e712a6264c4b48c30838f199c23f8c6482ef071c5638177026e28920e3c3e702ef0dcc5448325159205dc3d18611038e02b43e583c789a632d20e3c2c5064a2b241b98a8902ee4ba4516417786e62a241928ac9080e0dcc54483e502ee075400041778a162a9c1f2837315120c945648991038e05dc32b82fb153a10bc55a83c72031142e1f2837315120c9456481d700010f961b98a89064a2b2428585cd158e0edc1dc8a9d154e0f940e981768b9b142c1b98a89064a2b249748aa70766201c54e450b826e2a9c28583e7826e2a9c1b98a89064a2b2445e80ad101a0b121b9c8e9058a28cc1f382fb064a2b240f1837287cf0c9456488e9058a28cc09b85cd158e181499b81e323aa2af41f3858f0ec22a741db83d307e210b43f18923203928ce2e68ac7144b200455348e98c4a23a42e6c32515921e8c30885cd0ed61f222e6c991064a2b242e68a25058a28c64d18e38944b2894516c80d154d17361928ac9144a2a9c3d186211322443c9488959041a0bec495858f122a34ac54e83b3101a0b1449485cd14652896192870d15910c9619287f7154d0c963e8924306f10a4e04d802925a109de16a82d7015e0a4a103c277064905ee103817a944309dc5104a1584ee285250bc27715c1282e13b8c18834b09dc0d2482784ee209a4f5c27717911826304817a89cb13940bd49b1936205ea09bc13702f50e2e1c5817a935309dc4d449e184ee2e021afc27706bd174e13b85d2917b22f40bd49d584ee27aa4d6c9e102f5269e4ea817a8de31bc40bd499384ee3482495c92b02f520fe13b883e930f09dc582495f84ee2cc2057c277015d251613b90d0927709dc69f48df84ee28fa46ac27711a9086e13b821a91b709dc69648a984ee24ea184c2770611226e13b894490c709dc984484f84ee482a3ebc27725c11eee13b91928f3f487c0bd476999b205ea389cd6102f51c0e13b8ef68e0309dc7ff46fd84ee36c22c2c58502f51bd64c9817a8ddf340c0bd463b8c7605ea30cc2771639169e13b91b88afb09dc8d5456784ee42ca260d07702f51216377817a85430a840bd429d853a05ea14ac29502f50a6e14d817a853f0a7c0bd4299853205ea060c0c102f50a4e149817a85230a440bd442f84ee1c02211c2770e0509d613b827487f31bd40bd43b584ee1bf2172c9a702f505b64278769189d058e1bc82c502c62a0c30281e1246e31ec94786970efa289c3198b2517c22ff45fa850102d9058e389809b1252078491b8c7b251e1a5c2d387f7154e2eb45d28bb7177e1ddc0b1416d85ca02ee21f8efd0a0206c409980bb023a261c0bd82891db5036e06d84b682c7) (ReplayFast.packedGroup 6 0x90c122822d053a1a0c00581f30b26165c04488a9085e059c4cd810900d9059e2c98b2b135241fc2a28a651949022612181f309a602dc53e82b70976090c2aa800b219e1cc2042c0850642155400590cf010a0c8c1a2808905360a0c1858018811302142aa800b219e0c841918690810b022414d830b0032059c196833105060212198c241048a19aa0b3c30b0032091412085550016433c12181890662368c6b88c831abe36cc61b847f02de059c1c78a9a86630a6c1418166861701240f982a5014a0aa41218a7c82cf091412085550016433c2ca85971ac635d46ac8d7d048608b42098c2311320d84678847f067a2a4a09ec4330076033476188c4811317ac2f48c1680170ce40058089027a1edc2aa830b128d022609e87b7001604dc19888cb112a002c09b81670662232c3e685970c0e04f40288555128e1a240f985590ab6162426780a5005e24f4044839d045245e449787c11a9a320c61b884907eb05bc0bb4331801601442aa894703e609143c54167865a0c8420d813700160fd402881f30ab6232c0b3825d01120294017416780161f342ca859707ea0c841b0832d027a059c8bc8a5706621b743e088a705f50cc61988d4c87eb08cc118852c827b15540058947027a1fa4385839d8016155495683290d1215641968167064609144658229125e0e741fa8d4c873b0a24198413d827a0ce612487e8827b04f43f4430ba0da056209ec55500160d5409e41678b2615542c4800b099a232c35b8338827b156c09e81670616002c02885950b2e0e7414a89eb14e20afc96a439d801609142aa89470f661c2a0b3c167027a0c842cb800b0aaa1fa495690850926156c2ac8319128e1a240f985e904661adc12288710f9a205c4658339073a08a44978849085610645e548cb8aaa0d543d9481799d228bc54b9205067e1a4c1f18d3c8f9b1f3469a47e9801601442aa894703e61e2a3e6cd630aaa0a241aa8d708f17156c2c480b7099e24f4017469396b60db455441678aaa002c3858946827b155400589470e1604f416c800b00a215544a381f30ab616542c486930f660cc41448d631ab2133c0528d79005e1d140b3893d04660bec19e8cf08d27002c1ddc55506a90cc600582d900a215544a3868903e615642ad85950b1235c46af87b3099e02940178167127a08cc1148cff10920eea09ec00b0aaa164c2c4813d0d261334198866a8d27002c09e855506aa353209ec13d083634d209ec13d07ea106e19882430a590fd600586d900a215544a3868903e615642ad85950b121ecc26780a51a8a00bc0b3893d046608a458787e91aa104f636c813d026e17a42ec87cd0bd60a6c69c8d31052a00641d7838f16f904f614d841b1a71002e005854c810b06ac64d400b8016013440b81f30b26162404288cb0f66349c052878b0216045c53e8233094902162c98589027a002c40b85930b120214252849f0356045c6938096810b205c0f985930b12092c558823309424aa408782d08017205c2f585e90b2616542cb858900160c8c19483f50d261294842854d155a02141228019075e1ecc69a8d310466023c517838f06c2243c54c4aad8d2616242c984a507ea091469c46938d260a84005869304861a1c40b81f30b261654125823111521ab419c8aed05a11a4e2a68243010a1eca1fac00b06460b64556808500321a4c1fa854c957b02d4017469383e62bb40f782a104f6092c1188c751aea35f46ac8c5519e200ec219812701321a4c96c4aad810a16242c984a1094a0b640f9854d0f662ac4087823305a120862f585d90361002e465800b010a00646aa88211b19232e2c98589027b091412184a4801711bc556865318de35042af803b118a232c877884718de04fc09e800b024e34c418d8d35145e092c1188d4925ae33a2556c08500322ab44108d74955b11bc5568c750abe00ec4678831157a1e2c08d8c9a957b0214024881708de15343d989a90d0622a462a8b2105a208c46114aad810a0064410c27b0a99021640b81f30bd6156c2c985d90b12349c0d880851a19205e385878b0a7607cc2f4804909a6205c1258249046609143d980a514fa0afc7078820925f06246c18d39113236243968176904310ac0ac48178f16134c024870b03e6156c2c98589094a090c3d980a51be200ba3c5c5930b121284125849e8dff2ab464d45e38d1e1a647e882331ed90dde1bb88410dd117163338ed08b3b17143a3929e86e72a141428372811f0df404743738dfe378a17bc6111835023e09b82f7085e1844047882112be1f244b486830c2244341f4898c85ef023c09b842f0c22257c3e4842d0bd2178c0d58373066d023e09b867f125e18443e1808f0862483c215909b03a6069c2ce835f11524bfc27482f725ba26a430f804904f217ca17bc4e90b6e2af400080bf817e439c6a3827b1a3d02fe00c827b1a89023e04784252525023e49786110f1606c42f785eb017e10b42ce867f026e22a43e182f723a20acc024808f0b6e2af455c478b817e24bc216859d0cfe04dc45487c30c22011c0d4832d102e1e2c36590e71762162c2c98001003209fc5628115023a4a5425082eb19ad2b164d48abd0b6e335a3c5c78b026d24be217813686ff030c05b802e861f0dfc497422b861e08aa53dca7b1c212b0e6f98def050637b24c8ce3b1c420a0c6ff451d8902)))) (q (q (ReplayFast.packedGroup 6 0x4b42368a8e86130aac722418d8c421f8c2c78595228a1fb2088c1b7004a49f4003853d09a614cc076818d20da089c04d8110844f026c527418d846a08e4116816986721522088c02501da001c29e84cf09a61f442bb906d0976311c0888241048a090c0b4818d132207963cb8a7a831b059c0c6873b10d106360bb85a90e121e5c80141699d162e0c7ba83f51585059e818870920450446979811100821d7c19b824f0f1e1522088cf4d1e4e3c847a787290d7e376c6e581671bc9010602091c30a920444977869510ca43bc63f82170d9e059e0298b588223089c7bf404199d60a047d44025800e41b430084bb036e188484489490c6616242c785910b8604645238041018606ac0d386fd02d207b43f389590fc2293c15982ad0bda1eb40b384d70f76264c01286830cc24bcc088818d06120c2c0f2903b07ce409a185ce9d07ce3a92184cf4707ce3d3a0f2c67310da23342228e6b204a24047bc418d9ef639b47a48901205905a60038601129216240db86330232291c2e1858f0b2201040d386fd0356030c844906d0976188415a8723056244c43f18a4f0bda059c26b830913260094341816902233d2c81090351d4204443394169953e1e3c12690270fd6389a0b3c4db260e433c59185490f1e23c2020c4070fce1f8c15b92ec800f01048f4858f0b82170c003816705b206dc65a9191252207842f082b50e46293c532902b202a38d420a81e4800f010484491e90b822c942e1858f0b1a059c0db87e712b2457c3f082a70bba17b431984f7023229942d38cb5055a09b40038a4f048a40ac7bd901f1cfa40a20b3c42f06621e8c52088a916290106310830b041a03b4020842f09d21e8c8a281e681db029415387e520de213a020d29102ce06dc18587b9041a0474302809b0fae005c1af82d900820d9c1268235049e1524076840705660ff40b481e5031a2cbc31885450b1a163c689418d8a2e181408e86210fa206ac31581a7031a226c02587db151e122c78f418d831a19a43338f5a83cb38d42c18ab509de0ecc210418d915e1a3c397818d12721c443618f2f1d220f847b5418d8d1e204c87686b507822b0c23f8f8481db4a440db89c701da41bc29181d50c920792020c16706161ee408e8017031a271c8378040831b059c18587b9041a181408e80170c420acc1fe8cb3008e06ac8e88b2f0c6215142c6818c82cf0c2c1068605023a1f5c3108049048a349c11689a923a20b5c3ed8167041623ea185c11d0fae0aac38f82b50e461c6458f85450c9217044c093110662082c00b854906160ce63cb8824866310bc33f8e38861739740db92910a460dd40f2c1e506320e1c14e850d16f90a76400855683cb160c2e883d309dd06de1be81b683bb023c30084d30c65076608e919083af39dc73782831cb506de1f881e3085906262058b5482fb275c3a487ee82cf23b4356411f9f9a380c7e887091ed9032e36986c715750226400880b150102160428a350ffa05da042c0851452202c0bb4085809e1c3451b406d80be00ba027c7d1070618943f98162805302140be804f00520222027c085009e059c4b3806d130a021408f89630b66154421a80cb12e24844355896a82cf02140b3817d901a25c20b3c06d130a452c044c0891305047e08f8965010a25841f781b7009d0216042811f92e2032e405897e810b25e42198551086a02144b383eb12ca186c4bf8089130625440f2933722962cd44b18501190226144ba81510eee1acc2c340898ffa25fa042c9790866154421a860503c625fc99b8a590b5a01b44c281d7228e25944b18b352322186c41e89750a0223441ae406d8fe625fa027c7ff130500ee0e781d903b601340f985e70ab215542c98a590a5e05f4576806d009e00ec6398c6f190e30fc20c868715de03445d984ff0e421c6c32f404f83ba000201dc06d03b2155452c852f03e62bb40e781dd03b605ac026800b219e013c6a08d351aaa313401d813f1082182c2aa800b219e01346a0803b0866279c57780cb0646049c698404f83e607642978aed03ba013c2aa8a59009a3144042870b09a60a246b840858aaa29640268c510016152a036c55503b601342f485d90ebe1e4469a8d630f9210743de8bc0809f15540e781dd03b610645778173177901361798243048214bc027829b048a01240f981ab010a01341418019054a02941548a7c809b013c0d5824500da013412085550016433c6d18d711b6630dc641847f02de2aba042c04d0482155400590cf1aea308c44c8d7d08fe2aba027c29b00da208419683310616013a036c5d90b12021404481ab00da18ba044c08502ce022412082431842155400590cf1ad202140268245045a01b408f8d6f19da35ac28e8a5917b6148438441678482090c0c4804d0aaa002c86785eb0bb22abc0bb81b103c209140368a590a4e36a4003847f1b410226121824103e6179c2ad859311320124036808902ce03a427c4167809a1554042811f14b20a7411680490486090400581f30bd617a42ca8a6515060da41d980b714fa0aa415983ad019e2d22044cc7d02de001a042d2d10d0607cc2ac8cf704190136042806d05e60132036c29d0d06002c2f3859309a6047408788a925ed013602685eb0bb213ac0d880490482090c0268189023207cc2f5855b0b2e07a4075840725a10136042804d0356) (ReplayFast.packedGroup 6 0xcfc15a901686ef0cb41918ea106ee3fea0f8c0570232012415989a9202e12ec0d5833f05523a840b78389042640d44398323218a3fec51581f08bb305bc2d9c1ab1d4116b634a8ef10d690eae33c89d50c2e0eaa2d4c42108e101b601f80a100d9147e263851e89cb1394547428b851600d473689011ef5161e816828b1ec1160e74e8e8b1d4239f475145679d323a541458e848aaf133c0258a088aa32a8c5d98ba1161a2bba297c67f04bd14b64528b0a86b301dc1ac45299d123a4c13f8ea4876b180c4a6425f8d9a0ed20d1c25d0442097c10588d7034514768028fc704f63e62288cf591bd11426030802e87d7134c26580b7017a1844312861d2322078c65a89fd20da069c2c4858f0b16240c898884f07d6058c1e582db0a120e3c286c72103d914262868fac89ef13dc2848e2a8a1b09ec80a4509a07a11fc82044f789ee38a4240903e89ef11ec50844eb83ee193206bc567151903564fd89ff1912324c1428c9a8013035400480d689c7210c973430f99c62b646a487271aa1021e043830e89b730dc1448c22899b3e341418fce89870a241418e8c898309ec70044bd9d2209ec74c448b88da280c14482830e7a3e32236c46d0e8a2502236d0290e7e3f3a21acfd320621ccc81b441d928e45c4867441b82de0e221a2c019068a09ec329440b9cca39842b08e3e87b31cf43a58fd2874730bc1d28c30815f17c42f285eb0bbe0e8c0574317862e3efa1d0c7af109d0de63088a1c862f197414582871fad003e3a7800e862b158452c412d84961a74065872481d70b6420d8abb0316108407582d907c64a0a075c2d908362aec0c58421035a069c096846d017a0c543d78d0b0bee0e7407582c505ba1442075c2d9083604b423681a703162aec21083150f5e342c1ce81ad0bee02941fe840b017a030c1f38173107223a44e0831101d50c5616c812d08da02f455d80a507d6033c1628173062a416c474431585b22aec096846d017a0fac1628173014a033c82d8af2825b0b6420d8abb031602940d684210356069c1f38625036a078448b843507d605dc1bc816305b604b457980c3062a0bec1ec928b057e0e841608d0b08390c565798273127e0c5401780ef176e23645d285c112f60c5c4ee8753151110d616c841b1576062c21087af228a10d42638a46886b0b6420d8abb031606b421083fd034e10d2236c2d908362aec0c581ad0842069c96883fd086b1d046974421814a159c4279144825b0b6455d8a090ba628f416d80fd073a1084025812d10b2023412f88e305720af415d837d05f64a2c8b48af3152a0f648378378825b0b6455d85d3147a0b6c210841b0316029435b86b913aa45142b3851f123e04b429a92db1576062c8a286d7014a0df4431842a884306ac0d3854b243a245c03b817686f336bc5e681d306f205cc584441388260a1c1448f4e883b18941ce862d25f628b42e0816305b60e3a20dca6b14d9104e81b82851ec9102e4e486fc85ef19fc11189151b3d0b3602f8063059a21fc16a429f927e0d92103c29f23bd004e3b7906d0c0a18740da81d5196a4c44009870b016e134c2c48207142e104c3e341d98d421fcc40592d10c0607643a4872f0e8e1acc5d485c1221631b45dd8a6126220e6457b41d983b21c2c0ec880b05ee1fc401242f781ea1fcc40592d103b227dc35082f715ee075465a80c1016a2cbc4d5854485ef1fcc513880b08162f0c968809b155614840ec86a10c06054417b910b0d3e01dc21f84c310390bde5138521178617e42a7809b155627dc3018bbb095a26dc5d485c1083612141fc89d10ca20bdc1b68b5d0d6e1c4a17bcbc30a9e289c2fc8521177612b420d89b7175216e44fb82f700de0d544d6441ba3be1f2c5bf879b0dc5102e9688cf90d410bde5dd80d11262257476083c5031e13045bf41d983b24b44350880b0fe60bdc836869f0136102c3b780b71556477c53080cf040a01dc5bf82df17760d6457b81b503aa004c209c32d06610bde3af87f3144e1b7c968880b05ee00940f08c7b251e464434f8bc30a02131217bc7f3144e1b7c96886a10c06202c17b81d515ee04045dd910b0d3e138c5788bc285ef4b4440587f312862cbc5e18af10d3d076696886a110161fcc71b87c711b61e9c3d48c2f08264bfc513816d24261a0c5e1929f03b2005c53082f703560cdc19a841986ea0c6217bc7f310164b4404d8aab0d422cbc17b869f026601dc64a41d983c20762209c6a10f8e102e3f9880b25a2026c55584d320da1dbc65a869f14c22bdc4db820517750fd67d58dfb08fe3eba1f5c2df05ba00921f3c1f303ee2aea1f0c4d3085d0f4e4a78cd4875b359431843a78812286c291439d93f228fc14482851ebd0e3e4bb8bb70a4e2e7a1c3c6c7122903a60748d99005d0d8673884bd1cd50d761fe8e5c867b01244d443398f52213a06fc1ad21ce30c406f43318d9e2acc145827f1c010c2e5ce8509173d0c261d38bce844f06b446a418d9cde395c53f8e7d1cd504b60fb82730a51044640788ae819f18448ef8a16808311fc7834025809e2982003c9e5000e180401284d31b2a06dc29e84c7099e14cc83684bb02220aac15a82b1031a1ebc3d587d9044e026c06180b7061218ac0d58c47008204b41ba80ce80832a44120824d049e4bcc19a86cf0a921d7c0208f470e123c82096c319003e)) (q (ReplayFast.packedGroup 6 0xf4c55d414f83fa3d3200dc01b1fa640ac008814f05523d3400882af1efe00d47d28079051e093c804407985e221e441786c300ae01f403c850f0a4e2f5a0a7cf4d006a40ac3839031229a211200dc06f00220b6455d801b0576096200dc01105b22aec3878f4d205603f401a87cf08de11ec811867b0096171422a40119e9a39c40088fd31576006c7118035029e40ac26f873900122ce4447888b216a242431b92c280133f4c81587391ce203dc05287071b06361c004828f201207ac7bf87cf16de120423d86bd2062408c13a8f2309aa13241cf41eb9fa640ac39c8e7109be03dc38385e71b06361c53984fb0bb617b42f7889b03d50026815873909be03dc02a85f700f23dfc414882f106a242444880090c7a0ba41e882b92031053e73880111fa6006c71180f71e9a00d402a8abb0bce053c0b580791056219c0128557046f364c811414f9ce200447e9801b1c4603dc7a680351576179c042814f0aae408c33a828f201208dc257428f82de43c211bc0111fa639c400d8e230bce2aec2ab81eba0461c5c11e9030829f3f4c0128867111a1cdc59c401b807e00447e98e710e0e179c00d902b01f6137c39c8a7320e613f448882ef08d62d9c04a401b803608fc521401b80222aec7388f4d0bce3dfc02c893510e6219c00d820120461bdc267849525be40c4014c78f2071006e2ab8c152045004673880111c46006c1488fa5223a220487682370c15006e38380111c460b647388f4d1b0236141268029046e0944804902b229a3dfc8188b6f0d7a1b0c6b68fa5051e16d43c6879308f211d40fb8a0b110e206481c90230336053c1a0868500360bea014c0111c4639c47a685e704a240c411b86691efe07ac1af8429005107ae7388f7f1e9a133c014d023007a2402008c06f0021009640d90310dee080481140119c4639c4317801101f240ac7a68035004a08e437b8f7f180e408a012cf4d1ce2388c317801101f23c0c0d58ea3205600d402a90310cd2009411a900902de080c4fa886b08de11fc42390230c96157491a40259e9a40c43348e23006a12bc73840119ce23d342f380010c4a026c0428011000e00944058162802300042f3802900aa07ac148870b1f4a0264442911d09ba137c440902b216a151440d85c1165e40c40d586f71d4626540088a588c5f00040f18f028c37016441b460b87823dfa1b5c2fb09020dac1b692cd05d1181e33c86168b2f40c40e39023099e165a2fbc0570d89179e78185d983c200022e2d089000116ce11d8f7e8b2f01bc818820f0d2a071c63f825d204621ec869890b08de0ca435a86652071114e237847f08a6408a2acc1f707db1ebc3018e371b2a19fc1f644b587fa49fc1f6410d80be04345ac43038d2a01641a18303042d11860ec877c88831fdc5fa441b80824bfa1d6c5d704f228521cbc55904f207dc366865e869702c406a42779e6a09ec54e410b84f204168a28c408153288c3fb89f08083184436486cd0d8e1214376808f0082042c2f585e5032e066c0d4836306be474401f804900960d2c1cb8cab020a18940f383ad1966286c127823504ee02a431a81d902ee058c2b2807707ea386c13f8de6875b08741ba83ac869718443768363008202fc36586c7083616341cb82b30695106e3768363008202fc36586c7072e0acc2db84b5169d0e5e3668041090a1bb404b83638cb2042c0cb89a503361b1c87c410b8dda023c308810b013a439a085c0bf0cb20d8c08581170166184402081b1008e156c53e821f13490d8e30880410362011c36486cb0b1602fc37684850d8e26a41a5c6310b6d043e6658d7518aa362460a8cf0808302fc376808f0d96121436386cd0d92196430881ab0236069c00b83970b16439c503801906aa043c13c804108de0d2c2db809b041a07640bb8363049a08dc128841b04fe358c3cb8d7c8837334c65b8cdb0b8a310a1b1c593094a093c44c827f18d2304c0b78cc4869709e42c985950b2e06ac03682b3055e1294051824f06c632ca020c11b04f2164c0d5854b0a8a026c25a85a705660abc051820d0b2a165c96a834b1436365c67a8c271b223674333872f0081043e2c986c7021e002c68a40bf8d961b241c880be879f06a40d584608723184431981a7154d02fe36586c7017e4274376808f090a1b343648611013a46dc1aa8391034e037c2c58593001609e424f825109410e4636586c7017e427437684850d9a1b2432c861107220d7c15191fb1572012447c43918d921b2c376808f013a095432c81bd1349036e73f83cf1da902fe376808f0d961b1c3648659013a095406d83910cb21b2436386ed011e106c3088485013a1b2c12a80db017e069c02485eb23a206f447c40bf8d9a439c02680be88371bb432c86c70d921b2c04784850d9a027412a80db25a208348a28ab881b7036c05c82ee81b70bac06d82ee86ef166412a8762862b046c23841f19236397a03fc1f11fa200dc037843d00fe046c083802b1cde2c8441588c70abe16ca03fc6710ebe07c47e8843d00920ddc7d1827d206201fc4d481ab137a39bc75080f7062901fe01b806f087a07cc26984bb205200ac07e8441119e20c403f8b2100f605bc73780531d4202840a54377809228240d584bb08363a820f8c22d0bb206ac7be8377206a07c47378057006e3a842b0813f108243bc1e082132066) (q (ReplayFast.packedGroup 6 0x330a001c5e70006000400486051b2a06dc00883bf14b9004600080090c0a365400185e70111002600086250006058c31781d88007000401680091fa600a47388f03034e004431580f71c4600fc302809b000640dc2f38d831b0e010c02280950a8a01843ec8d0a808b18bc04d8605005239c400880091fa63c0c31581a7005a010c0ea80f71c46000c81b8d831b0e126c29d903101061d243ee9019082e2bcc0688bb6808700247e980f71c4600fc0088003206e179c6c18d87212204b434686a90d4a40c47bf806125b21d2404a887b08de125448590230cce1ad2016c003206e360c6c3860500123f4c0148e711e06069c84381d5002218ac07b8e23007e18bc04d83e70bce13b4299910b0e461c842f985a7012a01843ac865f00e62aec13882c1203207641e540298052075478140298022000c81b84f10c0a179c6c18d870142147c781862b034e451448383de802318bc0048fd307ce000c81b85e71b06361c81580fb01fa39c47118f03014200fc16590190002026c0d381ad03aa478484392c50b820b0c39084f309ea1c8c55d824b2062127c1ec8689133a0f2a004c0091efe000c81b85e705563e9478180111c46015c0219009005201141228049206200b434a89a91ce206ac8578ea310f200cc0b7882f00fa11bc23f8050808b0044711804300123dfc8048003206e3d3412d8035056a0adc80c8e71067e03e41c6902b10e61bdc055402980123dfc8048057000640dc1558fa505363d340149031008a39c41599019067e084c4ec8872808b298c07c90230dee40aa021c24f0022388c1208f4d006a00247bf8b11206100b60088e2300123dfc001903709760adc738816701f2133c8154029889e206a012c09b02ed004612682510c85002600182b1206d000e0088003001208b40164009800600441168fd3004a40ac39c8003002208c41178233043a388c804836b2061000e012902b1efe019c7e98739005a00a47118919008a000c012902b1efe019c7e98739005a00a471185e7057e3e940278dda800700a47118f7f00ce00b4012902b1fa61ce40218e7116de186c361800300123e92016cfd30086009481580110e0e179c07d80fd05b601247388e231e06028419e805f005a05fc5b381d512664782033c0f100ce388c012902b002209148189059090204347388b6f0c3618e40018c64821b004407880671c46009481582412012179c154828f1f4a021403c814700663a8a078c0671c460094815801101f239c478181ab05523a8c1208fa500664024043c16f00f1019e121801080a3434c81140438a9a0042012c0110a9a00440288f7f046640c40148e23004a3f4c02180f71ce2179c19e80390976408c63c866708fe3baa028c0291c4600947e9804301ee39c40088f030bce0bc44398843118e014419e8039035612ec8118ea302ce1114124903920120c8c3748ffc80a300947e980291c4606cc0148e23004a3f4c02180f71ce23c0c02881bf05e221cc86b8011052a3e9461483850d86028431785e71b06361c1708ddb17ae1f4426e840925ba019c03580870c56169420f83532011021e05081bf00ce0d1c1bd81ab0e1642142a14051804a3f4c0148e2305e243bc44580f12031011620b9018808718bc0148e23004a3f4c0088707008601141198f7f0e6e2462022c5e7086a2972021c0432012009420f8fd2808700a4711802500221c1c124822f086a165c7bf402d826e010c0f980a1067a00b41a792c507de074c282402da3c2076c04340298022092c818824709c1009600882410486091411690091c4640c47bf805705e221e441780250052408c23f892d14263a8c196903880530044028868908a624b4751832d0051009600882431c4608b47bf82450976133c0b3401b81360002008cd871b06179c008801b005a2aec0508f03004a388c1f3806d0246017c15f9019008a3dfc34c8fd31e9a1c2c21490230cea0804432886f21de242c131900903020434237849b0faa40c2091c03f0356174c0d38421044e0e948c38cc3258a14c40864025808a3dfc008801b1e9a179c01a82f1004a21cc01c80ab90ce08da04fd145074a1082022c011005a0aec55d402580363d341789069004900b67a6802d1c4600d400d80110bce0abc7bf82f110e6219c01282370073133c02589a8805b00441269009005a0abc1598f7f20320cfc17d932906b60c34036402d805a0944818402d8e0e0c7200dc01b1c4600b4126801b1c4600b42d980112056006c711802d0e0e3f4c39c8abb04a63d34818866907ce01b401f80a100be179c6c18d87137e47842378e83165623e425d834f0c1e035c15f85ad258a408c0949187074a226a016c0110036388c804805f1e9a179c6c18d8703d63a8c01c81fd0156048c09d8673029e080c81c86610cea408c24b92ad008a027c2b6856b005a056c9198187034e296a09dc01105763dfc7a6886521de22e40ff412383fa3d340f58ea30072004400d8e2300be40ac38385e720624534334868f25de21ac4378337108e242c35a846f08f2408c022868508aa027c016855d02d6048c09d41fd9e9a07ac75180391226004400d8e2320561c1c2f3803f00da048c0fe9031229a19a434792ef10d621bc19b884712161ad4237847923c2408c0b5868508aa157409d41fd84a22aea0f5c0110036388c02f81ab1466) (ReplayFast.packedGroup 6 0x29721dac00517650e9e0028bb6874700145ba438d800a2d521c0c00516ed0df60028aa286f700144f44373800a2ee21b5c00517950d5e0028bc086a700145d74347800a2aa21a0c00516890c760028b72861b001454c430b800a271217bc005179d0bce0028af285df001457742eb800a2b7a174c00515e90b860028a868597001420442b9800a2efa14ec00517990a6e0028b7c851f00145bd415d950a0dcc0ae427198b630b211bc5550016433a118c60502b1089e1ba8336841b1d548c641fd800a099c204880883f301dc02740c7800a2a92033c0050539013e1138067009e2be40638159136607f2027c227009e08c45ef404f844e013c5c280670792280406387a30c22056404d81770f8a0dbc42a815120a201bc42e88a103f20bec176820f14ea0b64115886083f333ec063c227041a2f82027c159046e013c0fc8227041a2f8403380c70c3a20045ef85fd144108de1138067041a2f842b781fd90022f7a027c00500ce089c1068be1018e0ffc57c8a6903fa2f544008bdf0ab204a402741fd844e019c0fe86e6818f089c10680c717c108c6400806684570ecc37a41d9800a0762113c80b00cd088e3fd8176841b1fdc03340ad8c3a15f2033c159000a02b4574809b1542019c5ce820d03f2088c529830b02a212b4068822b174e089c3d191db0b1e255a115c0050ffa2e92111c00513b607845d287fd04462e9c51881e6841b08340028227974a088e002869e841b00145d28067015a2ba434b8a53091e1ff45d392911c7219fc4ed8d170e46088c5b8895912560f140c8859f05be13a453c84fe80cf00140338ba5000a17f40ec4067800a02b4574876f14a62e9430289db03f20e3c1138ba9041a365437986ed122a25643838066841b00141064227800a2e943e881d880cf019c38540f1876e000a056c005174a18140ec87fd174e36543d180f1015908368078ba483ff030455e41fd87a20f241e68be1171a2e120fcc005173e202c5ec41eb8c4a05620f4c0050d25078e0a885130c2a46ea0efc155159d0776772877f1cfd076e00280f5093a0e3a097c19b025d074e5058aba838723e445e41bf8336234a070c0e1119106de74a8cbd024e0d5a03dcabb1c060154064807b029206ac74a8cbd125a200a0d9cf9f00f23de20b9c151225d0566002817302b24b440c0c5c9015f00140f981f7015d05ce0b9818110160b120c0c80d02e705cc30881810f464a443e4867f083600140b981810c221e8c3e4929103661e0c4d1892a8367001496881730366001430887a30f9227b44d141b3800a05cc30887a30f924a4433f89ed0fc2010448a41878c4208343f090e71229060600292d082e700140ac415b825a05bc0ad416b85d609b209dc33f06763dca09bc5f30f86264a002d29307c6070c002408f988a283a033c2df0731010e55d8a6f031616a2002c2f3000a05ac1be843103a6077c09d868303e6023c09b842b02460f1426584d307e20e0c3d88937032205cc16282df0086019c234922e82d704ec00293170d06023c3078137034e0dc431085cd041a264a002c37d02d60bcc09b813b011e09e40228005086105ae617813a800b134c26b8005035644ac3dd833682770bcc09d41418282000c747827d1d29059e7cb827d1f89056e0ad84c11c15056e14182891be9050626184bc82770df4218842b028204ec0e983f10ff1053e3748c0b1259050617986111b2a04ec3e3814115760df41968431231605cc45d41418c22261c09b413b82820bcc162813700021fcc1be8431085604b40ed813a828304dc50580a50da61b54067892706e104ee1f483f116d20db447e412d825a0a0c13d8fc8825b3e1c1448f9a825344340cd8c52824718344b481230ece1f22091c969117e4552033c7f317e1011605780050e16183405b80c3024604a403381d30356069c19b8913065e04b455d8a671b2a12ac21284b3008a148c0b08ad702e624da096c12300ce06ac1978337034e030c05b80af000a1c2c37684cb0f8630c412a82790d5e1094022406780ce02bc09186af085a030c002870b0c1a0fa43da898d03521f0c0968c30825302bc38581e303ba253a091c37d015d04368148fb504fe3d72057c0bd015d042e21c89d3076627c2057c04f015e1bcc37680050e16183426984cb021a048c3d187c90002042c00287a304aa0bdc91884b5025232cc0d589ff025b1bfc00c4129849a093c1c08d5303d22ae421b83b30cb5048e02792d0821b013c96880af0f46327c0ca859a809f043405786f3000a1c2c30684d3099627f43198051072216240d581a70f521f0c027898b066e048c12783750812099c1f58f348247043405784d30c1a18cc0d584cb07221f0c19b89fd0f52170c26b80b700a241b43858123049a2d6416691f90811048e1ba840904ce13dc0ec8564821b0f1c05740fb8f4a1f0c95140f1836a134c26583ce815f1c2c53380050c1a36543e587c725a207643d4876d0ed641b405483b5164602dc061808b0442253c0d581d50c560e9c49f83750f0e05844d7850904b5004e0bb906d176e2e9403b88d9002502ae26984cb0721004e0098af280e7134c55d402188d20082033c94f0e1501463d18390809f07e419a40458eae0c643b5831f0455010e28a8b1a805b02bc1d140298a0612b422d854f0bf210fc25f40118ee246a44ca40098282))))) (q (q (q (ReplayFast.packedGroup 6 0x226c7e640698112001413182e3035a031419e809d03ba000c18a80fd035601c400581a708de0f9c015848b0892226c0349087039e08bc354820d0cbd073e7e88f6d1df21032034c0030112001413182e3018a0cf404e81dd062a03f47e8866309163e2436081ab00e211bc1a78fd51022178c3df8f6d124201a4117890925ba10b438881cf06490b8e6ec80fd1dad07760388089000a031419e82c3057e069c15d800303ba183c005826307ce014c13983bf04920b8c6728d0105f50efe015827114bd0b8e00280fd05b609247088d01077e0ef2131c07108de022400280c500063f3c70f839d1dfe09f40d58fa11d3e0b0c81682bb1ef6015c178887910f620bc485892d0f7e4014124902880e3022400280c50006013c21a82c504fa098c70f8fa100e20b0c81682bb057e1afc7bd848d2029098e0018089058a09f40028435018a03f42878c23184a28f41e98df91bb20b0c71282bb057e1afc6f78e1b0d32327449c90ed05c6098c1a18e111c1a092404f84c900550b1600284351f9e380c292807702ee026c162443585be149c7e74089811242ec000442d80060c540a0816f02cd0d8e63d8000862b380c13e8df881130004044853f009e02f408d83630629022605e811b0006022494883150852092468340898c4a03d4044441d9f3e11ec7d0440f8c0600021ffd1b7128d0fde6118d7508fe35f21ecc76f00010e0e16d82df057108ae7ea8fcb0d7e1ca4246414f9d2a3f040a78fc482bb027448140d785be0b6c07a802b082e0e0c6118c2502ba13442698003147a09f46fc8053000208ac04d853b22da0bcc0bb804f11b20e9a029c0a501ae1084029415d98460f4c0ae800087a7000c51e827d1a4e37e20aec42f008202b497f8c2f0d0605721c1c2df00020e0c1e7906d009e0f4603b8024879f03d41af89a90c0a026c0238177036a01dc96e83c7a216013a1c1c00101ee0b7c16d802b0a02052462a8e6b1cde18ac23f804f20da249425283e3074e11648d184ad01360754473817705e623745068d5d051e02b41b54363a1a60d466ec8f0108fe3bf21a2c5ff1c050c9e2e091e885bb37bc7128e1f0a56372216ac7971c4109d676281ab1d1d078e2c985550ae107760ee87450e563f520eecfcf0e5a40b20afc1dd1d41028600e80a102bd07768108561206906f68b88705151506663f8836325fd02fe34084d70fe2024c05f92fe823f3bfc77e84791e01036e7e78fd108f23f3206cc053046206c2029c04907ce177c0c785eb0bca17bc2f88199032a065c0cd88f910fe09d407486470c9e32ac06c824900a606a437b81bd038200148e88b370d76111c15f80db081e0b7c16a82b9074e0bcc16285f503c5036e06d8ee31dba2d0c0bb4053835206640cd80d9049201241f388f9043e014c43f811f01b63ae476d8e7f1baa3b8c49a803710e6210c973813f1da60c8c0ee416b9eda3f5449a887310864b9c09f8fc1064632f208fc0d9049232ac0b5804f05aa36ec144811e85ab05dc16f800518f605620b5c19b033209d4323864f254a036208fceed1d0205bc6ec40d9833201240cd82750c8e32ac2f283e711f2087c35e85ef032e21fc0748053032a17c42f585df02d60974193832922ca047c05e80d91922175416a8df1085a013c3e882dd058e0a2478b86b11c7a37cc3998dca85bb000c0ce81c91b961cb43938fd083933894812847f206506766f78f7908fe3df208fc25d06520c9c1b3816b04ea1af432a864f00a621fc1f3800523a212ec0e4806b033a163c3c490eb0fa20b7421b90cf023e0b7c16d8435089e109c3b08dcb20750b761fb84a6839300140a485d5086e0fdc225419d8f2a0afc30c8267033a10dc77d419d8b820dc20b5c37515cd00ae251802b009d04266498c9b051232b2070c0b3017203840fb81f30fe231040ca8c9903ee07cc05e80b90fe230ec08a811d021206742c885a1039216fc15a870109fa05aa0cfc347076e0c320afc15f033d0706382841c802b09e44658321068900160e082dd000a00541ff880b12f9005600a838685bb0e0c312808983b2058a002c089000908ae1fd87f4838f118c02740858b82013a002c005078d00561e2801508060ff41e7401587fa26cc6de822b1b6e0f14201809b010a054442a891d10b62174840890d1142026c042836f1c721d7c3d185b91346172437a8cf90fc2005416e8a590ee60bec8f88799038e0d42115c9b3078a100c1fe83cf101628ec17d8a4d04562d321e7ce390ebe26cc3d1809b010a0f3c1ec83d31346172467c87e107a229642c7859f181a216c42e9081121a21448ff91f118ce1d44027843d1651101e20387f488ab1bec25c8902870f2bac71c867f22620e1c8c143bf813605fa002c005077d004e002801288a70014230410b800a042a054c00501510c260028308889f00142a8438f800a0e3a21cc0050a8106260028188838300140e04437800a293a21ac0050afd05fe002817e8863001439a4267800a099a1dec005077910b6002845c879700141e543d7800a0f5a215c0051c5d10a60028e34884b00144f7441f800a2a5220dc00517450276002809c882f00144f84409800a278a1ffc00512dd0fc6002899887df00144c443eb800a2d6a1f4c00513750f8e0028bac87bf00144ef43d9800a29121e9c00514950f460028a54879f001451c43c7800a) (ReplayFast.packedGroup 6 0x19dc01c84d900d101c601a80711ef5044603e807b00ea00cc2698053007219fc0889021024e04d642b8e9c824f409c099867310ca43bc63f8f79046a0cda088c07b00fa134c02980390cfe198401a81110266049c04490350d1e4bbc437890b02a5049e01984d300720f842078dad0cfe0474002805300ea11bc03b847f030a057c04d8e3906fa088c560411180a601d4088804f08fe3a840d58350822300cc26980390cfe04740848ea70066047408480530f1e3a82084c4d3002e0d7c38081ab008e00bc4d480a7165e16da044c8e10ce501f603d80750066000c19881110502000403e841d064e013a03ec0030e52000408e800500fa013c29d83cf00061ca40008007013605dc027851700aa391483d81d504ea1c540b78089104a093c2a4407d823a0f44002407b80ea00cc6f28f471e9e3c9c21980370d8607bc03d80030cda01f41278239104a09ac02b8699126a21cc86b89050212145c16b8099144a0f1440a81930f420bfc1cd88ad0eea1e442a941099e4e01ec001807d0066379411c826b0566148c39487d31bb501f603a8f4700f6000c3368f271bca00cc2a4847f0d1e1c9c7838f210f7e248486489090d86087415782ad05f61c4428b852307aa289203dc0751e8e3794019807b00563d2c26980390cfe0b9a03dc07b00a63d2203dc677006e01ec72982af049e3ab47a081ab00f901ee07c807b000903f6802900320163c2c7ba40d785e2024e33a8c60811f22a402281a4810f0bd4019407581ae013c0478033010e024c26780050aea000c00080fd05560a941549313013604242c38e1f1e923dec736807507e5042602780050a4e263c03b82dc81fb0014198826d00ee149c01240d78126133c26a806881a73bfc07c8e48818b01348a2408f81260004836808f219d024e01980930482251c4cf8033000202ce0038452812700cc0258087141215d400283311352145c07c826d165639140d58f1f00063bbc2a4866308de01540008007036a207c39d871501120444158826b1ada3b44793408980061efc3e989210a4643bc156893504d5021e025808706c60f642284087806604742ec8705000101f67438f27010e3c82034d117000100ce0198575000200cc034807b0cee00ac33f86830126010483180b301ea189430e8c7b1b9e38e429c804f02c61c941fb83450392240c3998c2f253d01ee05e8199012501e653e839e80d301a401580330cee0014000861d013618148c8862d034e16242e088df21ce013c88492ff086a0b1434e81ed05b6004a034c0050066014c06b803309a610bc02092ff0cfe3f5c458805389a619dc01cd2ff008210ba019c08900d2031404e8053006608cc0698039068a013c03e807b00f2349a03ec0d3018a02740298033046600e41a2804f00d2022403c833c80f7034c7c481f10132380c02a8089000a05240f78039018a02740298033046606ac0a080fd01a6380c02a8f8900723f3401b80c5013a014c0198233068a3f4403d807d027a3cf4093831b1f8103f67018fcd006e10cc7e8882910560f6c46381b7019900e60698e03018a01a404480050072133c2ab814903e2434c4a3814d03560154237849121720c8c0a740d3818a02740298033046601a4044800501ae00e4267855703e203dc1e94053818a02240028d3909b61ecc11b80f701ae042462a824903560b0c497403380a62db402980c5009201a404481ab035a069c46a80d3006603f4267814d04b903f67e88f6d00060c5473e8fcc8067000c18a80d31eda015c0a08033018a01a41f386f7049219f4216820d072605aa069c003062a050401980c500d2022400283e704fa03dc7b481f100720cf47cf80d70976092433e842d041a0e4c1c48fa712aa0bc4191887309c63e4a029c0c5009201a404480a51a4e183c26380531206066c46a83a108a503160448005000628f455d80c505be0a1c07b8e5305860f7420940c5826a0224537818b157603140ee8e9501fa1a8c03485571f9a28f400280030932013c03b813f06f20c5c65e80d3107e0e2209fc1dd039e08f41974135811229bc0c58abb018a077474a80fd147a3ccc01a80690aae00144ca813510d621b442388cd042e073c7e092e700ee04fa0e7c6a3000a181c36b809f039d085e74a8fcd00060de418b8cbd107e11120eec0050356073e15d8148827f3ccc01a8e95026a21ac423823d00063ccc337803505f23cf472189f4826b000c9588f3281fb000c55d80c5057a3f5403480890aae3ccc3378a3d006a0d144168030818b01a40448abb0aae03140278345147a3db402b8005000603f40d5814905860afc11540fd800a013c03b8e951e6600d455d80032566219443590ef108e04fc9738cbd1f8219e43ab822905e23f52062ca3d1eda015c0018f330cde00d403480891576155c7e680a508de031459580471d2a03f42af8443062e4acc4fa886510da0be487790fb105e0c7c03e8fc1026a010c1c283070c7e085a07ec0031e6619bc01a88cd10da080a062c06900f314ec000406981120014062826305c606ac0018069147a2aec07e82c31d2a3ccc7ea82bb006619bc7b6807198c20bc2034c089000a098c17181a7035a06ac038846f00060f9c005809d03ba0c540a080fd00663e24034824904663f142168f6d00ae01e40a7892d1faa0c8c41590871fae231c4c083c3041a)) (q (ReplayFast.packedGroup 6 0x1b2432786470c1e1c2c26b8073017a0eb40d883970bae44aa01bc3970bae041201ac6591576010432386550c9e27cc22940339e223c4c3968edc801b05642388abb014a033c006845280570af412c400d8056003404e8abb014a29bc2108273034e0f9c1fe8b5113920eac18f81a28057003451e809d157629bc302842104e6069c0d5809b005600141f3831722260cd40758313074a159c44d8cc10ac2114c5a8865f0d161ae40278077157d00360158abb0ba602740528a6f084209cc0d381ab07ce03ac0068337066a0c4c04f8311006e277412984c9073a013c0188479198100360158abb0ba603ac01f8a6f013a10840d5809b188e41b4322804f012a4264832800d22a23304018831f08f227241ce895b0c560182015c471017202f45378abb014a0f9c04e8113035610840d681e1034e041c08d8033134a0c4409885a3019e00aa019cabb04e629bc1f3809d003e43fc10f85b1005641ac3d4876b0ece4c8411484b6805717841b8401b83360eba007cdfd0506273482140079fbe11fc7f34001800e003c0198075048a00ac08e8005006a006c0bb800120da013c03b805c801f01540078033000e09144494035800e00d4196832100ad00d60198075000e0914015811d001e01244d48b2b014e16dc04d8055000608b4120805d006a160c0b7889302ed01760198007048a090416a8e1080af00cc0038075048a00ac08e8055009228241208577066501560198075000e0914015868309a600e2007c0750066001c122802b001e1a0c26988a8801f00cc03a8007048a0ad415b82ab045a0904001818d001e37e47088def1c421b0404c92d910e6435c134839506461e4c713400f8066001c03a8245005608b41558003056a286402a8241009a391404e8035018a17742f8800f0ca21e943ad87ab212200041ad813b22da1742007c033000e01d4122822d0006015c1208035056a28640f98cf7001e0c8c1ad813b03b20bea02ac0a70a3d003e03a800700660914155822d00063914120803500ba01d40198007048a0904116800305560adc0c68e4500aa003c17e81ab0665003e03a8033000e0914120822d000600d400788c5119e43bc4188c7f033a3dcc49683211d1500d601a9006801f003c02ed02100fe40d2007c003001e1e4c81340578416001a01ad0031cfa3dd2007ce7d019a3dcc1908426800f00cc00782b10066003c155803500d20cc4135805700ba09b408e8005000e093c15a86b9104a148c027833f00ee084c43b88ab22450176019800f055600d4034833100ea000c195847b009e391408c86b9000f00cc00782ab00d20cc453380030d3a01d400282b7049e145c15a882501f2148c1368e4500e21344000861d22da001c02e407180d21f5c0d68071082a10a2038c69d129901a633b808e806b00cc00782ab00ea00ac08e82b7000a096c15a803507c2134c4af86c7011e028c380867f00d21c94276800120e2026c3fa804f00e201dc70d837504cd01c60ec817680d31c8c71c8546806b01d4019800f0556000c198854904d639f4195400f8066003c03482a9006901a601982a5001d00d60198075006a00ac00780a500d201c41f084d3081e0ce484587c880e300cc03a82a7000628640388003006601d4015811d054e0014052800101da033c44981f70fea181404d861d014a05dc1e5807704e6013c42c8b5f08be170483684a50972027c21484ef0b3e0d941e685d080e335d46788e7d1af901a603a8e1d1bca38946f78c151b9100de26884c7013e06c201ac00f00ea00cc11c80351c3a37947128def007a19d41548126806b00cc0438239049e003c03a82a7055201a402980371e9e4094739904d20163e0480d803500aa0cfc6308212806f093c11c82a900d2014c00182a704c20b6435f80711e8e3324666828d1ca63d047908f45086600dc336888900aa1a64178833f1d5a21cc43c82190356210c4178e8702de24b4239847d0eea20cc092813880e308e4154806900a6000c0388ebb05e221cc43392b280e308e4154806900a6000c337803500e201540878901049e014c00192b310da20bc4358847035608e46798e8b1eea05bc496846f084206b4374864b1ee615744e184c7163202b42a54071806a39ac06b8e5680d3001406981ab00e2000c366867725fe12ec03d80f91ca601a4739407ba5e6407c7a48f7b205a301c73640718db201c47a48a77051640b2038c0f91ca639cc1b080699cd63c2c72b400f80ea01ec03e800f1c4a409403486770cea00d401c84bb09a601c4816406980ea003c812807d00f600cc01581c9023a134c0278039021219fc29480892075003e03e807b00ea00cc0348e1d1bf219d436180fd005638841f0811d09a61a3c00b8703007219fc7138111046a087415682af1c22386c0518dc90632026470683950676003a088c06900fa00cc03a807b01fa00ac26980390cfe389c08e870307c2387401e86751bde096c088812792023722088c01700661edc03a8e1d056626a405180471b9a208c20c8e0c81fb01d470e803d0cea00cc12782391c2237bc48082031b92219415990ef1172386a034c07d00f601d40198111005601a433b8035049e08e401c84bb01fa407c06b8f7a81fb00d407e816f036600d433a807188f612a2034c07d00ea0444015807b006604d433a823900e211ec02780750056) (q (ReplayFast.packedGroup 6 0x1e5c7f3403b8136056201cc04f0026009c00285270a1e14940c1809b093a076c1d98b8e8033013c035800f004e00140098017015e011426984d70996002c04e824704961bcc16d80190836026c0ed40198a3a006413d8fb51d921e4c0d381371f71006608f81a7026e2a7a005c24b0b26002c00c8aed09f2013c00d82db04f60e3c6bc401b8bd617a401c40158026092c0138005001e01ac3d4819b0036057463b8323001600540278383007335046a284790da1005e009803f004e003c1af8b2b014e00e400b87a900360104123815d0646002c00a803b16b1010600785d704f2240a00bc027007206ac009803f1656005c007806b012a175c13c90530f86089c07d4039804e003c04b40138026003c03580390f962aec0528338807305640098001004e003c0358041130e01141af80170e0200e433b867f1c72011c4718054808f06d40ea9311008e1644050802e8083056403587a90f9219fc039401383e6009c007806b002601240528d27130e033c19c84cb221a066c139809d0646273c0208c330099004e0f98001004e001403886830072134c26b86ed024617243288079009e05640ec850d05260f940948cb5002601dc3fb805080f307cc03c407180d6365403840799302128a039c0ab007101c6000800f0f8e0cb419481d902820a4c0ad83e4809b1a8c34e80788083003c03580a50d9a0ce43e489cf044229d2003c4a3009e010402680071c0d013623c84811c090106251804f1fce382423d8fe0804f0134007802716da01ac4b6802780e6000402080bd25fe1a0433b8071001e009c02782c7010e0a14047402780e6003c05e807b004e24ec19c913f00e215e41a5408f9ba211fc7574073804e01ec49d913f0672010405e92ff0d0219dc038800f022e03540588073009e047c03e808708f23b6c044c2851d5d021e75982851dbd01f675882851db901ee038800f188101c605e804112a5014e3fb82f280a32e6c5848855053901360f08158801f003c052804d00a2134c0674051809a003c0528339019e132c1c88158809b003c05280cf001e22dc3728c2e801f0134029800f022a02f402880410436066405f86830131014600780bd022a014c026826d010e01f4044400f80a601340ac807b008a09141218071009e0144044800f19f2433a028c159013601ec029804500e2013c002804d048607ec6f4807700020f94265805103b101ee0ac809b00a6023c04a807b064e169a03dc0410436014c026809900f61a6a04cc001021a128c0278dfd04fe144204ac6830071023e029804d04da021c044824300fb01f402790d3001f003c000405382b2025408e808f09a606ac5a7806b023a023c04a80470356027c26980390cfe38e40298147165626a434086830a6a41fc02785a70131027e2c686308133000415a875d0562028c12d837504ce0fd413f8f551ea611fc6f34095811e047426980390cfe1a0c00b8703066e0cd41ba910d0631023e0ac87c7023a025404784cf0d4d02561288243049a05a2047c001013601ac3e587a70f8e365400281d902ee042c4e7808f048a1adc0fc8330811f00140478077009e1704972408f93220cc412081e481133ed482282832051021e122826c80eb41b40ac407381c614dc03a404d810e022430e80af0a0201cc258850d01de023c022804d0416082447c898a811f0aac15484fa80e701cc02782f5000a149c0438089013605dc03b80af0a1e0e9c1b7808f054e0e1c220408f810e01cc0278045048a09041218a7b1c2e11e426b8e12811301cc02782f5000a149c2928182810f0564280919503aa026c039804f05ea001428d852707c605dc57d807710aa1fdc5c48d1717d901fe1d9800080e3030c05b81f3048a01c42de8689099201fc232896906ed01fe0388689048608b40f984a70b221f1c19683230386175415b8271024501f612283ff094501ee97f821b039501d6231806b20e613e444f88a880e70564280917c80e3090c12284a280d7180c0ac4069899a26e202ec535009d007e137801e80ab0b2c1338276806f074407040358fe2001200fcabb0d921b2c0658659006e007c524805d03fe156c04e82310be5007e01b87f10cb2193c32a8abb0de201043238069035206bc01a80550ab6007c31190e880ab015403481ab035e19643278655157600dc37887f10352030405a86c90d96032c07482a30a8e47ea02acabb0d961b2403481af0352162c0d58630806b195402a803500d24a6432c8abb006e1b2436580cb05a20b4c31d89ff0ab6087c0ff4069846200dc06086591576015401a86c90d96032c3238069034e056430e81b5228a156c0388a0500d60b3a038c2d300d7061c165401f803e156c96e861f21d101a601b80c10cb2195401a81b1025e23e40ac80370cb2193c32a8abb0de20104323806900d643fc19a8e550ee217040de86f70c2501a6065821f05a100de55d86c90d96193c323803680bb00fc02bca4911f1015602b80551881015e118864f0cb22aec02a8647037e0e1436486cb01961af48c4812b03fe027452489ff0032099444090b5181e23bc6444055813a066c0d680570cb22aec36586c90b1601541c2804101961af48a28bf90ab600641aa81ff04ca29244408883216a22d402e820111de30aa02eccbf060a332a02bcabb0d921b2c3278647072e175c2f940559576) (ReplayFast.packedGroup 6 0x5c415c4045808a02642294045900e007e00f81588073071c27c401f8c0a0114029804701ae0bec1e68157003e00e404d880102ee00645cc85b910aa41443bc91b500de01dc42e8133010a243445082ed069a083c17e862d004201745f58bf30dce15341c5875f00a100e60228053008e035c17d8157003e026c4008177003201e45f5803910ba2144897806c8073035c17d804500a60f340238039003e355c06480d1080a2fca03cc039097601e2029c01f06d6014c1f180cd0c0a03144a18631232200d415c80850a021b846bf40cd8c0a014c01c80d705f60114066809b077a05dc03c862d051e316404240cd80a60f8c00f836b0072035c17d804501360ef40bb8079051e107c60680dd10ba0e9c428817300b901e61fe819b0bc21d042ca8d2e80a7014c30080cd018a18ca029c0d705f6011406d8053051e107c0128601181a2174428817300db0214010862c80a7036c20b801f06d600e402280d705f6055c3d783fd16a2026c72e91e702ee09cc4da83130cbe113415c87610bf6225c099837f01de0e9c2e78085004201b40298079009e19f445940db81ae026c1de40d781ae007c1b58039008a051414780df01b6026c21c40df8c0a031431886331286021406580cd05720e9c2b183e281b7035c01c8145051e007c1b5804501b60e9c46c808501ba0f8c010894881bb1e7421d40db972600e206bc0390f0a007c02280471002287c04d860502ee05440a28b9910aa0f2403b80850c5a140402e802117e62fac06884ad141a1b9c8ed845909c9035607a821081a703d418040cf81ea2caa002c121000901c60388004819b14f400240cb8a72001205ec0bd000903160f08004817f03740024037806e0012014c5ab005102ee0d380de810f021c780407d80fa3bfa004c197001100b60168298817314b417b401d803a0b32058c00f033d02be2118296815b003c29740ab801e097a054c00f0b99029e007887c8147003c21440a1801e251204fc00f09d502660078486812f003c2174095801e209a048c00f0c11023e00789e0811b003c1fc407b88de1142027c49f009d01e6250804e80eb124c0274073892a013a038c091009d01b6224804e80d7126c02740558922013a029c467009d011e0028039003e05644948697251e181463d81e10ede163c5928633009e20042188bf317f61d3405d87071b890116179801f0b8d00e6229801f803e00e40f5816280731844023841702b2011471c401f8076011c20b801f00820562011c00f0e15007e007870b003e1ea41e580f5007205dc023828f181a1e6c42d819100aa056447988d10c22054402983e30b960ae424183a72216013c2128077225e47fc3cb8628803f011c01c805511e6056430e8611082e003c66a85cb0a9a0ae405a801f0e160f8c3e4875f0ece273c8f88221087a10ac2e08981004637c40468cd1005d015614e817702a2003c855889d233a0a3c3d486ef0b0a06e417d82fd078a1dec00c834c80a7011c01c800f109a42ac44e8053053a0a4c3bb817702a2467414787a90dde16140dc82fb077a0bf41e2834c80a700ec0bb884d2156011c01c805305f61e148988145078a30341474053882e003c31389a7051d011e023805300d600e40ac809b02ee0154007876900de215202ac039008e014c1e5805500d71fdc5cd405582b2026c0bb82fb06d202a40a8905110ba22842e5806b00aa0bf43bc834c80d71fdc5fe405582b218940b1809b02ee414442e885103be013c007836902a2180c2d7922702f204cc037817b0ece1dac172864f19aa26042a6876480a700e40ac809b02ee011c0078e390ebe33ec17d804103ea07cc4e9885520a201bc42e890d00a33354663404782b2011c026c7a918220fb2023c159013605dc007804706d21e7c17d4047801e1bbc01c8159013605dc0a8800f0fe200143d48e370c0612ac24283f9090e187417d83cd0b0a081c02382fd016a0c7c6ad8d35069a1154451910b0c8205cc0274047801e05643f882d90f52026c30184ab090a0fe471b858516ca185c1508757063e08844cb82570d6e1a745248b58808b268c013403982b2268401c8041801e1bd201cc0531611009e007892b1b29008629d804e8037003c4d8400388da000a00ac1c102b1004e50180031fa209f47d1400f8026003c00a83e700de009c002806b16f21f2c6ca87c70f4e1ea40e9824b065a0ca419189cf130e05640ec809b036207540fe81610f0e01b4010817700a2014c3fb801b074e03440eb401b8f2e1fdc096816719de0a3a00cc2fb06da05da00bc2df118500560098027001e01ac00a81f701e6029461786cd0de6135c26583390336005c1258019124602744ce89030d461a745768ce9189a32fc60a8d508033004c00b824b004e00540528c2f033603cc19c859b0996134c37986cd03ee00fc002800f05b6094c4b980190c3a32e40bf84568033004c0138253000a0b7c16d819b001e01ac4ce890316a22bb462882930779005e0098027002a0294617819b01e60ce42cd84cb00d6162c26986f30d9a07dc01f8005002e0b6c16f809d133a240c12a802103c62bb41d8838f074e0bcc0688c5c802f004c0138015014a30bc0cd80f3099601ac19c858b09ae134c007815d03c6006c0274015802e01d40098017008a134c26b84cb002a003c123824b009e006406d80390a3a)))) (q (q (ReplayFast.packedGroup 6 0xe0ac806f008a00540028041000500160028060807f19fc01f85550095000600080d280c30004063405f80024c8202ec001012d0066080801880b700040414057800201fa02ac00107ae0062029c00117f1013e00086ea8097000487440478002214a021c0011b4d00fe0008d9a807b00046e14039800236d2019c8f5003100c62448018805f1cbc00c402d8e920062015c73700310096394801880471d0c00c401d8db6006200bc0010df5005600083de8027141c00c400d8a320062005c521003100263598018800f1ff400c4005900a0062001c35300031c2c03880190002007405e82df0012000c29380170e763fa2001c01d0002002402980bd05be008c003804b0992002c05282c301320b0402a80030dba0034009839d000a01ec0158d450049004e05e82df003a0004004805300160b04001800d0dba029404c800700960b0c02a80390046145439e837315fe00c41e6807b16c50036000801d0cad000e005801d0002002402980a50132001c02580bd00860b0c01c82c1057a132426a83e700060b7c0118d4f1fd235347b88fdd013e17cc28a8fc3120e0d0c14f8b6307720e32005c01d0002002405e82df0015001e00e8001001202f416f80070017004c3a38068800f002400e80bd05be0004003803f0116014c1f380a501320b040058089005d002e00e8001000e019400a4009817a0b7c000801d09ae001c0048065002a007405e82df0002135c003800900c6017c0058023112a149c00b8f391fbe398c7b7803d01264b62004c01d017a0b7c00084d7000e00fc00580a50046225404a802f0ab6003429380d508ae00b4004400d89ae000400e800d002b0054027400d89ae000400e80330ab6002c030804309b2166401681310356011a005c01d0002167400e80bd05be000426b8007007e132c26c8095014e02a404e800b00ae272a000c0010e16093c02d82490019016e385808f02b219dc30792a500d900060ac80730c1e01b400c801d04a218b42c680bd196a026c16c805d00b60acc84b800119a9016e05e85270046007402d841100ee10e2039c60f00320174011801d017a0564036809b196a1c2c21a83b707660284102807280bb006400e815900fa0762000c3850001009602e802480ab015401240a1870a02c204fc9c3004902661c2887e811326d401240878e820092040c38520e901fe697802480fb291c012404d809a009203dc225004901e68ee802480c30e14617404383360092010c3fd00490076385815900f201c405e80c30042134c05b8533003201ec16f809b07ce101c00080d500c2010c00e824b0fbe0122030c09b0c3a0354021824b00fa0184315856910fe2db203ec7b310fe0c3a03cc07109a60f9c26384d1033601e40ac861d00f60d745a882730416267203dc00f08a501e603884d300190006000800f004a01fc1db82e901620d641b9407386e60ba4081834680bb18843d7914480ab0fec0d08d25039900ae18482c90171009e02a8027003201d4039854d19aa05f40158aba80ab009c0ac80210776181402e861d00aa0d544a183550356069c05d90b90f862fe2013c07902b1006e00d871d004d007e025801e80f3133c025884b00f61a14200407182b2016600780b2809305f400c40338b2216840274015810a0562002c0491dba005414c8005058600ca024c2a9000b392c00282a505563c4c1488ca5194e3af402486cd185e0a9c1c28097014202b4784802d1e1e3c54774874f060501267888ab7048a3c3c3938018800b392c76e8005002a0a5414c8eb11e223424432886721de22340248ebd00b20f0496c82131e263c3c1298ef3067e0b0478440499dfe08ec11f8ef3217e1d1446040158092005403884d9008f011c0ac4071802a2db401982c3000a01c416f8018806700cc00c4049802a027c043807916da012405280cf00e2001406c80bf029501e6043808100f1005600a807d010f025c238407d802a01e403e80890092082c425407d802a01e400780af0d060124425807d04f6026203ecec708f211ec765824b1ba501e60078eff00fa0a2413d8f11015e3b2200ac00f002a3bfc03e828904f63c4444a8ec8802b01e40438015011302241448099823e092c000408996d63c34125847b1bbd021e03c80818d06006405580a90e723c1413d8ece80f3310423886cd09ae0284043811f08f20222019c03316863b8c3a28f1c80cf23dc0ac400594a20012029c50b0031009600c880b00de009467d8067053500961a0802502aa0c2c03781590c0a014c04280670c6201b4988862d0536031418e82eb0a0201741c387a3004e0e8c3ef8d8e80a7006435986050616019c14d8e390302009c3af831d0e461c7c1d1805301020e02037c1d9003100e6258803880a705b400d402580760092022c80b0031009600c880b0619007e385884a803305640128019008a007c0ca81d5036a4c4465a81330b22021428081c500ee032407f883b10a24c7c0b282fa80a302149884047804218ca00cc0470032007c20b804502b207540da80c1016a23240a180e7262232d4069808480330064147800f012e028c078836a808f030c00f841700a202dc02388c880a3007c20b80e5028606d40ac404783aa056200cc045003e006410a8158808b00dc00f4019803e01141f1815903aa026c98881b5128605dc00c80850266) (ReplayFast.packedGroup 4 0x18b40a880c50a0206ec42e885f080600844868851114223ac01191af01ba0064922857b0b020fac0f4802f02ea1e641a681330ebe0bf41c54023800a0072005c15900de0014302809b0b2a17a421c86310c5a03142808017001600760038372802f00540028011800e0ba2005c003095a05446bd400180de00840ac861d00de019c01681ab034e031400286050c5a000400b800b006a01d433c8613002236fc3aa805e8017001400a806702b2031400580170c0a18b4000809b08721874037802d0356444c020801d00d600d200ed1130c5a00d4027802a8017000c0058023003a0154012839906e500b63ee805a805700b43c0802b1c7a03dc73d4035809200b602c8cd4802f056404d80050872019c0d581a7018a0f1400a806f0c0a187402e804321ce005c3408039007a0a6401f80530176011c19a87dd05fa01042d7802d006a100c16880810312083c1b381550df20d22020c00305de0d5c06e83b4806b00b407b8477005e3fdc74d85611fc900b6205802b005a39e200ac15903aa00dc302863300020142002c159000a003c0ac806f002a21d48ca8085000200d200ac00302b201bc71c875f009a33ec04d80c500160054256804107e20fbc1f4819102a22394273894b005e319a020c04100dd00560ac806f08120102002c9b300dd)) (q (ReplayFast.packedGroup 3 0x1ba002c15900de181400080050b764c441f8800705d21e8c048801a800b000430283c7000e0014005807700120bbc4d983568017026c17089b3068d00260018009001a00cc40e81330ebe06d471c82e8800b00dc06280cb232a0ba2000c0170006002c0ac8005003a000403786050136001c21c863102a2031400a83570a9e17e4009818f0322004402b4013800612b400984e711fe1c1c88d4015800618143168631018a006401385728023165403c40018002002e00a80050022000c0ac8005003a02142dd809b000e10e41ab81510e9a009401440018006002c00080c9078a056403780050c0a026c21c80170c62) (q (ReplayFast.packedGroup 2 0x3436c800500de056471c875f098a1e8c007808d003e184400081ab034e184c1bd8723030d002639181e6800f00143088001078e0562002c00102b218141e380090076001400381e907d6497c21c815900160ea4062400b800600140008159000e10e492f81e92322250c0658357087e00c2004c0011726) (ReplayFast.packedGroup 1 0x2280010006021c0374003800a000c0ac8aeb00dd000e002800102b201bc0048003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34676 : (runProg 6 (evenMask 217) (s34676,get4 s34676 0) p34676).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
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
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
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
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h60 h64 h70 h78 h84 h87 h90 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s34676 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 (R u60 Z3277 60) 64),(R Z7733 u94 94),(R u1 Z3 1)⟩,⟨(R Z906 u20 20),(R Z4606 u120 120),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u87 Z1615 87),(R Z5865 u120 120),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2357 109),Z6814,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3521,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1102,(R Z4899 u120 120),Z1102,Z1102⟩,⟨Z1856,Z6216,Z1856,Z1856⟩,⟨(R u113 Z2554 113),(R (R Z7179 u16 16) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z3719,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R Z1275 u26 26),Z5297,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2049,Z6388,Z2049,Z2049⟩,⟨(R Z2784 u120 120),(R (R Z7365 u16 16) u94 94),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z608,(R Z4036 u120 120),Z608,Z608⟩,⟨(R u90 (R u84 Z1453 84) 90),Z5718,(R u90 (R u84 Z1453 84) 90),(R u90 (R u84 Z1453 84) 90)⟩,⟨(R u43 Z2222 43),(R Z6585 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3041 107),(R Z7536 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3325,(R Z7777 u94 94),(R u65 Z26 65)⟩,⟨(R u87 (R u84 Z969 84) 87),(R Z4716 u120 120),(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R Z1646 u16 16),Z5990,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6851 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3575,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u70 Z1140 70),Z5012,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1885,(R Z6266 u16 16),Z1885,Z1885⟩,⟨(R u113 Z2604 113),(R Z7260 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z404,Z3793,Z404,Z404⟩,⟨(R u90 Z1341 90),(R Z5469 u120 120),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2065,Z6430,Z2065,Z2065⟩,⟨(R u87 Z2832 87),(R Z7402 u94 94),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4238 u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1507,Z5755,Z1507,Z1507⟩,⟨(R u107 Z2239 107),Z6630,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3124 45),(R Z7599 u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3412,Z7803,(R u65 Z63 65)⟩,⟨(R u84 Z1026 84),Z4812,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1754,(R Z6108 u16 16),Z1754,Z1754⟩,⟨(R u49 Z2499 49),(R Z7044 u94 94),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3618,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1189 87),Z5046,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z1965 u6 6),Z6304,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u49 Z2688 49),(R Z7321 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3835,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1368,(R Z5505 u120 120),Z1368,Z1368⟩,⟨(R Z2096 u120 120),Z6466,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u64 Z2854 64),(R Z7444 u94 94),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z764,(R Z4498 u120 120),Z764,Z764⟩,⟨(R (R Z1544 u14 14) u26 26),Z5777,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u107 Z2273 107),Z6694,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3176,(R Z7634 u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z4867,Z1042,Z1042⟩,⟨(R u43 Z1804 43),Z6152,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2522,Z7111,Z2522,Z2522⟩⟩,⟨⟨(R u87 Z334 87),Z3675,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1221,Z5263,Z1221,Z1221⟩,⟨Z2012,Z6336,Z2012,Z2012⟩,⟨Z2754,(R Z7339 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z554 107),Z3895,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1410,Z5685,Z1410,Z1410⟩,⟨Z2175,Z6524,Z2175,Z2175⟩,⟨(R u60 Z2958 60),Z7476,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u78 Z818 78),Z4560,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1599,(R Z5813 u120 120),Z1599,Z1599⟩,⟨(R u109 Z2318 109),Z6780,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3258 u128 128),Z7668,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R u60 Z3281 60) 64),(R Z7737 u94 94),(R u1 Z8 1)⟩,⟨(R u90 (R u84 Z923 84) 90),Z4648,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1621,Z5906,Z1621,Z1621⟩,⟨(R u109 Z2361 109),Z6824,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3530,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1110,(R Z4933 u120 120),Z1110,Z1110⟩,⟨Z1863,(R Z6234 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2558 113),Z7199,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u70 Z382 70),Z3737,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨Z1280,(R Z5309 u120 120),Z1280,Z1280⟩,⟨Z2053,Z6404,Z2053,Z2053⟩,⟨Z2795,(R Z7371 u16 16),Z2795,Z2795⟩⟩,⟨⟨Z615,Z4082,Z615,Z615⟩,⟨Z1468,(R Z5728 u120 120),Z1468,Z1468⟩,⟨(R u107 Z2226 107),(R Z6590 u94 94),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3047 u124 124),(R Z7569 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,(R Z7782 u94 94),(R u65 Z30 65)⟩,⟨(R u87 Z980 87),Z4741,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R Z1672 u94 94),Z6000,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨Z2476,Z6856,Z2476,Z2476⟩⟩,⟨⟨(R u65 Z231 65),Z3583,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u87 Z1177 87),Z5019,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1889,(R Z6274 u16 16),Z1889,Z1889⟩,⟨(R u113 Z2614 113),(R Z7294 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3800,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1348 90),Z5480,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2069,Z6438,Z2069,Z2069⟩,⟨(R u64 Z2842 64),Z7415,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4329,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R Z1514 u94 94),Z5760,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2243 43),Z6654,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3141 109),(R Z7603 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3418,Z7837,(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z1030 84),Z4848,(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1769,Z6118,Z1769,Z1769⟩,⟨(R u113 Z2508 113),(R (R Z7059 u16 16) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3635,Z300,Z300⟩,⟨(R u87 Z1193 87),(R Z5053 u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u70 Z1976 70),(R Z6313 u94 94),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u113 Z2712 113),(R Z7326 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3854,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1381,Z5657,Z1381,Z1381⟩,⟨(R Z2100 u120 120),Z6474,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u64 Z2858 64),(R Z7455 u94 94),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z774,Z4520,Z774,Z774⟩,⟨Z1575,Z5782,Z1575,Z1575⟩,⟨(R u45 Z2297 45),(R Z6739 u94 94),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3207 u94 94) u128 128),Z7648,(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1068 u23 23),(R Z4872 u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z1827 107),Z6174,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),(R Z7137 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3683,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1226 u20 20) u23 23),Z5268,(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2021,Z6354,Z2021,Z2021⟩,⟨Z2759,(R Z7347 u16 16),Z2759,Z2759⟩⟩,⟨⟨Z559,Z4006,Z559,Z559⟩,⟨Z1419,Z5701,Z1419,Z1419⟩,⟨Z2179,Z6542,Z2179,Z2179⟩,⟨Z2989,(R Z7492 u94 94),Z2989,Z2989⟩⟩,⟨⟨Z828,Z4566,Z828,Z828⟩,⟨(R u87 Z1603 87),Z5830,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2323 109),Z6787,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,Z7674,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,Z7748,(R u1 Z18 1)⟩,⟨Z956,Z4668,Z956,Z956⟩,⟨(R u64 Z1629 64),(R Z5968 u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6839 u94 94),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3550,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u70 Z1124 70),Z4991,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1874,(R Z6244 u16 16),Z1874,Z1874⟩,⟨(R u49 Z2577 49),Z7223,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z388,Z3759,Z388,Z388⟩,⟨(R u90 Z1286 90),Z5454,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2057,(R Z6414 u94 94),Z2057,Z2057⟩,⟨(R Z2809 u23 23),(R Z7384 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4106 u120 120),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1474,Z5736,Z1474,Z1474⟩,⟨(R u107 Z2230 107),Z6602,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7574,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3359,(R Z7787 u94 94),Z35⟩,⟨(R u84 Z1018 84),Z4746,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1677 u94 94) u128 128),Z6007,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R Z2484 u128 128),Z6864,(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨(R u65 Z239 65),Z3599,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1181 87),(R Z5025 u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u109 Z1918 109),(R Z6282 u16 16),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u60 Z2636 60),(R Z7301 u16 16),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z455,Z3814,Z455,Z455⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5490 u120 120),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2076,Z6450,Z2076,Z2076⟩,⟨Z2846,Z7424,Z2846,Z2846⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4352,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1518,Z5767,Z1518,Z1518⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6664,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u109 Z3150 109),Z7608,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3434,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1034 84),Z4858,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1779,Z6130,Z1779,Z1779⟩,⟨(R u113 Z2512 113),Z7069,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z309,Z3652,Z309,Z309⟩,⟨(R u87 Z1197 87),Z5247,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u70 Z1984 70),Z6320,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u113 Z2719 113),(R Z7330 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3861,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1385,Z5662,Z1385,Z1385⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6482,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2916,(R Z7459 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u78 Z805 78),Z4536,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1582,Z5789,Z1582,Z1582⟩,⟨(R u45 Z2308 45),(R Z6764 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3211,(R Z7655 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z148,Z3498,Z148,Z148⟩,⟨(R u87 Z1082 87),Z4884,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1840,Z6188,Z1840,Z1840⟩,⟨(R u49 Z2530 49),(R Z7141 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3694,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1230 87),Z5272,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2032,(R Z6366 u94 94),Z2032,Z2032⟩,⟨Z2770,(R Z7355 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R Z586 u16 16),Z4011,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1434 u20 20) u26 26),Z5708,(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨Z2202,Z6554,Z2202,Z2202⟩,⟨(R Z2993 u124 124),Z7508,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4574 u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u87 Z1607 87),Z5846,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2327 109),Z6800,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u64 Z3268 64),Z7680,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,(R Z7772 u94 94),(R u65 Z22 65)⟩,⟨(R Z960 u20 20),(R Z4696 u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1636,Z5978,Z1636,Z1636⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6844,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3557,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u70 Z1131 70),Z5002,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1880,(R Z6256 u16 16),Z1880,Z1880⟩,⟨(R u49 Z2588 49),Z7234,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u70 Z393 70),Z3765,(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1306,Z5465,Z1306,Z1306⟩,⟨Z2061,Z6422,Z2061,Z2061⟩,⟨(R u87 Z2828 87),(R Z7389 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4214,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1484,(R Z5748 u120 120),Z1484,Z1484⟩,⟨(R u107 Z2235 107),Z6612,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u60 Z3076 60),Z7591,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3392,(R Z7792 u94 94),(R u1 Z43 1)⟩,⟨(R u84 Z1022 84),Z4774,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6016,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),Z6872,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z3609,(R u78 (R u70 Z284 70) 78),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1185 87),(R Z5038 u120 120),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1939,Z6296,Z1939,Z1939⟩,⟨(R u84 Z2670 84),(R Z7308 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3821,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1360,(R Z5499 u120 120),Z1360,Z1360⟩,⟨Z2084,(R Z6458 u94 94),Z2084,Z2084⟩,⟨Z2850,Z7428,Z2850,Z2850⟩⟩,⟨⟨(R Z748 u16 16),Z4364,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1534,Z5772,Z1534,Z1534⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6680,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u64 Z3160 64),Z7621,(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3460,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u84 Z1038 84),Z4862,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1784,Z6140,Z1784,Z1784⟩,⟨(R u113 Z2517 113),(R Z7098 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3660,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1201,(R Z5254 u120 120),Z1201,Z1201⟩,⟨(R u70 Z1989 70),Z6328,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2734,(R Z7335 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u43 Z532 43),Z3875,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1399,(R Z5668 u120 120),Z1399,Z1399⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6498 u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2930 113),Z7468,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 Z814 78),Z4552,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1591,(R Z5798 u120 120),Z1591,Z1591⟩,⟨(R u109 Z2314 109),(R (R Z6770 u16 16) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3248,Z7661,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3505,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1096,Z4893,Z1096,Z1096⟩,⟨Z1849,Z6204,Z1849,Z1849⟩,⟨(R u113 Z2550 113),Z7164,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z360,Z3712,Z360,Z360⟩,⟨(R u84 Z1238 84),(R Z5281 u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2044,Z6376,Z2044,Z2044⟩,⟨Z2780,(R Z7360 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R Z590 u16 16),Z4031,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u84 Z1444 84),Z5712,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u43 Z2211 43),(R Z6578 u94 94),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7532 u94 94),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4588,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1611,Z5855,Z1611,Z1611⟩,⟨(R u45 Z2334 45),(R Z6809 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3272 64),Z7693,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3278 64),(R Z7734 u94 94),(R u1 Z4 1)⟩,⟨(R (R Z907 u20 20) u26 26),(R Z4608 u120 120),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R u87 Z1616 87),Z5868,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2358 109),(R Z6820 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3522,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1104,(R Z4900 u120 120),Z1104,Z1104⟩,⟨Z1858,Z6218,Z1858,Z1858⟩,⟨(R u113 Z2555 113),(R Z7184 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3721,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1276 u26 26),(R Z5303 u120 120),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2050,Z6392,Z2050,Z2050⟩,⟨Z2785,(R (R Z7366 u16 16) u94 94),Z2785,Z2785⟩⟩,⟨⟨Z612,Z4043,Z612,Z612⟩,⟨(R u84 Z1456 84),Z5720,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u43 Z2223 43),(R Z6586 u94 94),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3042 107),(R Z7537 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3326,(R Z7778 u94 94),(R u65 Z27 65)⟩,⟨(R u84 Z970 84),(R Z4718 u120 120),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1657,(R Z5994 u94 94),Z1657,Z1657⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6852 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3578,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1143 u94 94),Z5015,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1886,(R Z6268 u16 16),Z1886,Z1886⟩,⟨(R u113 Z2605 113),(R Z7261 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z3794,Z406,Z406⟩,⟨(R u90 Z1342 90),Z5471,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2066,Z6432,Z2066,Z2066⟩,⟨(R u87 Z2833 87),Z7411,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4240 u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1509,Z5756,Z1509,Z1509⟩,⟨(R u107 Z2240 107),Z6638,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3134 109),(R Z7600 u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3413,Z7819,(R u65 Z64 65)⟩,⟨(R u84 Z1027 84),Z4838,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1755,Z6110,Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R Z7055 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3620,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨(R u87 Z1190 87),(R Z5047 u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1967 u6 6),Z6308,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u49 Z2694 49),(R Z7322 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3837,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1371,Z5508,Z1371,Z1371⟩,⟨Z2097,Z6468,Z2097,Z2097⟩,⟨(R u64 Z2855 64),Z7449,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z767,(R Z4500 u120 120),Z767,Z767⟩,⟨(R (R Z1545 u14 14) u26 26),Z5778,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u107 Z2275 107),Z6696,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3189,Z7639,Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1063 u23 23),Z4868,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R u107 Z1815 107),Z6156,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2523 49),Z7112,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z336 87),Z3679,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1222 u20 20) u23 23),(R Z5264 u120 120),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨Z2017,Z6340,Z2017,Z2017⟩,⟨Z2755,(R Z7340 u16 16),Z2755,Z2755⟩⟩,⟨⟨(R u107 Z556 107),Z3975,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1411,Z5691,Z1411,Z1411⟩,⟨Z2176,(R Z6534 u94 94),Z2176,Z2176⟩,⟨(R Z2971 u26 26),Z7479,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R u78 Z819 78),Z4562,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u87 Z1600 87),Z5818,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2320 109),Z6781,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3260 u128 128),Z7669,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R u60 Z3282 60) 64),(R Z7738 u94 94),(R u1 Z9 1)⟩,⟨(R u90 (R u84 Z924 84) 90),Z4652,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1625,Z5960,Z1625,Z1625⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6825,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3545,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1113,Z4956,Z1113,Z1113⟩,⟨Z1864,(R Z6236 u16 16),Z1864,Z1864⟩,⟨Z2574,(R Z7206 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R u70 Z383 70),Z3741,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u90 Z1281 90),Z5312,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2054,Z6406,Z2054,Z2054⟩,⟨Z2801,(R Z7378 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z616,Z4084,Z616,Z616⟩,⟨Z1469,Z5730,Z1469,Z1469⟩,⟨(R u107 Z2227 107),(R Z6592 u94 94),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7570,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,(R Z7783 u94 94),(R u65 Z31 65)⟩,⟨Z982,Z4742,Z982,Z982⟩,⟨(R (R Z1673 u94 94) u128 128),Z6002,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨Z2479,Z6857,Z2479,Z2479⟩⟩,⟨⟨(R u65 Z232 65),Z3585,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u87 Z1178 87),Z5020,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1890,(R Z6276 u16 16),Z1890,Z1890⟩,⟨(R u113 Z2616 113),(R Z7295 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3810,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1349 90),Z5483,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2072,Z6440,Z2072,Z2072⟩,⟨Z2843,Z7417,Z2843,Z2843⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4331,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R Z1515 u94 94),Z5763,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2244 43),Z6658,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3143 109),Z7605,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3420,Z7843,(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z1031 84),Z4849,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1770,Z6120,Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z7062 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z302,Z3637,Z302,Z302⟩,⟨(R u87 Z1194 87),Z5212,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u70 Z1979 70),(R Z6314 u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u113 Z2713 113),(R Z7327 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3858,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1382,Z5658,Z1382,Z1382⟩,⟨(R Z2101 u120 120),Z6476,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2859,(R Z7456 u94 94),Z2859,Z2859⟩⟩,⟨⟨Z775,Z4524,Z775,Z775⟩,⟨Z1576,(R Z5784 u120 120),Z1576,Z1576⟩,⟨(R u45 Z2299 45),Z6742,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7652 u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3493,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1070 87),Z4876,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u107 Z1828 107),Z6182,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),(R Z7138 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3684,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1227 u20 20),Z5269,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2022,Z6356,Z2022,Z2022⟩,⟨Z2760,(R Z7348 u16 16),Z2760,Z2760⟩⟩,⟨⟨Z565,Z4007,Z565,Z565⟩,⟨(R u60 Z1420 60),(R Z5703 u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2195,Z6546,Z2195,Z2195⟩,⟨(R u90 Z2990 90),Z7497,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4568,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1604,(R Z5833 u120 120),Z1604,Z1604⟩,⟨(R u109 Z2324 109),Z6789,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 (R u60 Z3265 60) 64),Z7675,(R u64 (R u60 Z3265 60) 64),(R u64 (R u60 Z3265 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R Z7769 u94 94),(R u65 Z19 65)⟩,⟨(R (R Z957 u20 20) u23 23),Z4672,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1630,Z5970,Z1630,Z1630⟩,⟨Z2382,Z6841,Z2382,Z2382⟩⟩,⟨⟨(R u84 Z187 84),Z3551,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1125,Z4993,Z1125,Z1125⟩,⟨Z1875,(R Z6246 u16 16),Z1875,Z1875⟩,⟨(R u49 Z2578 49),Z7224,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u70 Z390 70),Z3760,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u90 Z1287 90),Z5458,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2058,(R Z6416 u94 94),Z2058,Z2058⟩,⟨(R Z2810 u23 23),(R Z7385 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4108 u120 120),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1475,Z5737,Z1475,Z1475⟩,⟨(R u107 Z2232 107),Z6604,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u60 Z3067 60),(R Z7579 u94 94),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3363,(R Z7788 u94 94),(R u1 Z37 1)⟩,⟨(R u84 Z1019 84),(R Z4747 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6008,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2485 u128 128),Z6869,(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z3601,(R u78 (R u70 Z275 70) 78),(R u78 (R u70 Z275 70) 78)⟩,⟨(R u87 Z1182 87),Z5031,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u109 Z1924 109),(R Z6284 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u60 Z2645 60),(R Z7302 u16 16),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z459,Z3817,Z459,Z459⟩,⟨(R (R u90 Z1356 90) u94 94),Z5493,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2077,Z6452,Z2077,Z2077⟩,⟨Z2847,(R Z7425 u94 94),Z2847,Z2847⟩⟩,⟨⟨Z724,(R Z4354 u120 120),Z724,Z724⟩,⟨Z1521,Z5768,Z1521,Z1521⟩,⟨(R u43 Z2249 43),Z6674,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3151 109),Z7612,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨Z88,Z3436,Z88,Z88⟩,⟨(R u84 Z1035 84),Z4859,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1780,Z6132,Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z7073 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3653,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1198 87),Z5248,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u70 Z1985 70),Z6322,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u113 Z2720 113),(R Z7332 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3864,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1393,Z5664,Z1393,Z1393⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6484,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2921 113),Z7461,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4538 u120 120),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1584,Z5791,Z1584,Z1584⟩,⟨(R u45 Z2310 45),(R Z6766 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3220 64),(R Z7656 u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨Z152,Z3500,Z152,Z152⟩,⟨(R u87 Z1083 87),(R Z4885 u120 120),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1841,Z6194,Z1841,Z1841⟩,⟨(R u49 Z2531 49),(R Z7142 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z348,Z3707,Z348,Z348⟩,⟨(R u87 (R u84 Z1232 84) 87),(R Z5273 u120 120),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨Z2038,(R Z6368 u94 94),Z2038,Z2038⟩,⟨Z2777,(R Z7356 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R Z587 u16 16),Z4012,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u90 Z1440 90),Z5709,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2203,(R Z6572 u94 94),Z2203,Z2203⟩,⟨Z2999,(R Z7513 u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4576 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1608,(R Z5848 u120 120),Z1608,Z1608⟩,⟨(R u109 Z2328 109),Z6802,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 (R u60 Z3269 60) 64),Z7682,(R u64 (R u60 Z3269 60) 64),(R u64 (R u60 Z3269 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3322,(R Z7773 u94 94),(R u65 Z23 65)⟩,⟨(R Z962 u23 23),Z4704,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u64 Z1638 64),Z5980,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6848 u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u1 Z211 1),Z3559,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u70 Z1133 70),Z5003,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1882,(R (R Z6258 u16 16) u94 94),Z1882,Z1882⟩,⟨(R u49 Z2591 49),Z7235,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u70 Z394 70),Z3767,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨(R u90 Z1335 90),Z5466,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2062,Z6424,Z2062,Z2062⟩,⟨(R u87 Z2829 87),(R Z7390 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4216,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1489,(R Z5749 u120 120),Z1489,Z1489⟩,⟨(R u107 Z2236 107),Z6616,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3105,Z7593,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3394,(R Z7794 u94 94),(R u1 Z44 1)⟩,⟨(R u84 Z1023 84),(R Z4780 u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6020,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2492 49),Z6874,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z3610,(R u78 (R u70 Z287 70) 78),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1186 87),Z5042,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1943,Z6298,Z1943,Z1943⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7311 u16 16) u94 94),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z483 u26 26),Z3823,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1361,Z5501,Z1361,Z1361⟩,⟨Z2086,(R Z6460 u94 94),Z2086,Z2086⟩,⟨(R u64 Z2851 64),Z7429,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4474,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5773,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u107 Z2269 107),Z6684,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 Z3169 64),Z7623,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3462,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1039 84),Z4863,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨(R u43 Z1789 43),Z6144,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),Z7102,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z330,Z3671,Z330,Z330⟩,⟨Z1215,Z5256,Z1215,Z1215⟩,⟨Z1990,Z6330,Z1990,Z1990⟩,⟨Z2748,(R Z7336 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u107 Z542 107),Z3881,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1407,Z5670,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6504,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2937 113),Z7470,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u78 Z815 78),Z4554,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1593 u23 23),(R Z5803 u120 120),(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u109 Z2315 109),(R Z6772 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3250,Z7662,Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3506,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1097,(R Z4894 u120 120),Z1097,Z1097⟩,⟨Z1850,Z6208,Z1850,Z1850⟩,⟨(R u113 Z2551 113),Z7167,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z363,Z3715,Z363,Z363⟩,⟨(R u84 Z1244 84),(R Z5288 u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2046,Z6380,Z2046,Z2046⟩,⟨(R Z2781 u120 120),(R (R Z7362 u16 16) u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R Z591 u16 16),Z4032,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u84 Z1447 84),(R Z5713 u120 120),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u43 Z2212 43),(R Z6580 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3018 43),(R Z7533 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z883,Z4592,Z883,Z883⟩,⟨(R u87 Z1612 87),(R Z5858 u120 120),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2335 45),Z6810,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3273 64),(R Z7700 u94 94),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3279 64),(R Z7735 u94 94),(R u1 Z5 1)⟩,⟨(R Z908 u26 26),(R Z4636 u120 120),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1617,(R Z5871 u120 120),Z1617,Z1617⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6822,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z174,Z3524,Z174,Z174⟩,⟨Z1106,Z4903,Z1106,Z1106⟩,⟨Z1859,Z6220,Z1859,Z1859⟩,⟨(R u113 Z2556 113),Z7190,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u70 Z380 70),Z3733,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R Z1278 u26 26),Z5306,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2051,Z6394,Z2051,Z2051⟩,⟨(R Z2786 u120 120),(R (R Z7367 u16 16) u94 94),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z613,Z4047,Z613,Z613⟩,⟨Z1466,(R Z5721 u120 120),Z1466,Z1466⟩,⟨(R u43 Z2224 43),(R Z6587 u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3044 107),Z7548,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3328,(R Z7779 u94 94),(R u65 Z28 65)⟩,⟨(R u84 Z971 84),(R Z4720 u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1659,(R Z5996 u94 94),Z1659,Z1659⟩,⟨Z2435,(R Z6853 u94 94),Z2435,Z2435⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3581,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u87 Z1175 87),Z5016,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1887,(R Z6270 u16 16),Z1887,Z1887⟩,⟨(R u113 Z2612 113),(R Z7262 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3795,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 Z1343 90),Z5472,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2067,Z6434,Z2067,Z2067⟩,⟨(R Z2834 u120 120),Z7413,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u109 Z664 109),Z4248,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1510,(R Z5757 u120 120),Z1510,Z1510⟩,⟨(R u107 Z2241 107),Z6640,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3137 109),(R Z7601 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3415,Z7833,(R u65 Z65 65)⟩,⟨(R u84 Z1028 84),Z4839,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1756,Z6112,Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z7056 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3632,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨(R u87 Z1191 87),Z5050,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z1969 u6 6),Z6310,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u49 Z2700 49),(R (R Z7323 u16 16) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u78 Z496 78),Z3847,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1377,Z5653,Z1377,Z1377⟩,⟨(R Z2098 u120 120),Z6470,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2856,(R Z7453 u94 94),Z2856,Z2856⟩⟩,⟨⟨Z772,Z4514,Z772,Z772⟩,⟨Z1572,(R Z5779 u120 120),Z1572,Z1572⟩,⟨(R u107 Z2277 107),(R Z6732 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3205 u128 128),(R Z7643 u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1064 u23 23),Z4869,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u107 Z1818 107),Z6160,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2524 49),Z7116,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3680,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1223 u20 20) u23 23),Z5266,(R (R Z1223 u20 20) u23 23),(R (R Z1223 u20 20) u23 23)⟩,⟨Z2018,Z6350,Z2018,Z2018⟩,⟨Z2756,(R Z7341 u16 16),Z2756,Z2756⟩⟩,⟨⟨(R u107 Z557 107),Z3983,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1412,Z5692,Z1412,Z1412⟩,⟨Z2177,(R Z6536 u94 94),Z2177,Z2177⟩,⟨Z2978,Z7483,Z2978,Z2978⟩⟩,⟨⟨Z822,Z4564,Z822,Z822⟩,⟨Z1601,(R Z5819 u120 120),Z1601,Z1601⟩,⟨(R u109 Z2321 109),(R Z6784 u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3261 u128 128),Z7670,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R u60 Z3283 60) 64),(R Z7739 u94 94),(R u1 Z12 1)⟩,⟨(R u90 Z927 90),Z4656,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1626,Z5964,Z1626,Z1626⟩,⟨(R u109 Z2363 109),(R Z6830 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3546,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1116 u6 6),(R Z4962 u120 120),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨Z1870,(R Z6240 u16 16),Z1870,Z1870⟩,⟨Z2575,Z7215,Z2575,Z2575⟩⟩,⟨⟨Z384,Z3756,Z384,Z384⟩,⟨(R u90 Z1283 90),Z5444,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2055,Z6410,Z2055,Z2055⟩,⟨Z2804,(R Z7379 u16 16),Z2804,Z2804⟩⟩,⟨⟨Z617,Z4096,Z617,Z617⟩,⟨Z1470,Z5733,Z1470,Z1470⟩,⟨(R u107 Z2228 107),(R Z6594 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u60 Z3061 60),Z7572,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,(R Z7784 u94 94),(R u65 Z32 65)⟩,⟨(R u84 Z1016 84),Z4743,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1674 u94 94) u128 128),Z6005,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R Z2482 u128 128),Z6858,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z233 65),Z3593,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1179 87),Z5022,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u45 Z1892 45),(R Z6278 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,(R (R Z7298 u16 16) u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z446 65),Z3811,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u90 Z1353 90),(R Z5484 u120 120),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2074,Z6442,Z2074,Z2074⟩,⟨Z2844,Z7418,Z2844,Z2844⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),Z4340,(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R Z1516 u94 94),(R Z5764 u120 120),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6660,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3145 109),Z7606,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3432,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1032 84),(R Z4855 u120 120),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1774,Z6122,Z1774,Z1774⟩,⟨(R u113 Z2510 113),(R Z7063 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z304,Z3639,Z304,Z304⟩,⟨(R u87 Z1195 87),(R Z5218 u120 120),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1981,(R Z6315 u94 94),Z1981,Z1981⟩,⟨(R u113 Z2714 113),(R Z7328 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3859,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1383,(R Z5659 u120 120),Z1383,Z1383⟩,⟨Z2102,Z6478,Z2102,Z2102⟩,⟨(R u64 Z2860 64),(R Z7457 u94 94),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z776,Z4532,Z776,Z776⟩,⟨Z1578,(R Z5785 u120 120),Z1578,Z1578⟩,⟨(R u45 Z2301 45),(R Z6755 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3209 u94 94),(R Z7653 u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨Z139,Z3495,Z139,Z139⟩,⟨(R u87 Z1071 87),Z4878,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1833,Z6184,Z1833,Z1833⟩,⟨(R u49 Z2528 49),(R Z7139 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z344,Z3688,Z344,Z344⟩,⟨(R u87 (R u84 Z1228 84) 87),Z5270,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z2025,Z6362,Z2025,Z2025⟩,⟨Z2768,(R (R Z7353 u16 16) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z567,Z4008,Z567,Z567⟩,⟨(R u60 Z1423 60),(R Z5704 u120 120),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2198,Z6548,Z2198,Z2198⟩,⟨(R u90 Z2991 90),(R Z7503 u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4570,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1605,(R Z5834 u120 120),Z1605,Z1605⟩,⟨(R u109 Z2325 109),Z6793,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3266 64),Z7678,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,(R Z7770 u94 94),(R u65 Z20 65)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z4680 u120 120),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R u64 Z1632 64),Z5972,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6842,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z189,Z3553,Z189,Z189⟩,⟨(R u70 Z1127 70),(R Z4998 u120 120),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1876,(R Z6248 u16 16),Z1876,Z1876⟩,⟨(R u49 Z2579 49),(R Z7229 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 Z391 70),Z3761,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1292,(R Z5460 u120 120),Z1292,Z1292⟩,⟨Z2059,Z6418,Z2059,Z2059⟩,⟨(R Z2811 u23 23),(R Z7386 u16 16),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4207,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1477,(R Z5743 u120 120),Z1477,Z1477⟩,⟨(R u107 Z2233 107),Z6608,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u64 (R u60 Z3069 60) 64),Z7584,(R u64 (R u60 Z3069 60) 64),(R u64 (R u60 Z3069 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,(R Z7789 u94 94),(R u1 Z38 1)⟩,⟨(R u84 Z1020 84),Z4749,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z6012,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2486 u128 128),Z6870,(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3602,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1183 87),(R Z5032 u120 120),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u109 Z1930 109),(R Z6288 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2651 u20 20),(R Z7303 u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z463,Z3818,Z463,Z463⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5495 u120 120),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2080,Z6454,Z2080,Z2080⟩,⟨(R u64 Z2848 64),Z7426,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4355 u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1523,Z5769,Z1523,Z1523⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6676,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3153,Z7618,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3437,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u84 Z1036 84),Z4860,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1781,(R Z6134 u94 94),Z1781,Z1781⟩,⟨(R u113 Z2515 113),Z7078,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z324 u23 23),Z3654,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u87 Z1199 87),Z5251,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u70 Z1987 70),Z6324,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u113 Z2725 113),(R Z7333 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3866,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1397,Z5665,Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6486,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2924 113),Z7463,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4540 u120 120),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1585,(R Z5792 u120 120),Z1585,Z1585⟩,⟨(R u45 Z2312 45),(R Z6767 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3229,(R Z7657 u94 94),Z3229,Z3229⟩⟩⟩,⟨⟨⟨Z154,Z3501,Z154,Z154⟩,⟨Z1093,(R Z4890 u120 120),Z1093,Z1093⟩,⟨Z1843,(R Z6198 u94 94),Z1843,Z1843⟩,⟨(R u49 Z2532 49),(R Z7143 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z353,Z3708,Z353,Z353⟩,⟨(R u87 (R u84 Z1233 84) 87),Z5275,(R u87 (R u84 Z1233 84) 87),(R u87 (R u84 Z1233 84) 87)⟩,⟨Z2041,Z6370,Z2041,Z2041⟩,⟨Z2778,(R Z7357 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R Z588 u16 16),Z4015,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z5710,(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨Z2204,(R Z6574 u94 94),Z2204,Z2204⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7522 u94 94),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4584,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1609 87),(R Z5849 u120 120),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2330 45),Z6806,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 (R u60 Z3270 60) 64),Z7683,(R u64 (R u60 Z3270 60) 64),(R u64 (R u60 Z3270 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3323,(R Z7774 u94 94),(R u65 Z24 65)⟩,⟨(R u87 (R u84 Z967 84) 87),Z4708,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R u64 Z1640 64),Z5982,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6849 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3572,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1134,(R Z5008 u120 120),Z1134,Z1134⟩,⟨Z1883,(R (R Z6260 u16 16) u94 94),Z1883,Z1883⟩,⟨(R u113 Z2602 113),(R Z7258 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u70 Z395 70),Z3769,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u90 Z1336 90),Z5467,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2063,Z6426,Z2063,Z2063⟩,⟨Z2830,(R Z7392 u16 16),Z2830,Z2830⟩⟩,⟨⟨(R u109 Z657 109),Z4228,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1503,Z5753,Z1503,Z1503⟩,⟨(R u107 Z2237 107),Z6618,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3115 45),(R Z7597 u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3395,Z7797,(R u1 Z45 1)⟩,⟨(R u84 Z1024 84),Z4803,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1731,Z6024,Z1731,Z1731⟩,⟨(R u49 Z2495 49),Z6878,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u78 (R u70 Z288 70) 78),Z3613,(R u78 (R u70 Z288 70) 78),(R u78 (R u70 Z288 70) 78)⟩,⟨(R u87 Z1187 87),(R Z5043 u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1955,Z6300,Z1955,Z1955⟩,⟨Z2681,(R Z7314 u16 16),Z2681,Z2681⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3825,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1362,Z5502,Z1362,Z1362⟩,⟨Z2090,Z6462,Z2090,Z2090⟩,⟨Z2852,Z7430,Z2852,Z2852⟩⟩,⟨⟨Z750,Z4476,Z750,Z750⟩,⟨(R Z1541 u26 26),Z5774,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u107 Z2270 107),Z6690,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3171 64),Z7627,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3463,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1040 84),(R Z4864 u120 120),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u43 Z1801 43),Z6146,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2520 113),Z7103,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3672,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1216,Z5257,Z1216,Z1216⟩,⟨Z1996,Z6332,Z1996,Z1996⟩,⟨Z2749,(R Z7337 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R u107 Z548 107),Z3885,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1408,Z5671,Z1408,Z1408⟩,⟨Z2155,Z6508,Z2155,Z2155⟩,⟨Z2942,Z7474,Z2942,Z2942⟩⟩,⟨⟨(R u78 Z816 78),Z4556,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R Z1594 u23 23),(R Z5807 u120 120),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2316 109),(R Z6773 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3252,Z7663,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3517,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1099,Z4896,Z1099,Z1099⟩,⟨Z1852,Z6210,Z1852,Z1852⟩,⟨(R u113 Z2552 113),(R Z7175 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z372,Z3716,Z372,Z372⟩,⟨Z1254,Z5290,Z1254,Z1254⟩,⟨Z2047,Z6384,Z2047,Z2047⟩,⟨(R Z2782 u120 120),(R (R Z7363 u16 16) u94 94),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z602,(R Z4034 u120 120),Z602,Z602⟩,⟨(R u90 (R u84 Z1450 84) 90),Z5715,(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨(R u43 Z2214 43),(R Z6582 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u43 Z3019 43),(R Z7534 u94 94),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R (R Z904 u20 20) u26 26),Z4596,(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R u87 Z1613 87),(R Z5859 u120 120),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2337 45),Z6812,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 (R u60 Z3275 60) 64),(R Z7701 u94 94),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 Z3280 64),(R Z7736 u94 94),(R u1 Z6 1)⟩,⟨(R u90 (R u84 Z920 84) 90),Z4644,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨(R u87 Z1618 87),Z5903,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2360 109),Z6823,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3528,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1108,Z4927,Z1108,Z1108⟩,⟨Z1862,Z6226,Z1862,Z1862⟩,⟨(R u113 Z2557 113),(R Z7193 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 Z381 70),Z3735,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨(R Z1279 u26 26),(R Z5308 u120 120),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2052,Z6402,Z2052,Z2052⟩,⟨Z2787,(R (R Z7368 u16 16) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z614,Z4080,Z614,Z614⟩,⟨Z1467,Z5723,Z1467,Z1467⟩,⟨(R u43 Z2225 43),(R Z6588 u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3045 107),Z7568,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3339,(R Z7780 u94 94),(R u65 Z29 65)⟩,⟨(R u87 Z979 87),Z4732,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1668,Z5998,Z1668,Z1668⟩,⟨(R Z2457 u16 16),(R Z6854 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3582,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u87 Z1176 87),(R Z5017 u120 120),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1888,(R Z6272 u16 16),Z1888,Z1888⟩,⟨(R u113 Z2613 113),(R Z7263 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3799,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1347 90),(R Z5477 u120 120),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2068,Z6436,Z2068,Z2068⟩,⟨Z2841,(R Z7414 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4252,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R Z1513 u94 94),Z5759,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2242,Z6648,Z2242,Z2242⟩,⟨(R u109 Z3139 109),(R Z7602 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3417,Z7834,(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z1029 84),(R Z4845 u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1768,Z6116,Z1768,Z1768⟩,⟨(R u113 Z2507 113),(R Z7058 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u70 Z296 70),Z3633,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u87 Z1192 87),(R Z5052 u120 120),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u70 Z1973 70),Z6312,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u113 Z2708 113),(R Z7325 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3848,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1378,Z5656,Z1378,Z1378⟩,⟨(R Z2099 u120 120),Z6472,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u64 Z2857 64),(R Z7454 u94 94),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z773,Z4516,Z773,Z773⟩,⟨Z1573,Z5781,Z1573,Z1573⟩,⟨(R Z2294 u124 124),Z6735,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3206 u94 94) u128 128),Z7646,(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1065 u23 23),Z4871,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u107 Z1819 107),(R Z6172 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R Z7128 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z341,Z3682,Z341,Z341⟩,⟨(R (R Z1224 u20 20) u23 23),Z5267,(R (R Z1224 u20 20) u23 23),(R (R Z1224 u20 20) u23 23)⟩,⟨Z2020,Z6352,Z2020,Z2020⟩,⟨Z2757,(R (R Z7344 u16 16) u94 94),Z2757,Z2757⟩⟩,⟨⟨(R u107 Z558 107),Z4003,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1413,(R Z5698 u120 120),Z1413,Z1413⟩,⟨Z2178,Z6540,Z2178,Z2178⟩,⟨(R u90 Z2979 90),Z7484,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z823,Z4565,Z823,Z823⟩,⟨Z1602,(R Z5828 u120 120),Z1602,Z1602⟩,⟨(R u109 Z2322 109),Z6785,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3262 u128 128),Z7673,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 Z3284 64),Z7742,(R u1 Z16 1)⟩,⟨Z936,(R Z4660 u120 120),Z936,Z936⟩,⟨Z1627,(R Z5966 u16 16),Z1627,Z1627⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6833,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3547,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1119 u6 6),Z4965,(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1873,(R Z6242 u16 16),Z1873,Z1873⟩,⟨(R u49 Z2576 49),(R Z7218 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z386,Z3758,Z386,Z386⟩,⟨(R u90 Z1284 90),(R Z5450 u120 120),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2056,Z6412,Z2056,Z2056⟩,⟨Z2808,(R Z7383 u16 16),Z2808,Z2808⟩⟩,⟨⟨Z618,Z4104,Z618,Z618⟩,⟨Z1471,(R Z5734 u120 120),Z1471,Z1471⟩,⟨(R u107 Z2229 107),(R Z6596 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7573,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R Z7785 u94 94),(R u65 Z34 65)⟩,⟨(R u84 Z1017 84),Z4744,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1675 u94 94) u128 128),Z6006,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨Z2483,Z6863,Z2483,Z2483⟩⟩,⟨⟨(R u65 Z237 65),Z3598,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1180 87),Z5023,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u45 Z1904 45),(R Z6280 u16 16),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2628,(R Z7300 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z449 65),Z3813,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5487,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2075,Z6444,Z2075,Z2075⟩,⟨(R u64 Z2845 64),Z7419,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4350,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R Z1517 u94 94),Z5766,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u43 Z2246 43),Z6662,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3147 109),Z7607,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3433,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1033 84),Z4857,(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1778,Z6124,Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z7066 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z305,Z3641,Z305,Z305⟩,⟨(R u87 Z1196 87),Z5221,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u70 Z1982 70),(R Z6316 u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u113 Z2718 113),(R Z7329 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z512,Z3860,Z512,Z512⟩,⟨Z1384,Z5661,Z1384,Z1384⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6480,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),(R Z7458 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 Z804 78),Z4534,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1579,Z5788,Z1579,Z1579⟩,⟨(R u45 Z2306 45),Z6758,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3210 u94 94) u128 128),(R Z7654 u94 94),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3496,Z141,Z141⟩,⟨(R u87 Z1072 87),(R Z4879 u120 120),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1837,Z6186,Z1837,Z1837⟩,⟨(R u49 Z2529 49),(R Z7140 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3691,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1229 87),Z5271,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2026,Z6364,Z2026,Z2026⟩,⟨Z2769,(R Z7354 u16 16),Z2769,Z2769⟩⟩,⟨⟨Z579,Z4010,Z579,Z579⟩,⟨(R u60 Z1432 60),Z5707,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2201,Z6550,Z2201,Z2201⟩,⟨(R u90 Z2992 90),Z7506,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4572,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1606 87),(R Z5843 u120 120),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2326 109),(R Z6797 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3267 64),Z7679,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,(R Z7771 u94 94),(R u65 Z21 65)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z4694 u120 120),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R u64 Z1634 64),Z5976,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6843,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z194,Z3555,Z194,Z194⟩,⟨Z1128,Z5000,Z1128,Z1128⟩,⟨Z1879,(R Z6252 u16 16),Z1879,Z1879⟩,⟨(R u49 Z2587 49),Z7233,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u70 Z392 70),Z3763,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1293,Z5464,Z1293,Z1293⟩,⟨Z2060,Z6420,Z2060,Z2060⟩,⟨(R Z2812 u23 23),(R Z7388 u16 16),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4212,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1481,Z5746,Z1481,Z1481⟩,⟨(R u107 Z2234 107),Z6610,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u64 (R u60 Z3070 60) 64),(R Z7588 u94 94),(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3388,(R Z7791 u94 94),(R u1 Z39 1)⟩,⟨(R u84 Z1021 84),Z4750,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6014,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),Z6871,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3608,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u87 Z1184 87),Z5034,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u109 Z1931 109),Z6294,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u84 Z2664 84),(R Z7307 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z474,Z3820,Z474,Z474⟩,⟨(R (R u90 Z1359 90) u94 94),Z5498,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2082,Z6456,Z2082,Z2082⟩,⟨(R u64 Z2849 64),Z7427,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4356 u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1528,(R Z5770 u120 120),Z1528,Z1528⟩,⟨(R u43 Z2251 43),Z6678,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3158,Z7619,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3439,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u84 Z1037 84),Z4861,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1782,(R Z6136 u94 94),Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R Z7086 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z325 u23 23),Z3656,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R u87 Z1200 87),Z5253,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u70 Z1988 70),Z6326,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u113 Z2726 113),(R (R Z7334 u16 16) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3868,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1398,Z5667,Z1398,Z1398⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6488,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2928 113),Z7464,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z813,Z4548,Z813,Z813⟩,⟨Z1588,Z5797,Z1588,Z1588⟩,⟨(R u109 Z2313 109),(R Z6769 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3237,(R Z7658 u94 94),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z159,Z3503,Z159,Z159⟩,⟨Z1095,Z4892,Z1095,Z1095⟩,⟨Z1847,(R Z6200 u94 94),Z1847,Z1847⟩,⟨(R u113 Z2549 113),Z7163,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z359,Z3710,Z359,Z359⟩,⟨(R u87 Z1235 87),Z5276,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2043,Z6372,Z2043,Z2043⟩,⟨Z2779,(R Z7358 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z589,Z4016,Z589,Z589⟩,⟨(R u90 Z1442 90),Z5711,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨Z2206,(R Z6576 u94 94),Z2206,Z2206⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7531 u94 94),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4586,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,(R Z5853 u120 120),Z1610,Z1610⟩,⟨(R u45 Z2331 45),Z6808,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R u60 Z3271 60) 64),Z7685,(R u64 (R u60 Z3271 60) 64),(R u64 (R u60 Z3271 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3324,(R Z7776 u94 94),(R u65 Z25 65)⟩,⟨(R u87 (R u84 Z968 84) 87),(R Z4714 u120 120),(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u64 Z1643 64),Z5984,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6850 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z218 u6 6),Z3574,(R Z218 u6 6),(R Z218 u6 6)⟩,⟨(R u70 Z1137 70),Z5010,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1884,(R Z6264 u16 16),Z1884,Z1884⟩,⟨(R u113 Z2603 113),(R Z7259 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z399,Z3774,Z399,Z399⟩,⟨(R u90 Z1337 90),Z5468,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2064,Z6428,Z2064,Z2064⟩,⟨(R u87 Z2831 87),(R Z7393 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 Z659 109),Z4236,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1506,Z5754,Z1506,Z1506⟩,⟨(R u107 Z2238 107),Z6620,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3121 45),(R Z7598 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3399,Z7798,(R u70 (R u65 Z62 65) 70)⟩,⟨(R u84 Z1025 84),(R Z4809 u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1742,Z6102,Z1742,Z1742⟩,⟨(R u49 Z2496 49),Z7041,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u70 Z289 70),Z3614,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u87 Z1188 87),Z5045,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1964,Z6302,Z1964,Z1964⟩,⟨(R u49 Z2682 49),(R Z7320 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3830,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1365,(R Z5504 u120 120),Z1365,Z1365⟩,⟨Z2093,Z6464,Z2093,Z2093⟩,⟨Z2853,Z7432,Z2853,Z2853⟩⟩,⟨⟨Z758,Z4488,Z758,Z758⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5775 u120 120),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u107 Z2272 107),Z6692,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3173 64),Z7628,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z1041 84),Z4866,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨(R u43 Z1802 43),Z6148,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2521 113),(R Z7109 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z333,Z3674,Z333,Z333⟩,⟨Z1217,Z5258,Z1217,Z1217⟩,⟨Z2006,Z6334,Z2006,Z2006⟩,⟨Z2750,(R Z7338 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R u107 Z551 107),Z3886,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1409,(R Z5676 u120 120),Z1409,Z1409⟩,⟨Z2174,Z6518,Z2174,Z2174⟩,⟨Z2946,Z7475,Z2946,Z2946⟩⟩,⟨⟨(R u78 Z817 78),Z4558,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R Z1596 u23 23),(R Z5812 u120 120),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u109 Z2317 109),(R Z6775 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3255,Z7667,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3519,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1100,Z4897,Z1100,Z1100⟩,⟨Z1853,Z6212,Z1853,Z1853⟩,⟨(R u113 Z2553 113),(R Z7176 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3718,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1273,Z5296,Z1273,Z1273⟩,⟨Z2048,Z6386,Z2048,Z2048⟩,⟨(R Z2783 u120 120),(R (R Z7364 u16 16) u94 94),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z605,(R Z4035 u120 120),Z605,Z605⟩,⟨(R u90 Z1451 90),Z5716,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u43 Z2216 43),(R Z6584 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3037 107),(R Z7535 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z4604,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1614,(R Z5864 u120 120),Z1614,Z1614⟩,⟨(R u109 Z2356 109),Z6813,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 (R u60 Z3276 60) 64),Z7708,(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34676 ok34676)
