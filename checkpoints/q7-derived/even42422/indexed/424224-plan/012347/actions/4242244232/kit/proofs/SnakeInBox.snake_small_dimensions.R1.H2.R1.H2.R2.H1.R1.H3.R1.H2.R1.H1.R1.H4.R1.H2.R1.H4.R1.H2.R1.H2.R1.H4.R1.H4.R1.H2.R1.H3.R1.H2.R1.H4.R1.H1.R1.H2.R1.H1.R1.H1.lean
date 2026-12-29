import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s25671 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 201017) (lf 3589) (lf 3589)) (node (lf 46485129) (lf 13765134815262) (lf 46485129) (lf 46485129)) (node (lf 38467) (lf 29974151206) (lf 38467) (lf 38467)) (node (lf 124651) (lf 8388193296097294) (lf 124651) (lf 124651))) (node (node (lf 52769417) (lf 199029) (lf 52769417) (lf 52769417)) (node (lf 16241464267940) (lf 17068231524398) (lf 16241464267940) (lf 16241464267940)) (node (lf 5984586550283113540) (lf 15971284734000) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62248651) (lf 8316590553594916) (lf 62248651) (lf 62248651))) (node (node (lf 47000211) (lf 51216448) (lf 47000211) (lf 47000211)) (node (lf 64309909) (lf 30113579066) (lf 64309909) (lf 64309909)) (node (lf 108227) (lf 11700580406280) (lf 108227) (lf 108227)) (node (lf 66448085) (lf 16379960391736) (lf 66448085) (lf 66448085))) (node (node (lf 81439) (lf 30102568976) (lf 81439) (lf 81439)) (node (lf 17205419664538) (lf 33887942776) (lf 17205419664538) (lf 17205419664538)) (node (lf 113363) (lf 14316489167884) (lf 113363) (lf 113363)) (lf 31769153))) (node (node (node (lf 99979) (lf 211273) (lf 99979) (lf 99979)) (node (lf 15967660887204) (lf 41483294) (lf 15967660887204) (lf 15967660887204)) (node (lf 8036082504795268) (lf 28362962980) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 26511909) (lf 12667242704938) (lf 26511909) (lf 26511909))) (node (node (lf 9434640309819914) (lf 26210229264) (lf 9434640309819914) (lf 9434640309819914)) (node (lf 14910510631) (lf 30097850414) (lf 14910510631) (lf 14910510631)) (node (lf 14919441935) (lf 16385214307384) (lf 14919441935) (lf 14919441935)) (node (lf 31871310509) (lf 8601226896791590) (lf 31871310509) (lf 31871310509))) (node (node (lf 8138247) (lf 28505341012) (lf 8138247) (lf 8138247)) (node (lf 6697699689188502) (lf 8740318608402496) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 42567) (lf 7331424369671176) (lf 42567) (lf 42567)) (node (lf 31773241) (lf 16798721298492) (lf 31773241) (lf 31773241))) (node (node (lf 59064991) (lf 25809682456) (lf 59064991) (lf 59064991)) (node (lf 8740695599) (lf 28357172236) (lf 8740695599) (lf 8740695599)) (node (lf 25475661) (lf 13080607613964) (lf 25475661) (lf 25475661)) (lf 203021))) (node (node (node (lf 43330181) (lf 214359) (lf 43330181) (lf 43330181)) (node (lf 12804953031818) (lf 27425544236) (lf 12804953031818) (lf 12804953031818)) (node (lf 5912387943877872708) (lf 16247770634278) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 29150759) (lf 25543343164) (lf 29150759) (lf 29150759))) (node (node (lf 14177456430730) (lf 26213899294) (lf 14177456430730) (lf 14177456430730)) (node (lf 20899323730988) (lf 8880230121902134) (lf 20899323730988) (lf 20899323730988)) (node (lf 10892384841) (lf 16246167885892) (lf 10892384841) (lf 10892384841)) (node (lf 12886153764588590) (lf 8175441552633898) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 9857679021583368) (lf 17350645315704) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 48590489) (lf 33338486856) (lf 48590489) (lf 48590489)) (node (lf 126663) (lf 12114504722444) (lf 126663) (lf 126663)) (lf 66451179)) (node (node (lf 84643) (lf 8883524630278168) (lf 84643) (lf 84643)) (node (lf 25954186935) (lf 58488844) (lf 25954186935) (lf 25954186935)) (node (lf 48719) (lf 16243326221324) (lf 48719) (lf 48719)) (lf 210207))) (node (node (node (lf 3359904261) (lf 199017) (lf 3359904261) (lf 3359904261)) (node (lf 8200149541) (lf 12806265531438) (lf 8200149541) (lf 8200149541)) (node (lf 8177644761352328) (lf 15972893773866) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 24755145328712) (lf 7330053738222628) (lf 24755145328712) (lf 24755145328712))) (node (node (lf 9575653213215752) (lf 33874049070) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 49114803) (lf 17066890948662) (lf 49114803) (lf 49114803)) (node (lf 28105872017) (lf 13074970449928) (lf 28105872017) (lf 28105872017)) (node (lf 125557) (lf 8316179847344176) (lf 125557) (lf 125557))) (node (node (lf 81563) (lf 17336668019728) (lf 81563) (lf 81563)) (node (lf 95803) (lf 54066254) (lf 95803) (lf 95803)) (node (lf 56994505) (lf 14315683858444) (lf 56994505) (lf 56994505)) (lf 34022742236)) (node (node (lf 60119717) (lf 21239454750) (lf 60119717) (lf 60119717)) (node (lf 8740172337) (lf 14522663851022) (lf 8740172337) (lf 8740172337)) (node (lf 54885) (lf 11701385712654) (lf 54885) (lf 54885)) (lf 207143)))) (node (node (node (node (lf 34311) (lf 198973) (lf 34311) (lf 34311)) (node (lf 61165193) (lf 27690310686) (lf 61165193) (lf 61165193)) (node (lf 100933) (lf 58540092) (lf 100933) (lf 100933)) (node (lf 124579) (lf 6696732888421396) (lf 124579) (lf 124579))) (node (node (lf 11278859) (lf 203659) (lf 11278859) (lf 11278859)) (node (lf 6589011495) (lf 53516334) (lf 6589011495) (lf 6589011495)) (node (lf 31864494795) (lf 16795918460976) (lf 31864494795) (lf 31864494795)) (node (lf 62772907) (lf 11704606938150) (lf 62772907) (lf 62772907))) (node (node (lf 18977855382532) (lf 52512328) (lf 18977855382532) (lf 18977855382532)) (node (lf 32797444244) (lf 33871689786) (lf 32797444244) (lf 32797444244)) (node (lf 12504566293) (lf 7330462296989704) (lf 12504566293) (lf 12504566293)) (node (lf 31780407) (lf 14319173532732) (lf 31780407) (lf 31780407))) (node (node (lf 10069198377856014) (lf 8883523556536336) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 16793237037) (lf 28364553770) (lf 16793237037) (lf 16793237037)) (node (lf 114387) (lf 16790399767564) (lf 114387) (lf 114387)) (lf 201607))) (node (node (node (lf 5509637) (lf 209227) (lf 5509637) (lf 5509637)) (node (lf 15967660886152) (lf 12804923350060) (lf 15967660886152) (lf 15967660886152)) (node (lf 20746823) (lf 16246159497252) (lf 20746823) (lf 20746823)) (node (lf 61196965) (lf 15965777612842) (lf 61196965) (lf 61196965))) (node (node (lf 4165213707) (lf 14044983498768) (lf 4165213707) (lf 4165213707)) (node (lf 8468057615) (lf 17350626701358) (lf 8468057615) (lf 8468057615)) (node (lf 6020685853485730830) (lf 29985120316) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34019318445) (lf 6697148158074922) (lf 34019318445) (lf 34019318445))) (node (node (lf 41758355) (lf 58820192) (lf 41758355) (lf 41758355)) (node (lf 8668436978551958) (lf 8741143242129472) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 6165082517612825622) (lf 8317823746088968) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33484550841) (lf 8601230118017086) (lf 33484550841) (lf 33484550841))) (node (node (lf 50676377) (lf 26883428376) (lf 50676377) (lf 50676377)) (node (lf 17062723119) (lf 58540044) (lf 17062723119) (lf 17062723119)) (node (lf 32815693) (lf 16242520911884) (lf 32815693) (lf 32815693)) (lf 211217))) (node (node (node (lf 3936775) (lf 212315) (lf 3936775) (lf 3936775)) (node (lf 16105366963338) (lf 7895890987624492) (lf 16105366963338) (lf 16105366963338)) (node (lf 31325523653) (lf 15348110221354) (lf 31325523653) (lf 31325523653)) (node (lf 61197991) (lf 31717382204) (lf 61197991) (lf 61197991))) (node (node (lf 2285640201) (lf 42810398) (lf 2285640201) (lf 2285640201)) (node (lf 20899323729936) (lf 14043233949750) (lf 20899323729936) (lf 20899323729936)) (node (lf 10892382737) (lf 16248990390376) (lf 10892382737) (lf 10892382737)) (node (lf 32139496654) (lf 14316489177130) (lf 32139496654) (lf 32139496654))) (node (node (lf 21649239689) (lf 6414432739015696) (lf 21649239689) (lf 21649239689)) (node (lf 48590489) (lf 17344184776776) (lf 48590489) (lf 48590489)) (node (lf 111193) (lf 16375128533004) (lf 111193) (lf 111193)) (lf 17351060346042)) (node (node (lf 84517) (lf 6556134180149278) (lf 84517) (lf 84517)) (node (lf 25819968694) (lf 29981968396) (lf 25819968694) (lf 25819968694)) (node (lf 114383) (lf 10189557213198) (lf 114383) (lf 114383)) (lf 218399))) (node (node (node (lf 9293624183622660) (lf 207209) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 14645748269) (lf 17341768297518) (lf 14645748269) (lf 14645748269)) (node (lf 20748875) (lf 16795916888106) (lf 20748875) (lf 20748875)) (node (lf 33481411273) (lf 12116655366180) (lf 33481411273) (lf 33481411273))) (node (node (lf 28089589385) (lf 51211318) (lf 28089589385) (lf 28089589385)) (node (lf 63796915) (lf 7472306008916026) (lf 63796915) (lf 63796915)) (node (lf 30253882001) (lf 9776435043336) (lf 30253882001) (lf 30253882001)) (node (lf 34022484723) (lf 15966568216624) (lf 34022484723) (lf 34022484723))) (node (node (lf 41760403) (lf 7894100523119632) (lf 41760403) (lf 41760403)) (node (lf 16524801587) (lf 8881883415887956) (lf 16524801587) (lf 16524801587)) (node (lf 65389273) (lf 16789594458124) (lf 65389273) (lf 65389273)) (lf 33353327)) (node (node (lf 10351220965000198) (lf 8738252460682270) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 11263474171670576) (lf 15349176627214) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 58987) (lf 8315625528123406) (lf 58987) (lf 58987)) (lf 203051)))) (node (node (node (node (lf 71301) (lf 209815) (lf 71301) (lf 71301)) (node (lf 48581257) (lf 28495620126) (lf 48581257) (lf 48581257)) (node (lf 13578312261) (lf 31197053032) (lf 13578312261) (lf 13578312261)) (node (lf 30724709) (lf 11704364717092) (lf 30724709) (lf 30724709))) (node (node (lf 53288587) (lf 213919) (lf 53288587) (lf 53288587)) (node (lf 8468586023) (lf 17070110579758) (lf 8468586023) (lf 8468586023)) (node (lf 31867640517) (lf 16246163167282) (lf 31867640517) (lf 31867640517)) (node (lf 121453) (lf 12666679619622) (lf 121453) (lf 121453))) (node (node (lf 55915157) (lf 17344739735628) (lf 55915157) (lf 55915157)) (node (lf 8470160935) (lf 8739493974675520) (lf 8470160935) (lf 8470160935)) (node (lf 6128983214411523092) (lf 7331012052807688) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 65400503) (lf 15969252575292) (lf 65400503) (lf 65400503))) (node (node (lf 25677346447) (lf 7893139524179992) (lf 25677346447) (lf 25677346447)) (node (lf 21732014455354) (lf 15346490689544) (lf 21732014455354) (lf 21732014455354)) (node (lf 108235) (lf 13080339177484) (lf 108235) (lf 108235)) (lf 209815))) (node (node (node (lf 9705989) (lf 215375) (lf 9705989) (lf 9705989)) (node (lf 5370334616419582986) (lf 17340426116140) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 52792967) (lf 14522670142502) (lf 52792967) (lf 52792967)) (node (lf 64342725) (lf 23664293936) (lf 64342725) (lf 64342725))) (node (node (lf 10611335695) (lf 17343518406672) (lf 10611335695) (lf 10611335695)) (node (lf 5442533085787212814) (lf 25012237366) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 32132931215) (lf 32002333756) (lf 32132931215) (lf 32132931215)) (node (lf 17349179185324) (lf 8315629286219818) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 48049799) (lf 65095288) (lf 48049799) (lf 48049799)) (node (lf 16255315481) (lf 33873262656) (lf 16255315481) (lf 16255315481)) (node (lf 126681) (lf 11426502024204) (lf 126681) (lf 126681)) (lf 8777846451450040)) (node (node (lf 59081377) (lf 28494047256) (lf 59081377) (lf 59081377)) (node (lf 17062196791) (lf 29974088716) (lf 17062196791) (lf 17062196791)) (node (lf 115421) (lf 26324531212) (lf 115421) (lf 115421)) (lf 198933))) (node (node (node (lf 39654023) (lf 215393) (lf 39654023) (lf 39654023)) (node (lf 6588487181) (lf 8881878047178796) (lf 6588487181) (lf 6588487181)) (node (lf 31329718981) (lf 28364535850) (lf 31329718981) (lf 31329718981)) (node (lf 64868007) (lf 16244145182788) (lf 64868007) (lf 64868007))) (node (node (lf 10876100105) (lf 13426112888876) (lf 10876100105) (lf 10876100105)) (node (lf 50684561) (lf 30112530486) (lf 50684561) (lf 50684561)) (node (lf 13040392721) (lf 16386966215788) (lf 13040392721) (lf 13040392721)) (node (lf 124531) (lf 16790399776810) (lf 124531) (lf 124531))) (node (node (lf 29167530633) (lf 10877037722640) (lf 29167530633) (lf 29167530633)) (node (lf 50688665) (lf 33339535436) (lf 50688665) (lf 50688665)) (node (lf 23374361) (lf 41973772) (lf 23374361) (lf 23374361)) (lf 32823869)) (node (node (lf 20079518696452) (lf 11840989452318) (lf 20079518696452) (lf 20079518696452)) (node (lf 25684438174) (lf 31730751500) (lf 25684438174) (lf 25684438174)) (node (lf 30257029793) (lf 16376747580430) (lf 30257029793) (lf 30257029793)) (lf 202021))) (node (node (node (lf 38081159) (lf 207213) (lf 38081159) (lf 38081159)) (node (lf 14641547789) (lf 48788526) (lf 14641547789) (lf 14641547789)) (node (lf 61710027) (lf 15349185540144) (lf 61710027) (lf 61710027)) (node (lf 17073763371208) (lf 12666411184164) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 23798817417) (lf 48842298) (lf 23798817417) (lf 23798817417)) (node (lf 48588437) (lf 26892341306) (lf 48588437) (lf 48588437)) (node (lf 15421268400272) (lf 12665894236168) (lf 15421268400272) (lf 15421268400272)) (node (lf 66448115) (lf 8317829114798128) (lf 66448115) (lf 66448115))) (node (node (lf 42284693) (lf 8879675265810448) (lf 42284693) (lf 42284693)) (node (lf 25684698795) (lf 17070917480532) (lf 25684698795) (lf 25684698795)) (node (lf 65385113) (lf 13078996995084) (lf 65385113) (lf 65385113)) (lf 33356385)) (node (node (lf 60649127) (lf 25005945886) (lf 60649127) (lf 60649127)) (node (lf 25952608929) (lf 15352397864974) (lf 25952608929) (lf 25952608929)) (node (lf 120549) (lf 8386544028643342) (lf 120549) (lf 120549)) (lf 203057)))) (node (node (node (node (lf 75399) (lf 202053) (lf 75399) (lf 75399)) (node (lf 61174449) (lf 8881876168130590) (lf 61174449) (lf 61174449)) (node (lf 28642218693) (lf 15347303339044) (lf 28642218693) (lf 28642218693)) (node (lf 28625477) (lf 22322116646) (lf 28625477) (lf 28625477))) (node (node (lf 10346570253) (lf 217471) (lf 10346570253) (lf 10346570253)) (node (lf 14914708015) (lf 17070915889198) (lf 14914708015) (lf 14914708015)) (node (lf 16247379040970) (lf 15349992946744) (lf 16247379040970) (lf 16247379040970)) (node (lf 12814616116631596) (lf 15965226039334) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 8139287) (lf 15421668114516) (lf 8139287) (lf 8139287)) (node (lf 33201943223) (lf 8739768852584512) (lf 33201943223) (lf 33201943223)) (node (lf 8600134121530516) (lf 14311925774344) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 31780457) (lf 16245742149692) (lf 31780457) (lf 31780457))) (node (node (lf 7824008820896910) (lf 8878989144779800) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8740697655) (lf 29966235656) (lf 8740697655) (lf 8740697655)) (node (lf 104091) (lf 16241447165964) (lf 104091) (lf 104091)) (lf 201993))) (node (node (node (lf 18106885) (lf 212309) (lf 18106885) (lf 18106885)) (node (lf 5372024291182003210) (lf 25009615916) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14114132549) (lf 29974100006) (lf 14114132549) (lf 14114132549)) (node (lf 29151847) (lf 24738035768) (lf 29151847) (lf 29151847))) (node (node (lf 27824823947) (lf 39880216) (lf 27824823947) (lf 27824823947)) (node (lf 6589012497) (lf 25817546806) (lf 6589012497) (lf 6589012497)) (node (lf 8389164252632206) (lf 16247776925758) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17074804271) (lf 6697285597029418) (lf 17074804271) (lf 17074804271))) (node (node (lf 9855475836790792) (lf 83582) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 21456597838872) (lf 17343111034944) (lf 21456597838872) (lf 21456597838872)) (node (lf 108183) (lf 14312731057164) (lf 108183) (lf 108183)) (lf 33356411)) (node (node (lf 18979) (lf 8881875362824216) (lf 18979) (lf 18979)) (node (lf 8470158879) (lf 29976715276) (lf 8470158879) (lf 8470158879)) (node (lf 66435789) (lf 31972685836) (lf 66435789) (lf 66435789)) (lf 213273))) (node (node (node (lf 43851399) (lf 197987) (lf 43851399) (lf 43851399)) (node (lf 14641550885) (lf 45153324) (lf 14641550885) (lf 14641550885)) (node (lf 31327621769) (lf 14526160865322) (lf 31327621769) (lf 31327621769)) (node (lf 24755145329764) (lf 6274522567693348) (lf 24755145329764) (lf 24755145329764))) (node (node (lf 10884489741) (lf 26221245486) (lf 10884489741) (lf 10884489741)) (node (lf 10770410849977362) (lf 33333768246) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 28105874121) (lf 9776422983688) (lf 28105874121) (lf 28105874121)) (node (lf 64349875) (lf 8601227433662506) (lf 64349875) (lf 64349875))) (node (node (lf 7612490269927560) (lf 11839110404112) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 50688665) (lf 28508203086) (lf 50688665) (lf 50688665)) (node (lf 31765065) (lf 12116652214284) (lf 31765065) (lf 31765065)) (lf 34021432029)) (node (node (lf 60119717) (lf 15414394379294) (lf 60119717) (lf 60119717)) (node (lf 17071677) (lf 32807643148) (lf 17071677) (lf 17071677)) (node (lf 15491736383648) (lf 11426507803662) (lf 15491736383648) (lf 15491736383648)) (lf 197927))) (node (node (node (lf 40178309) (lf 205711) (lf 40178309) (lf 40178309)) (node (lf 31855040165) (lf 13769684058158) (lf 31855040165) (lf 31855040165)) (node (lf 14651005509) (lf 29976721456) (lf 14651005509) (lf 14651005509)) (node (lf 29152843) (lf 15964957603876) (lf 29152843) (lf 29152843))) (node (node (lf 14317311564936) (lf 14182435036224) (lf 14317311564936) (lf 14317311564936)) (node (lf 64317077) (lf 27697650746) (lf 64317077) (lf 64317077)) (node (lf 43603) (lf 11288263542792) (lf 43603) (lf 43603)) (node (lf 65399525) (lf 13081412925496) (lf 65399525) (lf 65399525))) (node (node (lf 29569922196) (lf 27686640656) (lf 29569922196) (lf 29569922196)) (node (lf 33738815147) (lf 58784864) (lf 33738815147) (lf 33738815147)) (node (lf 38427) (lf 12667215434764) (lf 38427) (lf 38427)) (lf 33342017)) (node (node (lf 48582309) (lf 8738939655454750) (lf 48582309) (lf 48582309)) (node (lf 25953919136) (lf 16385203297294) (lf 25953919136) (lf 25953919136)) (node (lf 120551) (lf 15962004813838) (lf 120551) (lf 120551)) (lf 205107))))) (node (node (node (node (node (lf 5637) (lf 205113) (lf 5637) (lf 5637)) (node (lf 61170343) (lf 27421874206) (lf 61170343) (lf 61170343)) (node (lf 101059) (lf 28364587050) (lf 101059) (lf 101059)) (node (lf 120515) (lf 8390117441460238) (lf 120515) (lf 120515))) (node (node (lf 7047339141565572) (lf 200053) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 31721609898) (lf 17343110479918) (lf 31721609898) (lf 31721609898)) (node (lf 5984022775292528652) (lf 15972895346736) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62248619) (lf 8317827504185380) (lf 62248619) (lf 62248619))) (node (node (lf 7400970914441363) (lf 17068653080640) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 24742807700) (lf 8881879926227002) (lf 24742807700) (lf 24742807700)) (node (lf 124627) (lf 6696731277808648) (lf 124627) (lf 124627)) (node (lf 8883537143515348) (lf 8317005554812984) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 10069194215795726) (lf 33323806736) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 17205419660442) (lf 65076344) (lf 17205419660442) (lf 17205419660442)) (node (lf 113355) (lf 15965762901004) (lf 113355) (lf 113355)) (lf 197891))) (node (node (node (lf 99987) (lf 213321) (lf 99987) (lf 99987)) (node (lf 15966584522888) (lf 8883525435584542) (lf 15966584522888) (lf 15966584522888)) (node (lf 8036632260609156) (lf 29973575716) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62247653) (lf 22858987562) (lf 62247653) (lf 62247653))) (node (node (lf 9434640309031940) (lf 13425300239376) (lf 9434640309031940) (lf 9434640309031940)) (node (lf 8468059663) (lf 65073198) (lf 8468059663) (lf 8468059663)) (node (lf 6020685853485732934) (lf 28369779772) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34019330765) (lf 6274935689863210) (lf 34019330765) (lf 34019330765))) (node (node (lf 14433815) (lf 58769443) (lf 14433815) (lf 14433815)) (node (lf 8668436978558118) (lf 8881056097806400) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 42519) (lf 7331836686534664) (lf 42519) (lf 42519)) (node (lf 33485089513) (lf 16386939738172) (lf 33485089513) (lf 33485089513))) (node (node (lf 25946308241) (lf 8738938850148376) (lf 25946308241) (lf 25946308241)) (node (lf 8740695583) (lf 29967784972) (lf 8740695583) (lf 8740695583)) (node (lf 32817757) (lf 24711819276) (lf 32817757) (lf 32817757)) (lf 206093))) (node (node (node (lf 51718789) (lf 217431) (lf 51718789) (lf 51718789)) (node (lf 16105367230114) (lf 27693980716) (lf 16105367230114) (lf 16105367230114)) (node (lf 5911824443228325896) (lf 16385209588774) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62771943) (lf 26348652604) (lf 62771943) (lf 62771943))) (node (node (lf 14177456430726) (lf 13425303909406) (lf 14177456430726) (lf 14177456430726)) (node (lf 20897309677584) (lf 13768356040758) (lf 20897309677584) (lf 20897309677584)) (node (lf 13040393805) (lf 16795923703876) (lf 13040393805) (lf 13040393805)) (node (lf 12885122300288046) (lf 8597654020845610) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 9857679021582344) (lf 33874050172) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 65368759) (lf 33875359816) (lf 65368759) (lf 65368759)) (node (lf 102039) (lf 12664262633484) (lf 102039) (lf 102039)) (lf 66451131)) (node (node (lf 85667) (lf 17337742325784) (lf 85667) (lf 85667)) (node (lf 25954186911) (lf 28369779724) (lf 25954186911) (lf 25954186911)) (node (lf 65119) (lf 16245742149644) (lf 65119) (lf 65119)) (lf 213279))) (node (node (node (lf 9802355205) (lf 201065) (lf 9802355205) (lf 9802355205)) (node (lf 6588484109) (lf 13218583964718) (lf 6588484109) (lf 6588484109)) (node (lf 8177645701663880) (lf 16246161070122) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 33481412297) (lf 8174478674646052) (lf 33481412297) (lf 33481412297))) (node (node (lf 9575653213214728) (lf 51182638) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 48064147) (lf 17341768857654) (lf 48064147) (lf 48064147)) (node (lf 30253883025) (lf 14311925749768) (lf 30253883025) (lf 30253883025)) (node (lf 16808995413) (lf 13080339183664) (lf 16808995413) (lf 16808995413))) (node (node (lf 79507) (lf 19360406544) (lf 79507) (lf 79507)) (node (lf 8471737907) (lf 17070112174158) (lf 8471737907) (lf 8471737907)) (node (lf 65385173) (lf 15964957591564) (lf 65385173) (lf 65385173)) (lf 17419646130396)) (node (node (lf 85543) (lf 6556821374921758) (lf 85543) (lf 85543)) (node (lf 17070649) (lf 15347297571854) (lf 17070649) (lf 17070649)) (node (lf 58981) (lf 6486038165872654) (lf 58981) (lf 58981)) (lf 208167)))) (node (node (node (node (lf 9739) (lf 199997) (lf 9739) (lf 9739)) (node (lf 48587429) (lf 8739901728136222) (lf 48587429) (lf 48587429)) (node (lf 11428729413) (lf 29980442686) (lf 11428729413) (lf 11428729413)) (node (lf 100003) (lf 12114507882516) (lf 100003) (lf 100003))) (node (node (lf 11279883) (lf 215971) (lf 11279883) (lf 11279883)) (node (lf 8468586027) (lf 27413485614) (lf 8468586027) (lf 8468586027)) (node (lf 31863445189) (lf 28366633010) (lf 31863445189) (lf 31863445189)) (node (lf 65918635) (lf 6696735304340518) (lf 65918635) (lf 65918635))) (node (node (lf 76435) (lf 52528712) (lf 76435) (lf 76435)) (node (lf 93751) (lf 48823354) (lf 93751) (lf 93751)) (node (lf 15725791765) (lf 12250336224264) (lf 15725791765) (lf 15725791765)) (node (lf 33353271) (lf 16243326221372) (lf 33353271) (lf 33353271))) (node (node (lf 5155429569463331854) (lf 7469964983286808) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 16794286637) (lf 29966211080) (lf 16794286637) (lf 16794286637)) (node (lf 114379) (lf 12255702310924) (lf 114379) (lf 114379)) (lf 203659))) (node (node (node (lf 9703941) (lf 212301) (lf 9703941) (lf 9703941)) (node (lf 87595) (lf 13217241783340) (lf 87595) (lf 87595)) (node (lf 5876288089845695494) (lf 16247770109988) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 64346853) (lf 16240655521834) (lf 64346853) (lf 64346853))) (node (node (lf 4165213703) (lf 15419373043728) (lf 4165213703) (lf 4165213703)) (node (lf 14914706983) (lf 33319088174) (lf 14914706983) (lf 14914706983)) (node (lf 6020685853350202382) (lf 31193878588) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17349179197644) (lf 6908254392180778) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 48049811) (lf 17072546181216) (lf 48049811) (lf 48049811)) (node (lf 94777) (lf 8881880731533376) (lf 94777) (lf 94777)) (node (lf 111315) (lf 8388192490790920) (lf 111315) (lf 111315)) (lf 17144231350488)) (node (node (lf 59064985) (lf 27420301336) (lf 59064985) (lf 59064985)) (node (lf 17062723103) (lf 28362950668) (lf 17062723103) (lf 17062723103)) (node (lf 59095765) (lf 16379960389644) (lf 59095765) (lf 59095765)) (lf 216337))) (node (node (node (lf 10228231) (lf 207763) (lf 10228231) (lf 10228231)) (node (lf 88621) (lf 28499290156) (lf 88621) (lf 88621)) (node (lf 29180138181) (lf 14523744937002) (lf 29180138181) (lf 29180138181)) (node (lf 64872167) (lf 31985818684) (lf 64872167) (lf 64872167))) (node (node (lf 6581132813) (lf 51199006) (lf 6581132813) (lf 6581132813)) (node (lf 50684589) (lf 27696602166) (lf 50684589) (lf 50684589)) (node (lf 13040393745) (lf 16248993536104) (lf 13040393745) (lf 13040393745)) (node (lf 62772430) (lf 15965762910250) (lf 62772430) (lf 62772430))) (node (node (lf 21649238665) (lf 21244165136) (lf 21649238665) (lf 21649238665)) (node (lf 65368759) (lf 27702369356) (lf 65368759) (lf 65368759)) (node (lf 25473621) (lf 22053668876) (lf 25473621) (lf 25473621)) (lf 129661)) (node (node (lf 20072002503684) (lf 23126890526) (lf 20072002503684) (lf 20072002503684)) (node (lf 13219823971486) (lf 28374507532) (lf 13219823971486) (lf 13219823971486)) (node (lf 114335) (lf 12665895809038) (lf 114335) (lf 114335)) (lf 220447))) (node (node (node (lf 9293625257364484) (lf 209257) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 14642600461) (lf 24460684334) (lf 14642600461) (lf 14642600461)) (node (lf 5948486421909898250) (lf 14523746509872) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 65393381) (lf 8174890991509540) (lf 65393381) (lf 65393381))) (node (node (lf 23798817423) (lf 24470420534) (lf 23798817423) (lf 23798817423)) (node (lf 32664022707) (lf 25818595386) (lf 32664022707) (lf 32664022707)) (node (lf 30253879953) (lf 7328125834763272) (lf 30253879953) (lf 30253879953)) (node (lf 33484564181) (lf 16241447172144) (lf 33484564181) (lf 33484564181))) (node (node (lf 49102491) (lf 25002275856) (lf 49102491) (lf 49102491)) (node (lf 8471209515) (lf 33341632596) (lf 8471209515) (lf 8471209515)) (node (lf 59093657) (lf 11704602217484) (lf 59093657) (lf 59093657)) (lf 33349183)) (node (node (lf 10351222038742022) (lf 12528184224798) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 25954185905) (lf 28357195790) (lf 25954185905) (lf 25954185905)) (node (lf 58947) (lf 8386131711779854) (lf 58947) (lf 58947)) (lf 216367)))) (node (node (node (node (lf 83589) (lf 211265) (lf 83589) (lf 83589)) (node (lf 61174437) (lf 8881051534403614) (lf 61174437) (lf 61174437)) (node (lf 5840188786643076100) (lf 31733923948) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 27576901) (lf 22053681188) (lf 27576901) (lf 27576901))) (node (node (lf 44906123) (lf 210303) (lf 44906123) (lf 44906123)) (node (lf 6589009423) (lf 17344989535278) (lf 6589009423) (lf 6589009423)) (node (lf 8318658068976836) (lf 16795918985266) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16805829165) (lf 13078997006374) (lf 16805829165) (lf 16805829165))) (node (node (lf 76421) (lf 27431599180) (lf 76421) (lf 76421)) (node (lf 5588619561984091158) (lf 8880231464079424) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 32939281045) (lf 8597649457442824) (lf 32939281045) (lf 32939281045)) (node (lf 64874167) (lf 16244131530812) (lf 64874167) (lf 64874167))) (node (node (lf 25677344399) (lf 23125317656) (lf 25677344399) (lf 25677344399)) (node (lf 21732013667372) (lf 14522662278152) (lf 21732013667372) (lf 21732013667372)) (node (lf 128723) (lf 13492657610764) (lf 128723) (lf 128723)) (lf 222127))) (node (node (node (lf 18094597) (lf 216399) (lf 18094597) (lf 18094597)) (node (lf 5372024291182269986) (lf 23118502956) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 60661447) (lf 15347303863334) (lf 60661447) (lf 60661447)) (node (lf 64342693) (lf 16241460828208) (lf 64342693) (lf 64342693))) (node (node (lf 10615529999) (lf 26210270224) (lf 10615529999) (lf 10615529999)) (node (lf 5444222897855681550) (lf 8738530559816758) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 32132402831) (lf 32804497468) (lf 32132402831) (lf 32132402831)) (node (lf 8882779749193900) (lf 8385998030921770) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 6414433838244998) (lf 65111672) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 16257413657) (lf 50396224) (lf 16257413657) (lf 16257413657)) (node (lf 111255) (lf 11701380979724) (lf 111255) (lf 111255)) (lf 17144228196536)) (node (node (lf 30249665177) (lf 8740313239693336) (lf 30249665177) (lf 30249665177)) (node (lf 8471207455) (lf 28364526604) (lf 8471207455) (lf 8471207455)) (node (lf 58043085) (lf 27938289676) (lf 58043085) (lf 58043085)) (lf 199957))) (node (node (node (lf 43848327) (lf 217441) (lf 43848327) (lf 43848327)) (node (lf 14642600491) (lf 15416281317420) (lf 14642600491) (lf 14642600491)) (node (lf 29178038921) (lf 29975148586) (lf 29178038921) (lf 29178038921)) (node (lf 60657319) (lf 16798732839016) (lf 60657319) (lf 60657319))) (node (node (lf 10884489743) (lf 45172268) (lf 10884489743) (lf 10884489743)) (node (lf 25816291472) (lf 8741141899952182) (lf 25816291472) (lf 25816291472)) (node (lf 13040390673) (lf 16386969361516) (lf 13040390673) (lf 13040390673)) (node (lf 30729779) (lf 6909216464862250) (lf 30729779) (lf 30729779))) (node (node (lf 6484940155332744) (lf 11839089432592) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 65372857) (lf 33876408396) (lf 65372857) (lf 65372857)) (node (lf 25473609) (lf 26348652556) (lf 25473609) (lf 25473609)) (lf 32815677)) (node (node (lf 10280714512909316) (lf 12528165346334) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 98881) (lf 31733897228) (lf 98881) (lf 98881)) (node (lf 30255981217) (lf 5992632319232014) (lf 30255981217) (lf 30255981217)) (lf 204069))) (node (node (node (lf 40178311) (lf 209261) (lf 40178311) (lf 40178311)) (node (lf 14645746189) (lf 17067426214958) (lf 14645746189) (lf 14645746189)) (node (lf 54367883) (lf 23644108848) (lf 54367883) (lf 54367883)) (node (lf 120427) (lf 13078728570916) (lf 120427) (lf 120427))) (node (node (lf 28093784713) (lf 51213370) (lf 28093784713) (lf 28093784713)) (node (lf 64320179) (lf 8880230658773050) (lf 64320179) (lf 64320179)) (node (lf 15421268398224) (lf 21510518792) (lf 15421268398224) (lf 15421268398224)) (node (lf 34022484709) (lf 8390122004863024) (lf 34022484709) (lf 34022484709))) (node (node (lf 58016405) (lf 13213499949072) (lf 58016405) (lf 58016405)) (node (lf 25684698779) (lf 17345795389524) (lf 25684698779) (lf 25684698779)) (node (lf 47691) (lf 16377544461324) (lf 47691) (lf 47691)) (lf 33356353)) (node (node (lf 31052353159) (lf 12803062133790) (lf 31052353159) (lf 31052353159)) (node (lf 13288408703136) (lf 15972886433806) (lf 13288408703136) (lf 13288408703136)) (node (lf 124645) (lf 13075775780878) (lf 124645) (lf 124645)) (lf 197939)))) (node (node (node (node (lf 99975) (lf 204101) (lf 99975) (lf 99975)) (node (lf 61170313) (lf 15414402269214) (lf 61170313) (lf 61170313)) (node (lf 30791799493) (lf 14523474927652) (lf 30791799493) (lf 30791799493)) (node (lf 28625445) (lf 16377557605414) (lf 28625445) (lf 28625445))) (node (node (lf 9432437527680004) (lf 219519) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 14911036943) (lf 58769454) (lf 14911036943) (lf 14911036943)) (node (lf 16247378252996) (lf 14526164535352) (lf 16247378252996) (lf 16247378252996)) (node (lf 6561611424266754092) (lf 16240104994854) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 6565383) (lf 55658068) (lf 6565383) (lf 6565383)) (node (lf 25683650215) (lf 27699223616) (lf 25683650215) (lf 25683650215)) (node (lf 8600133718083732) (lf 15961199507464) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 31779433) (lf 16383181627452) (lf 31779433) (lf 31779433))) (node (node (lf 42286745) (lf 12527378918424) (lf 42286745) (lf 42286745)) (node (lf 8740697647) (lf 14527762571272) (lf 8740697647) (lf 8740697647)) (node (lf 128667) (lf 16378886643724) (lf 128667) (lf 128667)) (lf 206089))) (node (node (node (lf 39129733) (lf 217429) (lf 39129733) (lf 39129733)) (node (lf 25144153739) (lf 12804941181996) (lf 25144153739) (lf 25144153739)) (node (lf 10890807817) (lf 15349988228134) (lf 10890807817) (lf 10890807817)) (node (lf 31248999) (lf 13493755480120) (lf 31248999) (lf 31248999))) (node (node (lf 10877042234502) (lf 51195928) (lf 10877042234502) (lf 10877042234502)) (node (lf 8737021457) (lf 13218600222774) (lf 8737021457) (lf 8737021457)) (node (lf 8389164252630158) (lf 16385215880254) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17074802223) (lf 8315766725174314) (lf 17074802223) (lf 17074802223))) (node (node (lf 9857674860046344) (lf 99966) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 21456599675416) (lf 27432884296) (lf 21456599675416) (lf 21456599675416)) (node (lf 114375) (lf 16236883745804) (lf 114375) (lf 114375)) (lf 32831035)) (node (node (lf 20003) (lf 33325903896) (lf 20003) (lf 20003)) (node (lf 17062194735) (lf 28366627852) (lf 17062194735) (lf 17062194735)) (node (lf 113357) (lf 32779565068) (lf 113357) (lf 113357)) (lf 214297))) (node (node (node (lf 52240007) (lf 202083) (lf 52240007) (lf 52240007)) (node (lf 8199099917) (lf 8883527314632748) (lf 8199099917) (lf 8199099917)) (node (lf 8177645701663940) (lf 14527771484202) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 24753131276360) (lf 6485628801799204) (lf 24753131276360) (lf 24753131276360))) (node (node (lf 10884489737) (lf 26222821422) (lf 10884489737) (lf 10884489737)) (node (lf 10774259678340642) (lf 33870641206) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 30253883085) (lf 11700575672328) (lf 30253883085) (lf 30253883085)) (node (lf 64874163) (lf 12255704933424) (lf 64874163) (lf 64874163))) (node (node (lf 79387) (lf 12526286298128) (lf 79387) (lf 79387)) (node (lf 65372857) (lf 30118821966) (lf 65372857) (lf 65372857)) (node (lf 23368217) (lf 12666410125324) (lf 23368217) (lf 23368217)) (lf 17419646130396)) (node (node (lf 84613) (lf 41442334) (lf 84613) (lf 84613)) (node (lf 8740696625) (lf 29972569102) (lf 8740696625) (lf 8740696625)) (node (lf 15491736379552) (lf 8314938333350926) (lf 15491736379552) (lf 15491736379552)) (lf 200999))) (node (node (node (lf 27017941637) (lf 209263) (lf 27017941637) (lf 27017941637)) (node (lf 31856089765) (lf 14182002491438) (lf 31856089765) (lf 31856089765)) (node (lf 10891856397) (lf 14525357128752) (lf 10891856397) (lf 10891856397)) (node (lf 29152811) (lf 16239836559396) (lf 29152811) (lf 29152811))) (node (node (lf 13380115) (lf 14594751899712) (lf 13380115) (lf 13380115)) (node (lf 48581269) (lf 28502960186) (lf 48581269) (lf 48581269)) (node (lf 58963) (lf 11425702497288) (lf 58963) (lf 58963)) (node (lf 65399509) (lf 13493731358776) (lf 65399509) (lf 65399509))) (node (node (lf 57753754) (lf 8739899849088016) (lf 57753754) (lf 57753754)) (node (lf 33737762475) (lf 8883534293954656) (lf 33737762475) (lf 33737762475)) (node (lf 63003) (lf 22832763916) (lf 63003) (lf 63003)) (lf 32830049)) (node (node (lf 43862665) (lf 8879677144858654) (lf 43862665) (lf 43862665)) (node (lf 25952346272) (lf 16795909548046) (lf 25952346272) (lf 25952346272)) (node (lf 124647) (lf 16236883769358) (lf 124647) (lf 124647)) (lf 208179))))) (node (node (node (node (node (lf 5639) (lf 208185) (lf 5639) (lf 5639)) (node (lf 48582281) (lf 14040012724254) (lf 48582281) (lf 48582281)) (node (lf 102083) (lf 29975199786) (lf 102083) (lf 102083)) (node (lf 120483) (lf 11703824700436) (lf 120483) (lf 120483))) (node (node (lf 71179) (lf 202101) (lf 71179) (lf 71179)) (node (lf 31720821924) (lf 25802866734) (lf 31720821924) (lf 31720821924)) (node (lf 5984585725245949964) (lf 16246162642992) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 65920747) (lf 8319476771639332) (lf 65920747) (lf 65920747))) (node (node (lf 76309) (lf 17343530989632) (lf 76309) (lf 76309)) (node (lf 32797451428) (lf 15418160365626) (lf 32797451428) (lf 32797451428)) (node (lf 108179) (lf 7330049980126216) (lf 108179) (lf 108179)) (node (lf 126583) (lf 8601229312710712) (lf 126583) (lf 126583))) (node (node (lf 10069198377858070) (lf 33860679696) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 17205014647962) (lf 66124924) (lf 17205014647962) (lf 17205014647962)) (node (lf 128733) (lf 16240641856524) (lf 128733) (lf 128733)) (lf 199555))) (node (node (node (lf 6836920372497540) (lf 214345) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 15967658264712) (lf 17063669723166) (lf 15967658264712) (lf 15967658264712)) (node (lf 8036632797480068) (lf 15349987703844) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64344805) (lf 13079559568426) (lf 64344805) (lf 64344805))) (node (node (lf 9434640309819908) (lf 13426105548816) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 14914706987) (lf 66123822) (lf 14914706987) (lf 14914706987)) (node (lf 6020121941324106766) (lf 29980392508) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34019330733) (lf 6486041923969066) (lf 34019330733) (lf 34019330733))) (node (node (lf 41759383) (lf 58803808) (lf 41759383) (lf 41759383)) (node (lf 8668436978558102) (lf 14594331945024) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 36375) (lf 8176261622958088) (lf 36375) (lf 36375)) (node (lf 33484559065) (lf 16799258171452) (lf 33484559065) (lf 33484559065))) (node (node (lf 30241275537) (lf 8879676339552280) (lf 30241275537) (lf 30241275537)) (node (lf 17062723127) (lf 29969360908) (lf 17062723127) (lf 17062723127)) (node (lf 24422989) (lf 13081412923404) (lf 24422989) (lf 24422989)) (lf 208141))) (node (node (node (lf 51726981) (lf 221527) (lf 51726981) (lf 51726981)) (node (lf 16103487915146) (lf 8739903607184428) (lf 16103487915146) (lf 16103487915146)) (node (lf 5912387943877872648) (lf 16795915839526) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 64869095) (lf 27959271484) (lf 64869095) (lf 64869095))) (node (node (lf 14177456166022) (lf 13426109218846) (lf 14177456166022) (lf 14177456166022)) (node (lf 10700453750265872) (lf 27428165686) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 10892384785) (lf 16246171031632) (lf 10892384785) (lf 10892384785)) (node (lf 32139496654) (lf 13079533877290) (lf 32139496654) (lf 32139496654))) (node (node (lf 21649239701) (lf 20438855696) (lf 21649239701) (lf 21649239701)) (node (lf 50688695) (lf 52493384) (lf 50688695) (lf 50688695)) (node (lf 126615) (lf 19879962636) (lf 126615) (lf 126615)) (lf 65922747)) (node (node (lf 87715) (lf 11840968480798) (lf 87715) (lf 87715)) (node (lf 25954184863) (lf 29980392460) (lf 25954184863) (lf 25954184863)) (node (lf 48671) (lf 16248963387404) (lf 48671) (lf 48671)) (lf 215327))) (node (node (node (lf 9804456457) (lf 202089) (lf 9804456457) (lf 9804456457)) (node (lf 14642600485) (lf 47737902) (lf 14642600485) (lf 14642600485)) (node (lf 8177645701662856) (lf 16383600024618) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65393383) (lf 8315216164049956) (lf 65393383) (lf 65393383))) (node (node (lf 21647138441) (lf 15419383005238) (lf 21647138441) (lf 21647138441)) (node (lf 63794867) (lf 7050093540704314) (lf 63794867) (lf 63794867)) (node (lf 30253882057) (lf 16373517916168) (lf 30253882057) (lf 30253882057)) (node (lf 13097123769017444) (lf 13492657616944) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 79499) (lf 24465402896) (lf 79499) (lf 79499)) (node (lf 8471737899) (lf 30120394836) (lf 8471737899) (lf 8471737899)) (node (lf 56994457) (lf 16239836547084) (lf 56994457) (lf 56994457)) (lf 34021169372)) (node (node (lf 10347922430116870) (lf 6767927609027614) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 17070641) (lf 15348102881294) (lf 17070641) (lf 17070641)) (node (lf 54887) (lf 12113702576142) (lf 54887) (lf 54887)) (lf 197931)))) (node (node (node (node (lf 4650039322884967428) (lf 203069) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 46484105) (lf 8880639217540126) (lf 46484105) (lf 46484105)) (node (lf 13578310213) (lf 28371402820) (lf 13578310213) (lf 13578310213)) (node (lf 8530729332999330) (lf 8316176089247764) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 40705675) (lf 199555) (lf 40705675) (lf 40705675)) (node (lf 6589011471) (lf 15420836846638) (lf 6589011471) (lf 6589011471)) (node (lf 31864494789) (lf 29977245746) (lf 31864494789) (lf 31864494789)) (node (lf 61707947) (lf 12116923801638) (lf 61707947) (lf 61707947))) (node (node (lf 55913107) (lf 53577292) (lf 55913107) (lf 55913107)) (node (lf 7664854567) (lf 17067427819578) (lf 7664854567) (lf 7664854567)) (node (lf 6128983214411523140) (lf 7330599735944200) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 65400563) (lf 16380765699132) (lf 65400563) (lf 65400563))) (node (node (lf 21650814607) (lf 21246262296) (lf 21650814607) (lf 21650814607)) (node (lf 21723960603692) (lf 15343537888264) (lf 21723960603692) (lf 21723960603692)) (node (lf 128735) (lf 12668020744204) (lf 128735) (lf 128735)) (lf 205711))) (node (node (node (lf 18092549) (lf 216397) (lf 18092549) (lf 18092549)) (node (lf 7931189803) (lf 45112364) (lf 7931189803) (lf 7931189803)) (node (lf 54366919) (lf 16385209064484) (lf 54366919) (lf 54366919)) (node (lf 62245573) (lf 16378094476330) (lf 62245573) (lf 62245573))) (node (node (lf 6312697351) (lf 42803216) (lf 6312697351) (lf 6312697351)) (node (lf 14910508559) (lf 33855961134) (lf 14910508559) (lf 14910508559)) (node (lf 28105873039) (lf 31730751548) (lf 28105873039) (lf 28105873039)) (node (lf 17349179197612) (lf 7330466860392490) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 41758343) (lf 17347424090208) (lf 41758343) (lf 41758343)) (node (lf 8739122713) (lf 15418965672000) (lf 8739122713) (lf 8739122713)) (node (lf 114393) (lf 8599298724896776) (lf 114393) (lf 114393)) (lf 17144231350456)) (node (node (lf 50676369) (lf 27688737816) (lf 50676369) (lf 50676369)) (node (lf 8471211567) (lf 29973563404) (lf 8471211567) (lf 8471211567)) (node (lf 59095757) (lf 16792278822924) (lf 59095757) (lf 59095757)) (lf 220433))) (node (node (node (lf 10231303) (lf 211297) (lf 10231303) (lf 10231303)) (node (lf 6588487205) (lf 30109909036) (lf 6588487205) (lf 6588487205)) (node (lf 31327621829) (lf 14524550246442) (lf 31327621829) (lf 31327621829)) (node (lf 62770887) (lf 32791128124) (lf 62770887) (lf 62770887))) (node (node (lf 10876100109) (lf 17343522076702) (lf 10876100109) (lf 10876100109)) (node (lf 46488209) (lf 14180672904246) (lf 46488209) (lf 46488209)) (node (lf 13040392777) (lf 16386432490600) (lf 13040392777) (lf 13040392777)) (node (lf 62770382) (lf 16240641865770) (lf 62770382) (lf 62770382))) (node (node (lf 24872563349) (lf 8736601314180112) (lf 24872563349) (lf 24872563349)) (node (lf 33468804761) (lf 28507678796) (lf 33468804761) (lf 33468804761)) (node (lf 23374409) (lf 22858978316) (lf 23374409) (lf 23374409)) (lf 32828013)) (node (node (lf 20079520533026) (lf 8737565265909790) (lf 20079520533026) (lf 20079520533026)) (node (lf 25819968670) (lf 31193878540) (lf 25819968670) (lf 25819968670)) (node (lf 115297) (lf 21512091662) (lf 115297) (lf 115297)) (lf 198949))) (node (node (node (lf 9293625259201030) (lf 199021) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 8199096845) (lf 13219120837678) (lf 8199096845) (lf 8199096845)) (node (lf 54368971) (lf 15348380230704) (lf 54368971) (lf 54368971)) (node (lf 61197001) (lf 8315628480913444) (lf 61197001) (lf 61197001))) (node (node (lf 28093784719) (lf 26220231734) (lf 28093784719) (lf 28093784719)) (node (lf 8527424342803602) (lf 8738943413551162) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15421268400328) (lf 7328538151626760) (lf 15421268400328) (lf 15421268400328)) (node (lf 65399539) (lf 16378886649904) (lf 65399539) (lf 65399539))) (node (node (lf 49100435) (lf 25807585296) (lf 49100435) (lf 49100435)) (node (lf 5660817894048289818) (lf 33878505556) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 65385161) (lf 12116920650764) (lf 65385161) (lf 65385161)) (lf 6885977045520137278)) (node (node (lf 5299825684776764422) (lf 6768202486936606) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 25954185889) (lf 29967808526) (lf 25954185889) (lf 25954185889)) (node (lf 6381115388755739682) (lf 12663458394126) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 198961)))) (node (node (node (node (lf 99973) (lf 222127) (lf 99973) (lf 99973)) (node (lf 61164169) (lf 30106239006) (lf 61164169) (lf 61164169)) (node (lf 5840189336398889988) (lf 32002359406) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 27576869) (lf 16239850215460) (lf 27576869) (lf 27576869))) (node (node (lf 53302923) (lf 211867) (lf 53302923) (lf 53302923)) (node (lf 14911036967) (lf 27681922094) (lf 14911036967) (lf 14911036967)) (node (lf 15146256012484) (lf 28368205880) (lf 15146256012484) (lf 15146256012484)) (node (lf 12815647313021004) (lf 13491315439654) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 109205) (lf 54085198) (lf 109205) (lf 109205)) (node (lf 25684176551) (lf 13769698218048) (lf 25684176551) (lf 25684176551)) (node (lf 8600134121530564) (lf 13074970474504) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 64868023) (lf 16381571008572) (lf 64868023) (lf 64868023))) (node (node (lf 7821947101064334) (lf 39869464) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 21732014455340) (lf 15348101308424) (lf 21732014455340) (lf 21732014455340)) (node (lf 108187) (lf 14317294477324) (lf 108187) (lf 108187)) (lf 198921))) (node (node (node (lf 9710085) (lf 206161) (lf 9710085) (lf 9710085)) (node (lf 5372023466279846922) (lf 24472742956) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 54365831) (lf 15348109172774) (lf 54365831) (lf 54365831)) (node (lf 60132005) (lf 23932729394) (lf 60132005) (lf 60132005))) (node (node (lf 10615537167) (lf 39863832) (lf 10615537167) (lf 10615537167)) (node (lf 90673) (lf 8879268049220662) (lf 90673) (lf 90673)) (node (lf 8389164252632262) (lf 32807643196) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17349177612460) (lf 8597104265027626) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 78361) (lf 66143868) (lf 78361) (lf 78361)) (node (lf 21449081646104) (lf 8883529998987328) (lf 21449081646104) (lf 21449081646104)) (node (lf 108231) (lf 12113699413004) (lf 108231) (lf 108231)) (lf 17143959761080)) (node (node (lf 30249665169) (lf 30104666136) (lf 30249665169) (lf 30249665169)) (node (lf 17062196783) (lf 29975139340) (lf 17062196783) (lf 17062196783)) (node (lf 66435797) (lf 31165806604) (lf 66435797) (lf 66435797)) (lf 202005))) (node (node (node (lf 52236935) (lf 220075) (lf 52236935) (lf 52236935)) (node (lf 8199099941) (lf 33331146796) (lf 8199099941) (lf 8199099941)) (node (lf 31325522569) (lf 14525355555882) (lf 31325522569) (lf 31325522569)) (node (lf 8671741968485542) (lf 11429460593700) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 6581131785) (lf 45123116) (lf 6581131785) (lf 6581131785)) (node (lf 91699) (lf 8881879389356086) (lf 91699) (lf 91699)) (node (lf 11828556983734288) (lf 16799283079276) (lf 11828556983734288) (lf 11828556983734288)) (node (lf 6669628066400871474) (lf 8175853869497386) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 7612490269928596) (lf 6767238535206928) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 127673) (lf 53541964) (lf 127673) (lf 127673)) (node (lf 31769177) (lf 31717382156) (lf 31769177) (lf 31769177)) (lf 16807942717)) (node (node (lf 88741) (lf 12803044301854) (lf 88741) (lf 88741)) (node (lf 8740698681) (lf 32002333708) (lf 8740698681) (lf 8740698681)) (node (lf 15491736383696) (lf 11289068849166) (lf 15491736383696) (lf 15491736383696)) (lf 207141))) (node (node (node (lf 52761223) (lf 197999) (lf 52761223) (lf 52761223)) (node (lf 23801976485) (lf 17342305170478) (lf 23801976485) (lf 23801976485)) (node (lf 8247326714725514) (lf 28366108720) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29153899) (lf 13491047004196) (lf 29153899) (lf 29153899))) (node (node (lf 28097987217) (lf 17343529416762) (lf 28097987217) (lf 28097987217)) (node (lf 47008405) (lf 13768892911674) (lf 47008405) (lf 47008405)) (node (lf 15421267873936) (lf 13490527963144) (lf 15421267873936) (lf 15421267873936)) (node (lf 34022484693) (lf 16241715607602) (lf 34022484693) (lf 34022484693))) (node (node (lf 42022036) (lf 26881331216) (lf 42022036) (lf 42022036)) (node (lf 33738815155) (lf 33344778336) (lf 33738815155) (lf 33738815155)) (node (lf 47643) (lf 12117457523724) (lf 47643) (lf 47643)) (lf 33354337)) (node (node (lf 15829951136902) (lf 7894514719031326) (lf 15829951136902) (lf 15829951136902)) (node (lf 25953923248) (lf 16246153730062) (lf 25953923248) (lf 25953923248)) (node (lf 117443) (lf 13488094214158) (lf 117443) (lf 117443)) (lf 199987)))) (node (node (node (node (lf 75403) (lf 209221) (lf 75403) (lf 75403)) (node (lf 61174409) (lf 33327476766) (lf 61174409) (lf 61174409)) (node (lf 8036632798268098) (lf 15348108648484) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30722629) (lf 12117486886954) (lf 30722629) (lf 30722629))) (node (node (lf 9434636550935556) (lf 221567) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 8468059687) (lf 17072526508078) (lf 8468059687) (lf 8468059687)) (node (lf 16247379040964) (lf 15971286831160) (lf 16247379040964) (lf 16247379040964)) (node (lf 34019333837) (lf 16377544472614) (lf 34019333837) (lf 34019333837))) (node (node (lf 14430743) (lf 55674452) (lf 14430743) (lf 14430743)) (node (lf 25683644055) (lf 8739906291539008) (lf 25683644055) (lf 25683644055)) (node (lf 45639) (lf 16236078462984) (lf 45639) (lf 45639)) (node (lf 31779385) (lf 16248963387452) (lf 31779385) (lf 31779385))) (node (node (lf 42286737) (lf 25004373016) (lf 42286737) (lf 42286737)) (node (lf 8740697631) (lf 15352396292104) (lf 8740697631) (lf 8740697631)) (node (lf 8811378329097370) (lf 16791205077004) (lf 8811378329097370) (lf 8811378329097370)) (lf 198925))) (node (node (node (lf 43324037) (lf 221525) (lf 43324037) (lf 43324037)) (node (lf 31590275755) (lf 25814925356) (lf 31590275755) (lf 31590275755)) (node (lf 14112033289) (lf 14526159816742) (lf 14112033289) (lf 14112033289)) (node (lf 27577927) (lf 15967656661048) (lf 27577927) (lf 27577927))) (node (node (lf 7258857692533894) (lf 17343520503832) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8737020433) (lf 7191380249055286) (lf 8737020433) (lf 8737020433)) (node (lf 8389164117101710) (lf 16797532743742) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17074789935) (lf 12667216490538) (lf 17074789935) (lf 17074789935))) (node (node (lf 9857679021583380) (lf 17350626701347) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 50688695) (lf 27701320776) (lf 50688695) (lf 50688695)) (node (lf 126687) (lf 16374323223564) (lf 126687) (lf 126687)) (lf 33355323)) (node (node (lf 22051) (lf 33862776856) (lf 22051) (lf 22051)) (node (lf 17062194719) (lf 28368203788) (lf 17062194719) (lf 17062194719)) (node (lf 129757) (lf 13494536666124) (lf 129757) (lf 129757)) (lf 217369))) (node (node (node (lf 6977933276680327) (lf 204131) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 14645746219) (lf 17065548771372) (lf 14645746219) (lf 14645746219)) (node (lf 7614145052117128) (lf 15352405205034) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 12674634408839240) (lf 11704338502692) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 9573450028423176) (lf 83502) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 10774259140674578) (lf 47774774) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 28105874065) (lf 12112894105608) (lf 28105874065) (lf 28105874065)) (node (lf 65922739) (lf 8315767530480688) (lf 65922739) (lf 65922739))) (node (node (lf 8140307) (lf 37772304) (lf 8140307) (lf 8140307)) (node (lf 33470902937) (lf 33340059726) (lf 33470902937) (lf 33470902937)) (node (lf 31765017) (lf 22027454476) (lf 31765017) (lf 31765017)) (lf 34022746348)) (node (node (lf 117413) (lf 17063668112414) (lf 117413) (lf 117413)) (node (lf 17071673) (lf 15346492262414) (lf 17071673) (lf 17071673)) (node (lf 15491735330976) (lf 8385307078052878) (lf 15491735330976) (lf 15491735330976)) (lf 202023))) (node (node (node (lf 27017945737) (lf 218023) (lf 27017945737) (lf 27017945737)) (node (lf 23667758244) (lf 15418957791278) (lf 23667758244) (lf 23667758244)) (node (lf 14651005453) (lf 15349990849584) (lf 14651005453) (lf 14651005453)) (node (lf 62773995) (lf 16377276037156) (lf 62773995) (lf 62773995))) (node (node (lf 4938833749578622995) (lf 15419385626688) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 64320165) (lf 8881055292500026) (lf 64320165) (lf 64320165)) (node (lf 42515) (lf 7329775102217224) (lf 42515) (lf 42515)) (node (lf 34021427925) (lf 14318368225336) (lf 34021427925) (lf 34021427925))) (node (node (lf 57750676) (lf 8880637338491920) (lf 57750676) (lf 57750676)) (node (lf 13081846043802) (lf 17072528093280) (lf 13081846043802) (lf 13081846043802)) (node (lf 6237280849675981850) (lf 13079533868044) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 32830017)) (node (node (lf 61165221) (lf 13215378997278) (lf 61165221) (lf 61165221)) (node (lf 35395) (lf 14522665423892) (lf 35395) (lf 35395)) (node (lf 118467) (lf 16374323247118) (lf 118467) (lf 118467)) (lf 214327))))) (node (node (node (node (node (lf 9735) (lf 212283) (lf 9735) (lf 9735)) (node (lf 61174439) (lf 7895476791712798) (lf 61174439) (lf 61174439)) (node (lf 104131) (lf 29978869816) (lf 104131) (lf 104131)) (node (lf 124611) (lf 6204151675507732) (lf 124611) (lf 124611))) (node (node (lf 3938827) (lf 205173) (lf 3938827) (lf 3938827)) (node (lf 31721609892) (lf 52465710) (lf 31721609892) (lf 31721609892)) (node (lf 5984586550283110412) (lf 16385212210224) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62772939) (lf 6204154091426854) (lf 62772939) (lf 62772939))) (node (node (lf 18969802318852) (lf 26222853184) (lf 18969802318852) (lf 18969802318852)) (node (lf 32797451412) (lf 33334816826) (lf 32797451412) (lf 32797451412)) (node (lf 109141) (lf 12112897269768) (lf 109141) (lf 109141)) (node (lf 33354359) (lf 13494536666172) (lf 33354359) (lf 33354359))) (node (node (lf 10069198377858062) (lf 37813264) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 16794286651) (lf 17350627227768) (lf 16794286651) (lf 16794286651)) (node (lf 113307) (lf 16378081334284) (lf 113307) (lf 113307)) (lf 199939))) (node (node (node (lf 3412485) (lf 216393) (lf 3412485) (lf 3412485)) (node (lf 15967660887176) (lf 12530044394540) (lf 15967660887176) (lf 15967660887176)) (node (lf 101959) (lf 15352403632164) (lf 101959) (lf 101959)) (node (lf 61196997) (lf 13491876431914) (lf 61196997) (lf 61196997))) (node (node (lf 73231) (lf 13770105589776) (lf 73231) (lf 73231)) (node (lf 14910510607) (lf 64558) (lf 14910510607) (lf 14910510607)) (node (lf 6020685853485732878) (lf 28371355708) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 31869737645) (lf 12117460672554) (lf 31869737645) (lf 31869737645))) (node (node (lf 48050839) (lf 58769475) (lf 48050839) (lf 48050839)) (node (lf 8668024526163094) (lf 30115151936) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 60951) (lf 8177086256685064) (lf 60951) (lf 60951)) (node (lf 33484559033) (lf 8387375104821310) (lf 33484559033) (lf 33484559033))) (node (node (lf 30249665183) (lf 13214573690904) (lf 30249665183) (lf 30249665183)) (node (lf 8740691487) (lf 55394316) (lf 8740691487) (lf 8740691487)) (node (lf 32815701) (lf 13493731356684) (lf 32815701) (lf 32815701)) (lf 197903))) (node (node (node (lf 69127) (lf 210267) (lf 69127) (lf 69127)) (node (lf 8245948021818506) (lf 8880641096588332) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 5912387943877871624) (lf 14523476500522) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61198023) (lf 31180509244) (lf 61198023) (lf 61198023))) (node (node (lf 74257) (lf 14177439090206) (lf 74257) (lf 74257)) (node (lf 20899323730960) (lf 8880504999811126) (lf 20899323730960) (lf 20899323730960)) (node (lf 13040393801) (lf 16385220598864) (lf 13040393801) (lf 13040393801)) (node (lf 62772454) (lf 13491852310570) (lf 62772454) (lf 62772454))) (node (node (lf 20574972553) (lf 10877016751120) (lf 20574972553) (lf 20574972553)) (node (lf 33470902967) (lf 17069306867784) (lf 33470902967) (lf 33470902967)) (node (lf 8670640303869078) (lf 13076581066764) (lf 8670640303869078) (lf 8670640303869078)) (lf 65918651)) (node (node (lf 91811) (lf 6415396690745374) (lf 91811) (lf 91811)) (node (lf 13219823971486) (lf 28371355660) (lf 13219823971486) (lf 13219823971486)) (node (lf 115423) (lf 16799258171404) (lf 115423) (lf 115423)) (lf 217375))) (node (node (node (lf 9290325648739332) (lf 204137) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 8200149517) (lf 17066889341998) (lf 8200149517) (lf 8200149517)) (node (lf 104011) (lf 16385210637354) (lf 104011) (lf 104011)) (node (lf 61198025) (lf 8385584908751908) (lf 61198025) (lf 61198025))) (node (node (lf 23794622089) (lf 47793718) (lf 23794622089) (lf 23794622089)) (node (lf 49112723) (lf 7190831030108218) (lf 49112723) (lf 49112723)) (node (lf 28105347729) (lf 6202225919532040) (lf 28105347729) (lf 28105347729)) (node (lf 13097123769010260) (lf 14317294483504) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 95899) (lf 12526305176592) (lf 95899) (lf 95899)) (node (lf 8202774059) (lf 8741145926484052) (lf 8202774059) (lf 8202774059)) (node (lf 59093705) (lf 16377276024844) (lf 59093705) (lf 59093705)) (lf 33355375)) (node (node (lf 10351222040579618) (lf 24469072926) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 17068593) (lf 15348371317774) (lf 17068593) (lf 17068593)) (node (lf 58983) (lf 7330463102296078) (lf 58983) (lf 58983)) (lf 199979)))) (node (node (node (node (lf 69253) (lf 205117) (lf 69253) (lf 69253)) (node (lf 61170341) (lf 14177451678750) (lf 61170341) (lf 61170341)) (node (lf 11427678725) (lf 28374548560) (lf 11427678725) (lf 11427678725)) (node (lf 28627557) (lf 16237689075732) (lf 28627557) (lf 28627557))) (node (node (lf 44899979) (lf 201607) (lf 44899979) (lf 44899979)) (node (lf 14911036971) (lf 54041646) (lf 14911036971) (lf 14911036971)) (node (lf 31867642573) (lf 14526162962482) (lf 31867642573) (lf 31867642573)) (node (lf 8812479994762410) (lf 8315628749348902) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 78485) (lf 17069861826636) (lf 78485) (lf 78485)) (node (lf 8470687271) (lf 26893914176) (lf 8470687271) (lf 8470687271)) (node (lf 6128138514200037396) (lf 12662653087752) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65400551) (lf 14319978842172) (lf 65400551) (lf 65400551))) (node (node (lf 25677872783) (lf 7470927055968280) (lf 25677872783) (lf 25677872783)) (node (lf 11126791401141292) (lf 28361953288) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 114331) (lf 23638073356) (lf 114331) (lf 114331)) (lf 208131))) (node (node (node (lf 5511685) (lf 210255) (lf 5511685) (lf 5511685)) (node (lf 14376787499) (lf 17065547160620) (lf 14376787499) (lf 14376787499)) (node (lf 60658375) (lf 16797525927972) (lf 60658375) (lf 60658375)) (node (lf 62245541) (lf 16790411339818) (lf 62245541) (lf 62245541))) (node (node (lf 6316368399) (lf 51191824) (lf 6316368399) (lf 6316368399)) (node (lf 14914706959) (lf 6768205708162102) (lf 14914706959) (lf 14914706959)) (node (lf 28105870991) (lf 31733897276) (lf 28105870991) (lf 28105870991)) (node (lf 16317982808236) (lf 8174891796815914) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 48053911) (lf 30115953760) (lf 48053911) (lf 48053911)) (node (lf 16257413687) (lf 33336389696) (lf 16257413687) (lf 16257413687)) (node (lf 111303) (lf 11289062546444) (lf 111303) (lf 111303)) (lf 17144231342264)) (node (node (lf 59064977) (lf 7895888303269912) (lf 59064977) (lf 59064977)) (node (lf 8471211551) (lf 28363475980) (lf 8471211551) (lf 8471211551)) (node (lf 66437853) (lf 25517651980) (lf 66437853) (lf 66437853)) (lf 212243))) (node (node (node (lf 37556871) (lf 213345) (lf 37556871) (lf 37556871)) (node (lf 8200149547) (lf 8741140557774892) (lf 8200149547) (lf 8200149547)) (node (lf 28104297097) (lf 15349183967274) (lf 28104297097) (lf 28104297097)) (node (lf 62770855) (lf 15969267273796) (lf 62770855) (lf 62770855))) (node (node (lf 6581132809) (lf 26213940254) (lf 6581132809) (lf 6581132809)) (node (lf 25950509713) (lf 28501911606) (lf 25950509713) (lf 25950509713)) (node (lf 10891858449) (lf 16798746208360) (lf 10891858449) (lf 10891858449)) (node (lf 32139496654) (lf 16378081343530) (lf 32139496654) (lf 32139496654))) (node (node (lf 29167530645) (lf 8877338803584016) (lf 29167530645) (lf 29167530645)) (node (lf 99001) (lf 30118297676) (lf 99001) (lf 99001)) (node (lf 31765077) (lf 23664287756) (lf 31765077) (lf 31765077)) (lf 32827965)) (node (node (lf 10280714512909316) (lf 8878302755313694) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 25819966622) (lf 31197024268) (lf 25819966622) (lf 25819966622)) (node (lf 12391577405141072) (lf 15964430716942) (lf 12391577405141072) (lf 12391577405141072)) (lf 199973))) (node (node (node (lf 9293625259201028) (lf 200045) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 14645746213) (lf 15418152481838) (lf 14645746213) (lf 14645746213)) (node (lf 61709003) (lf 14524551819312) (lf 61709003) (lf 61709003)) (node (lf 65393353) (lf 8597103459721252) (lf 65393353) (lf 65393353))) (node (node (lf 28097979023) (lf 15419384053818) (lf 28097979023) (lf 28097979023)) (node (lf 48588453) (lf 13219137093690) (lf 48588453) (lf 48588453)) (node (lf 14390073069712) (lf 11703821554696) (lf 14390073069712) (lf 14390073069712)) (node (lf 34021435093) (lf 16791205083184) (lf 34021435093) (lf 34021435093))) (node (node (lf 49100427) (lf 8738937776406544) (lf 49100427) (lf 49100427)) (node (lf 5660817893911712794) (lf 55639124) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 56988313) (lf 22295890956) (lf 56988313) (lf 56988313)) (lf 33356409)) (node (node (lf 48057991) (lf 7894102402167838) (lf 48057991) (lf 48057991)) (node (lf 25954181793) (lf 15349981936654) (lf 25954181793) (lf 25954181793)) (node (lf 118501) (lf 6697694155796494) (lf 118501) (lf 118501)) (lf 201009)))) (node (node (node (node (lf 71303) (lf 200005) (lf 71303) (lf 71303)) (node (lf 48587401) (lf 8741138678726686) (lf 48587401) (lf 48587401)) (node (lf 5840189336935760900) (lf 14522669618212) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 30726757) (lf 11704633152550) (lf 30726757) (lf 30726757))) (node (node (lf 13904191757451) (lf 215423) (lf 13904191757451) (lf 13904191757451)) (node (lf 8468585999) (lf 55617582) (lf 8468585999) (lf 8468585999)) (node (lf 16245767640260) (lf 29978818616) (lf 16245767640260) (lf 16245767640260)) (node (lf 12815647313020972) (lf 14315952306214) (lf 12815647313020972) (lf 12815647313020972))) (node (node (lf 55913093) (lf 54101582) (lf 55913093) (lf 55913093)) (node (lf 25684176535) (lf 27430787136) (lf 25684176535) (lf 25684176535)) (node (lf 7755433910044820) (lf 13487288907784) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 127609) (lf 15970863194172) (lf 127609) (lf 127609))) (node (node (lf 7824008820896918) (lf 24467500056) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 97855) (lf 28355622920) (lf 97855) (lf 97855)) (node (lf 128715) (lf 15966568210444) (lf 128715) (lf 128715)) (lf 200969))) (node (node (node (lf 18098693) (lf 211285) (lf 18098693) (lf 18098693)) (node (lf 5372024290913567754) (lf 12530063273004) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 102985) (lf 28363487270) (lf 102985) (lf 102985)) (node (lf 118375) (lf 13080633310258) (lf 118375) (lf 118375))) (node (node (lf 4866635141830415366) (lf 42807320) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8737021485) (lf 12806283359286) (lf 8737021485) (lf 8737021485)) (node (lf 7825252091006094) (lf 15352410447934) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 122479) (lf 12254899627050) (lf 122479) (lf 122479))) (node (node (lf 7656974857) (lf 66160252) (lf 7656974857) (lf 7656974857)) (node (lf 21456599675446) (lf 17068233125952) (lf 21456599675446) (lf 21456599675446)) (node (lf 126675) (lf 19074653196) (lf 126675) (lf 126675)) (lf 128635)) (node (node (lf 7894515137982608) (lf 8741137873420312) (lf 7894515137982608) (lf 7894515137982608)) (node (lf 17062196767) (lf 28366102540) (lf 17062196767) (lf 17062196767)) (node (lf 113365) (lf 31703726092) (lf 113365) (lf 113365)) (lf 211225))) (node (node (node (lf 39657095) (lf 221537) (lf 39657095) (lf 39657095)) (node (lf 6051088909) (lf 33868019756) (lf 6051088909) (lf 6051088909)) (node (lf 29180138121) (lf 15349989276714) (lf 29180138121) (lf 29180138121)) (node (lf 119401) (lf 6204153822991396) (lf 119401) (lf 119401))) (node (node (lf 10876099081) (lf 51206188) (lf 10876099081) (lf 10876099081)) (node (lf 15450531347) (lf 15417623494710) (lf 15450531347) (lf 15450531347)) (node (lf 11828556983210000) (lf 16799286225004) (lf 11828556983210000) (lf 11828556983210000)) (node (lf 65923827) (lf 8316591358901290) (lf 65923827) (lf 65923827))) (node (node (lf 7612489329617032) (lf 23123220496) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 65368729) (lf 8883531609600076) (lf 65368729) (lf 65368729)) (node (lf 25473561) (lf 11704333781004) (lf 25473561) (lf 25473561)) (lf 34023009005)) (node (node (lf 45435525) (lf 13215362735134) (lf 45435525) (lf 45435525)) (node (lf 8740698673) (lf 32804497420) (lf 8740698673) (lf 8740698673)) (node (lf 7931769028452512) (lf 8314800894396430) (lf 7931769028452512) (lf 7931769028452512)) (lf 208165))) (node (node (node (lf 38081157) (lf 201071) (lf 38081157) (lf 38081157)) (node (lf 31856089771) (lf 24997557294) (lf 31856089771) (lf 31856089771)) (node (lf 105037) (lf 23647254576) (lf 105037) (lf 105037)) (node (lf 28628523) (lf 14315683870756) (lf 28628523) (lf 28628523))) (node (node (lf 12116140825736) (lf 13770118172736) (lf 12116140825736) (lf 12116140825736)) (node (lf 64317093) (lf 8880505536682042) (lf 64317093) (lf 64317093)) (node (lf 108115) (lf 14315161690120) (lf 108115) (lf 108115)) (node (lf 66450165) (lf 8316592432643122) (lf 66450165) (lf 66450165))) (node (node (lf 29569922196) (lf 27418204176) (lf 29569922196) (lf 29569922196)) (node (lf 25684694683) (lf 33881651296) (lf 25684694683) (lf 25684694683)) (node (lf 42571) (lf 12254897001484) (lf 42571) (lf 42571)) (lf 33354305)) (node (node (lf 46485157) (lf 25811255326) (lf 46485157) (lf 46485157)) (node (lf 25953923232) (lf 16247764342798) (lf 25953923232) (lf 25953923232)) (node (lf 117411) (lf 14312731080718) (lf 117411) (lf 117411)) (lf 202035)))) (node (node (node (node (lf 83595) (lf 206151) (lf 83595) (lf 83595)) (node (lf 12668049639560) (lf 33864349726) (lf 12668049639560) (lf 12668049639560)) (node (lf 7473132551373956) (lf 15348377084964) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30722597) (lf 12254925841450) (lf 30722597) (lf 30722597))) (node (node (lf 4830535838627795972) (lf 13421542128656) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 6319525391) (lf 17347405463598) (lf 6319525391) (lf 6319525391)) (node (lf 106063) (lf 16246164740152) (lf 106063) (lf 106063)) (node (lf 34019333805) (lf 8390120662685734) (lf 34019333805) (lf 34019333805))) (node (node (lf 8138259) (lf 17345813477460) (lf 8138259) (lf 8138259)) (node (lf 33201942183) (lf 28504533056) (lf 33201942183) (lf 33201942183)) (node (lf 45591) (lf 16373517940744) (lf 45591) (lf 45591)) (node (lf 16271069753) (lf 16386402865212) (lf 16271069753) (lf 16271069753))) (node (node (lf 50676383) (lf 12802256827416) (lf 50676383) (lf 50676383)) (node (lf 17062723131) (lf 16795907975176) (lf 17062723131) (lf 17062723131)) (node (lf 25475669) (lf 23906509836) (lf 25475669) (lf 25475669)) (lf 199949))) (node (node (node (lf 51712645) (lf 210263) (lf 51712645) (lf 51712645)) (node (lf 31590274699) (lf 26888671276) (lf 31590274699) (lf 31590274699)) (node (lf 14114132489) (lf 16246160021542) (lf 14114132489) (lf 14114132489)) (node (lf 27577895) (lf 16792290388024) (lf 27577895) (lf 27577895))) (node (node (lf 14175577117830) (lf 26212367384) (lf 14175577117830) (lf 14175577117830)) (node (lf 10700453750265872) (lf 26891292726) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 107089) (lf 14527778299972) (lf 107089) (lf 107089)) (node (lf 12886153764588622) (lf 6697697913892906) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 5047131659050690568) (lf 17350626701379) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 94903) (lf 30117249096) (lf 94903) (lf 94903)) (node (lf 114327) (lf 11702186289164) (lf 114327) (lf 114327)) (lf 66451187)) (node (node (lf 26147) (lf 39910424) (lf 26147) (lf 26147)) (node (lf 17062190623) (lf 55343116) (lf 17062190623) (lf 17062190623)) (node (lf 49759) (lf 15968447265804) (lf 49759) (lf 49759)) (lf 220441))) (node (node (node (lf 70153) (lf 209251) (lf 70153) (lf 70153)) (node (lf 14641550861) (lf 17340426680364) (lf 14641550861) (lf 14641550861)) (node (lf 8177095005538440) (lf 15971283161130) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 24755145329736) (lf 6696735035905060) (lf 24755145329736) (lf 24755145329736))) (node (node (lf 9575653213215756) (lf 99886) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 10774259677545490) (lf 8883528656810038) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 30253883081) (lf 18269345800) (lf 30253883081) (lf 30253883081)) (node (lf 8813030826419378) (lf 12668021796912) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 15482395) (lf 17061789064208) (lf 15482395) (lf 15482395)) (node (lf 65368729) (lf 33876932686) (lf 65368729) (lf 65368729)) (node (lf 59093717) (lf 13078728558604) (lf 59093717) (lf 59093717)) (lf 34022746332)) (node (node (lf 45435525) (lf 17338547067934) (lf 45435525) (lf 45435525)) (node (lf 17071665) (lf 15346760698894) (lf 17071665) (lf 17071665)) (node (lf 52837) (lf 6204150870201358) (lf 52837) (lf 52837)) (lf 204071))) (node (node (node (lf 52765321) (lf 221555) (lf 52765321) (lf 52765321)) (node (lf 16241464267940) (lf 50364462) (lf 16241464267940) (lf 16241464267940)) (node (lf 14649952781) (lf 14526162438192) (lf 14649952781) (lf 14649952781)) (node (lf 65919723) (lf 16789594470436) (lf 65919723) (lf 65919723))) (node (node (lf 39660179) (lf 50415168) (lf 39660179) (lf 39660179)) (node (lf 64320149) (lf 14593526638650) (lf 64320149) (lf 64320149)) (node (lf 109267) (lf 6204150064894984) (lf 109267) (lf 109267)) (node (lf 66448101) (lf 16242520913976) (lf 66448101) (lf 66448101))) (node (node (lf 57753748) (lf 28491950096) (lf 57753748) (lf 57753748)) (node (lf 17205419664554) (lf 17347406002272) (lf 17205419664554) (lf 17205419664554)) (node (lf 114397) (lf 13491852301324) (lf 114397) (lf 114397)) (lf 32817729)) (node (node (lf 48587431) (lf 26885001246) (lf 48587431) (lf 48587431)) (node (lf 36419) (lf 29973626916) (lf 36419) (lf 36419)) (node (lf 118435) (lf 8386956345506830) (lf 118435) (lf 118435)) (lf 198969))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xdd84266939f0e69583aa17e85de68c9a5a6868c2236980123419a523aa91aa3b2401300483aa1b0838212140130048f7d3f9cc5e35640130048f1b0fc99fa0dd85fa17d9a5a6768da607d85bd004c3f267e805e6848382004852614a99d6695811e34483aa12240130049ee50c9c32605d40130fc99fa3fa8f123ed83761099a4e31f83d202699d604780123fc8f1a42e8fe63c290127c383823088da62f68ce612284f268c9a523aa87257c3c05e6849a3213399c5441d10644790c5084ca0e084492324889162ce50db4468fe53dfc5de6864f273c98f7d3b2ccea31c8d2e2f690da44690b13aeceba2c28ec97c2ce9e1ca5f0702d8a8d212c806212503740d910f43c910d439d11e3f74f233c890e57c0d11a3ec4fbb3c58fb942fcbda3c890bd7bfcd567b6ccfe3408b3967bda0a6849ea6145863669050b71608fb24468fd93c3d11e3f3405f0fb805d368c6ce68c4bd71b29a31232cd06122405f0179a310efc1f616c405f0179a423689a5a0ef86c617b9a190efc3be0178f0e6828da269699ee67e8416688805e690861e3689a5a0dd90b6676811e675841e17b809a6939a1a23281f62f55a473c68ff167bc3821209e9a17b973b0b387015cdc48a3449a553c3c416688805e69099fa1878da2696837642d99da14e86ca10785ee6939a1a31f81f60f38bd744085b1017cda269699ee68c9a520179a0a12e8cee67e837642d99da1059a2217b9a1a07d861a1b385b23fb8f163f49ee211b405f3689a5a67b9a3267e837642d99da0ef84166888382691841e17b9a4e68681f61869736042811e67599c6026805e2328fb63c48f0e3fa801a2f585b95cdd9da68681f631f83765cd973a12284823018d1a34486c21bb9a5616c8fea3c48fb60f388ca156808e675804a0818a860c9896a0625a47694808a6719a4620b88fe139948167bda323689a5a31999fa0dd90b667683be1059a220e097365ce9efe682841e17b9a4e6868c7e07d861a1b385b23fa8f123ed9eda67b8416688841e6938e423689a5a67e837642d99da1059a2217b9a1a07d861a1b385b219b8fe64468ffd7bfcd0635684861228eb23ab86ee7ad4da367e9efe368841e6934da368c8e9e1059a2238f8c2231f8da232c5ef7201808a31a88417b4cebe3565017201808a31a8845368c3be1059a2238f8c227bd9a1a42d99da0e090c63c4901643791063738dca2838a162f48da269188060228c6a21288ee7b48d2a6945ed368c86166719ed21c8872a1b084b61769a0a00e8d061235eff67e90b66768416688841e6938c2238f8c7e7bf8a0e2859a46201808a31a884621b8cba4338f1a4019ed219b5eff1079a4e1059a2238f8c2268c9ed219b90023c491063a78dcd7bed11a3f25ef70ef8416688861a0dd8da642d99da07d85ba3fa8f123ed8fe63c28ffe1079a4e38f88ca19b809a67bd9ee1e999d607585a542dc41e17a86026939a326869a5a3088e9e42d51033ed90e34478fe942dcda60df841668883ee10799fa693861a38f8dca4408f0a3ec8fe6232893b00385b924bc02e122482f24e8b0624b465f7a182f90efc82e6918c6a13d9a5268c99c613a9a0a0ef811233b849619799da42d9a1a17b9a5a30b9a5a3aa99da017811233b84965cd9ef634d81464388f474258f457bdc80623b88422129ef32b09eef2db8a3142dc05e20181120de86ce07d846e3f28f0a3ce8f62051821223b8a0e212465f33b837a17d85ea1809a226869a5a1b38c2e3aa8da611b8fca3f48f0a3c590124408fee1c78dca19785b520bd9c613a9a0a04484f66948cee0de9a321258c3223f806620b9a1a1b3846e42d8fc920bc0661fe85ea17b99da6968a16051882e40ccf42444903142dcf0a42d5eeb04484be0515ee717e9a597b8c1126714fa34448fa17b7cd1a04a848d42dcf3a0514d6b3c590b62f64d633588be235a5edb0de809a14f83d17b5cf52061d12a3e04183060802e0615ecf7b59ece4bb89824bc5ed74ba967626296797b4da321f19a217b3c99e26496957b1ce367b15ecb0258c7e0f45ec73a697017b0c87e5a05ebf338841e31185097aeca5a29582ca7adc12a2ce5a273908e366895eb32968a5604681222ce5eaf0478d061245eab12786ce514504f43e904d7a9d9fa684851268248a32e38ace2758bad0cac2c20ca489322888922a35ea33448d915e1d7865e28a8d7a7c6e21768c021245e9b34584897a5c70a7a4ce8e3a28c19232cc7e0f548bf2328a5e22f5e8f2018a263188849343cd0e3428b397a2c8e22ce8d0a25e5e870b182ca0124cc3448907132fccc22ef8cbd7a0c3820e1844979ecace2e389be79e8b062ea5e7f2e4885a23689b225b5e7b2168b8e26f896d79dcb8e2728b5a2ea4d9b3448491365cd9a2fc8d9579ccf8244a8f6d1bfcf9242a91350acc48212282ce3458d1a2ce42a70ac8a660a946fb1bf8b361be5e6f3128ce179acd3a3518c19799cd3e3528c19798c2d60cb5e5f0b0832d796c37a15286ca1195e570dc839d) (ReplayFast.packedGroup 6 0x8646472368b39190c6422a286457e0cb0a2c387017dfce0228c5f7b2b5824e1a0821e0aa5f6f2e39f6d7ddc9620605ef327f9ef1403d1224035f7327c88162865f6f2b58bb17dacb7a0b39e5a17f82f17d9c2ce2f5507f44a907e2945eef27f9eed7d8c21e2f5513344c906743e90657d7c0ca0a04db73808db57d6c6a20a95a570b09a557d5ca062ce5f5339f8ebd7d3ce223975f4b29282757d1c0ca09d5e632e59e617d0caa62698b9d798c7867985f3f2da8a313e5d02a3e54baf2d689d22eb5f3b2cd8ebd3fed1163fe5f374288f774458f757ccce1e3868c19086c21a0125f2f2de9e5b3a18ebd442d1124425a5b2df82be2e7909a44a82321d99a593e0de5a3e05f2b1539dd97c9c9fe2d98a317c8c83228a5f1f2dd9f1b26e88da24a5f1727f8a297c4c35e2ec5a2308c9a217c3cb5e3af5f0b32b86563995ee703288857b8cdda37c8c197aac5c21be5ea72de8ec17a7c5c21c05e8f2b882a9796d12a4265a5b3e08309695cb961e2825e0cb5a1b2e38ad2686512744a9125694c5c21925a4f17086861925a1b0d89a19682cb8e6825a4321688c5688cb8a1ce82be0c25a1b2d88bb141cd0724489045684d0724488f71682cad267e50ab3748de63064f9342a8f9167ecb5e2ec50273e0912a40959ef2b18e5d676caae2e7439f01c839d675c6662ae8281671cca63288a8d517cd1236351ab3088e3632c51a33118d5d440cfde16050b732790b5439d0e63e74f171878c823c544633248461432ce3e32c50bb3908cb1407c1262ce50033158ebd24bcc9e344892e0fa4fcb1858fc93ffcd061214feb33e8509045ccf6153811611a4fd33278d8d1c7cfa61c78fcf43c901d3f2c37230a8e420e6866e3e7911e4004fb33888f3f2b68cde3984f1b0e386361769e9e2fd802e0fa4f170dc85560f34f0b047848939acb7a3af4db72da8ebd34ddf023e64bd72de82f12f4ccee34d4bcb3228c192f0c38e2fc8c020fa8032176472b33d9e59145c38e00b803a0fa8bf6176446733a8d2d117c10e06581350f2c0620e5c3720e543a70dc8c2a0e9405f0219e8d004c3aa11983ca0fc9a220049a0a0179a122f0845e145872a69099ee68c87c22f44bc368c805e68483ca0fc9a221f083ca1198bca2f083fa69383f26889f0e0179a121608fe23c58e424328cb1119c3ca0fe9a4e3c68c726959a323c28bd617b9a4236d86361b0872a1194e5b3968a6239a4f1b68c83ca0fe9a4e0fc9a227c3805e68487c23c285ee6968c2238f8bd669086361ca858232c8fe23c4d1124324db70f286361ca83f268883fa6939a5a38f9f0e0e08c9e51783ea00c85da36d8e591cac3ca0049a0a0179a120e087292f5c012682805e68485162f584653c2c05e68483ca0fc9a221f080126829a1a1b384661458bd269044670179a120f283f268887c20049a0a0de9f0e1198ffe3f24da333e8d592f4c3ba0ed83ca0049a0a7c3805e6848382147851a69599d632780b20fa94721e091a27a582db0b782da012472b147851a69599d6327846302c83e90f2c3ca1779a1a0ea84623f48f163fb83ca004805e7a98f1a42e446367e83ca1099a4e31f80120179ea66829f0e368837a11984622f4800a00583d244085bd0f2c0120179ea667e9a0a0de9f0e68883ca1ca9a1a18683ce3ed8f123f38fea68c86ce3b28bd2119472b0179a2268491aa0f280120179ea667e9a0a7c39a3217b9a5a3cf9a5233b8eaa3ec8f0a40487293cfc05e1138f3e4aacc8642dccfa3634f3f695805e68480127a99a223cf9f0e68299fa0f28cf63ff8fb30de8fb23f283d200284693cfc05e1f39a1124ed11e3cf43cb68c92aa01799fa2f29a220049ea6682837a7c39a121f0893a11a800a42d83c93ffcf0a3f6858124ec05e6849a221f092aa67e80127a99a0a0de8fca3f38f0a3c48ffe3ed866e0f2800a24e9a1a17b8e3a69652ab004805e7a98bca682837a7c392aa3c28fca7b88469515cb723af52ab68899fa1869a1a68c85ee69690120179a121f09f0e7c24f1b1b08f1924ec0120179ea667e9a0a0de9f0e2f28bce31f846a6938fce3f484263c48f166888fb63fb861a24e83c94a9cc023634f073c1801942ec012682805e68485de68c9eaa68640130179a120049a2242e91ab1f09a3142ec3aa7c3805e684838242e9a4246a99fa515802e04799c607c99d606592a64aa85366958d1232784861e083e9515d0ba69091aa67e83aa7c3805e6848382120848a3449a5651e945a1e085365cd99d546ad0ba69083aa0049a220e091aa1869a1a1b8848242e9a420049a2246a861a68686e218583aa0e0803a1768c0212151ab0ea9f0e0179a1246a811e67181f2675819614992a546ad0ba69083aa7c3805e6848382120848a3449a5614a94561e0944d42ed0ba04791a942ec3aa7c3805e684838242e94595cdc0b21228bf20fa51ab67183aa7c3805e68481f2675819614b92a542ec5325cd4ff3065857d3dfc5321604ecb0dd861a16d40133b28d120044ecb0fc99fa)) (q (ReplayFast.packedGroup 6 0x83894724c88186426909251f8ada7eb4b7f4c7949a4c994962df8f9352c8eea52a4b7f0cf93960d6a0e208c8b3e27c8b7e4ab94b251a94723858e7a1de93220af8f863e281863e4903e3c7909a44d88ce213a0c63b6897e2658d6e25a9485838cb7a7e360df01f8849529c80e2ce549f5298ede52760db1a7844d835cef63b894b9834c81224a60cf1dfa0b1832d49a52c8ee252b60c72cf8b9d830cb3e42460bf3329fa982ec81678760b71dca0b30578311694ca66298878269460af1d9830d4acc7820b392b1336ccce3368c1982accfa30660a70088b76197605f058a05e253604f3378e65524c3060ad82f94c8c2be813531f4c8931e2ab94914c8caa22a59321828cc5a21050572869056243512f3c7912d819e0660c1609f3188839826c85a25a4a8b79a9faa3ad42ab2a282a9825cb3224c60933188845823c1620c3608b2118c5a24c608702c83e9435c85243560833a18ec581fcf822e745d71758dbd81eccd630660772b886be0ab60732688b9d81ae06a288606f287a06b330909e2e760672928949818c75e0af9fc9817caf20c1605b21689e1815ccfa35750eb2af90e9814ce863b0604f1db9fb9800cf76800604b2d882f5811c852058a0468005a5b6968a21811d04a2225f4b223888a2859f49810cace2ec42ef02182ed80fcb2e24d603b0f88e2a32a5fdf7f79009807c2ce3a1a01d80dcdee3966033027810580bc232435c162435602b37da0271aa8e5d808d0663e3601f3b08ebe2ce8c563408d5d806cdee1aa8e597e4cdc27e4601744588c1804c6aa399600f3188eb909cda1209c600b38985ca36f4a53294904e222407701d810541ccc4a79b8bf63814257223907228642070958205801cf1e800cf8a41890d57ffcb627f95ffb2b09f7d7fdc85a25b5ff37ea8ebd7fbc07e20f5feb3158d59437c2624375fe72b48ba9251d13225149032058a1e24090574159075220cb4a20588822875fe32b4908f2d8908d171c816728420717182057f7d08232c5fdb31888417f5c8da25a5fd32d78bb57d0cb622ed5f3779590e61645f132bc89497a2c2520815a5b68482755cdcb562af8ba944ace42223512317a83fa193511f1708641446ccde39651172a08e65444c08621050ff236896d43ec9122ce50f7313883943cc3ba0ed884943acb562ec50df0958049435cb827cd483727f88350acc38a0ac50b32ab9a59425cb927a250932df9f410e7cc420e7508f2e39f113c6c6e23c64fff0e18ffd422c38a5cd4467307846524bc38a3ff45bf0e2892d0efc37e0ef430f2e2830d16ec37e16e45b70df85b516cc37e16f446b0df85b10f4c3760f443db0dd83d90f3c3760f3437b0de846911bc37a11b44730de8471209c7fa209482b1fe88290e6c3720e6494b2e08949288c9f22884a1b27c8a190c5cb8a0c543072e283050c4cb8a0c44edb2e18ed9255cb8225549532e08951251cb82251494f2e0894d0e8c3720e84f6b4448f693ccd1123cc502f447902d3d9d11e3d94f9f4478f9d416d11e437505743e90593d5d0fa3d54f1f4458f1d40fd12240f41fb44881f9408d1224154afb44a8af9235d022235508740890f5420d022435503b4089039215d096215506b42590693cdd0963cd500743c90052f6d11a2f64f074468f05414d11a43a4f4f4468f4d36ad0fe36a4bdb42c8bd92bed08e2be503f4248af9294d0862944f5f4228a513c7d08229448d741488d5215d03e21541fb3d781f9006cf1e0065fcf31f83d70dd83d57f2c2460c2cb8a0c25f232ab8b9f2df8b9d2d9cac22d99f212ebcb8e2eb5fa32b89fa17dec3567de44630e18461045c37a0454f0b0e28f093ecc6963ec432b2e583297abc38a7ab5e9b0e29e99366c38a366483b2018839211c8062114dbf2818dbd081ca0a08143eb0e183e9120c38a1204bb72e38bb52eccb8e2ec4bab2e38ba928dc9fe28d4a2f27f8a2d23ac80e23a483f201883d210c806210496f2e4896d2eecb8e2ee44930e28491121c38a121448f0e2848d122c38a12249732e4897125acb9225a49772e4897525ecb9225e45db0e385d9797cb96797432f2e5832d0cccb960cc5a570cf9a557b7c38a7b75e772b39e7528ccac628c4cd32de8ada37b8e5e3968ebe3878cd27ea4a332db89fe08a8a31781de0a2859e057cdc3062bc894928ccdf628c59db2ab8b7e0a09f366765fc723689317dfcb6e27f822a7df5fc34038f85220d0722205fbf2d689b62495fbb2e282320c25fb737b8e5d7eccf760a05faf7e994697eace8239f8c19412d11641259fb2e399f93fbd1123fb5fa73888dee1a18e5d7e8ce221a68e6528acdee1ab8e59287c9f2287483728a9f2220d8d5d7e7c8522224fd72b18fd57e6c3821825f973118c1909ec23209e5f9327c820a288502b0718f5b40a8f59417d12a4175f8f3a19f8b37b8ebd7e1cc8636252b33a19e9d232ceee4ac42870e288c909cc28628f82713f5c9fe3f55f2327f9f217cfca662a28e5d3f5cdea7cf422f43e8fd5086c22e) (ReplayFast.packedGroup 6 0x2e58702193879d893cf4604d43e70f9864d892d92e1f398f1891c79a19247631de87624f662432e594da4eb876e542623b2e58799883c09688362331d795dd889c55e15597ca8749869888c53614a97de8749875887c7661da93f9885c61e0f347372e587521d387364f9406b2e4806a88761ef02583d55eccb8e3bb96ff3c08efa5bf579f1f299495d8e1de5d857932e48b9602781895d2c8b2279571719f879d1ebc7ae1ed992d1cacc7232d406b1caa2161259782889806a0e58f9e3f787ca87b406b30f97b230a979e3109792015806a5c5a2225d261ef2e48b9687b62275e08b922e5839a3e78fde1f2a1ef160859214d818e87b472b885849629d8a7a29f8a5a1ca97728898f9a3eb9f023c8a23213b97825e9978630da23a5d8a1de88a97a988ecb9288e9746887a23f026855a883623b2e48b960478182062859e023879e36586165ea8c820f562335dc872a5e2a2168898f9a7be8b922e5a1e216787de060a23288dcd9660a6233125976a045974588accea88a61e32e5a1e21e7622b3a88d2d1cac3aa2c78b1a1cb872a1c18702170a22a5dc622f1a7844188ac4ee88aa22e88c877e1d3a0f655d623388b8b964f5a0f61d493c988bcb961dd87721d0a23188acb9688ba22a4f0874a88e622b1de874688a622f2e594d64e9a0f61d594c51cac3aa1ca977213ba22e88da23e53b874e83d95dd88fe23688b87561dfa0f6536623788b8b964f993aa1d4a0f64f6622f2e5a22e88d876a1cfa23b83d93ad88de22e2e593c21cda23383d93f988bc76e1ce876688ae0f6542621b1d794ed1cae216886a2263e69efa12597821ca9769889c372125839e0e5839a015806a30a8c3e5e797925c5974a5eca22328988a9887cd965ea621b88297a9885c3aa5d662133b89505883cc820f4620b2e48d95878e1e21e662072e48b964f0952a05892c5880cb9653961ff3508c1987eceea5bb44673a88465877cb92344a1dd7e1cb923449f8587dc67a19461f30478d9987bc1825d161eb2c78afe0be61e7426a0c5878cb1e2c6a1e1831ca9683161e31708709877cc9e36761db0f48cb6875d0823f161d32e48b9604780b206253932b88e650a3c76a1df9391099c28e09961cf019882640c8139872cd0613b8f09857cc7230aa15e7954d9333e8c9e3645e570189e55871c89e7bd61c30d482e986fe1be59d898e5a561bf261899a59e61bb2b18b6a37a9f1522ac8aa313807e21150572a6905586dcc463158e5586cca3a2928b9e3e0830986bcb760be61ab6c79cd21389dd5869c50e1214cd73358e613b2cda63b261a301f8c4e22a8841867cd0631784f2357619b0888a2d865cb6a2dc8849803cc5a8035b3b73784da6ce5cd77359b2e1309ac5735c4da1339cd5730dcc273b84ae6d95cc312d84aa6b05b037649b021369cc1080c61208085d985de19685d9af612c9ab985dc4be85d61976db9cf612b9d99864e19212d84da73261936c284aa6b2618f0c6811a05d4d932588d91862c69e16587e934acc1e34a606b2a5a069861c69e1fa61833909b453d6cf5a42b60f32a5a0f185fc9b62ea43670d999f985eda9a12a9a9585dc4e272e40f33448485039c0f20398049821cc9e821617322d843a22e61630cfa161253c94e215cae62e742536dd8e366da41732a18252096896e05c80491ffc7fe31e88564348cb585bc2ce0be616b1be87020b784892bbcf8e4198f8a2e281622148f1e2bb8949859c2ce0bd4b0f2c28b0e1c148e72398049251c77635e885223489463b661630b082f50bfc2ca0b180ee03880490bac2ea2c382fd676c9a6676615f32da15b4208fad1fcc3461e187f1855c2d60cc6153168a1517a2c33e85542d30b49e89855cb7a0b082f1854c35a1fc614f2dc8d523b0614b30a9f35851ccb6034a1433cd90d184fc962278613b234894d84dc5726c761333ba937d4f4c23a4f449d32d689d184bd68a3b7968584ad30e3b79309294cb822148a51274c9d22ed61273008d5d848c2ce0bc50572d28816415611f3e88f4175add6a848a11e75384da6ba612312684c61309af5847c4aa12b9b1d75add6a7349ab212d9cad75add6a6ab84ce72e611b12684ca1309d99845c4aa12c9dd575ac4a21279ab9099c1fe09955677779b3a12d9d69539d4e6559877e1da93c5559d3a61db94c1539e1121d8877a4ea54cf5399566570876a53354e784494e61d793b9844c7721d687764f9610f2aaa10d676c0ca676610f2a78aba4d74c8f3238c8a2a3610b2cf8a215b3d3662ab96cd7ebcc4a7eb61072e587a1840c81628760ff04c9b6d83ec7027a686f94f4c2324f460f7165850d837e0de22d5f831e085c27e0544f1de877e51360f33e0a0c583bcc920fa5f4f00881051a3c68e7d349032a6890183ac11e012508b0479089839c7821fa5faf3118eb951cc962279546b33789e94c7cd121224fe73418fe52dfd47a0d88b7d44dcb062ea4b7f51ea0ca2df8f933e494992dfd49a4c98b7e525835a0cf8b3e18592ae4e594b2))) (q (q (ReplayFast.packedGroup 6 0x39787355c6c06a056971a51e41e301a815a51e8466078971b1c984865e2994a34187b31399971078c06a5f381e2056947a1198b1e2c68afe05b870260fa1ea17a85f25358d06122802e1ec844a3119ed11eccb1a2bf83ea2f79ed1119cb9689687de1e684665c687b2894571b89687de1198b961e7879a01a815a51e838a0fb971a18294d6341848a0108c560f88c1a3788d59506c16650654d753597825d684de5e957935ba97535c08ee25c154d301a815a53494795d2c38e0e28709347cd1e306572b0dd9ec95c8c5c21e7571b2c78b1a2e5862a1c055778568cb1534d7525ff84da60451ef075818118ac62a1e747b32e597151d8c7625dc978213097591d8d4d260e84ce611415b1ec8b1e2c68afe47b815a1d854d313184da63c47631e98b961d886861e751ef2c78afe0be87a601a8b1e2c68a7629e8b8e29f8afe29685fe17885f63af87021d886861a09786652997a6128e9e13694a23bc94bd056c15a3af47b347ba25a1e987b255d8b1a29e8afe29697ce87a81ea5c685f2534571b1e98b1e2c68b9688e860a1c2879e894838a1e9806a2c68b1629e8afe29684060f88e661d88ec23788dfe3418d5e306880624a557787a85ea88e83ee89454d33af94d1554c2be7ee54d753584e2136995d53ecfaa3cd80cd1ecc7b265287c664c47b31ec87ba64b54f70348f363ea54f32fc8d5d535d8461399855534ce5e1d8541f5c28ef25bb53c37b88e5d4e9d2863ba925947ccee259451ef899a2491d8cb8e5ec87363bf8ee65be46832e5979e1a0876288c93f946dc76e5574683880868255d518f1c085e63af47372e387365ec970e3bc96f51cdcb8e59c96563ba96691c9cb961a0873688787253fcceea5544fcb2e5955a4ef877a5344f4f1f798093cccf3215685425f14f335ef854e6194f1b29e8a7e87d47373c686831cd86813c6cb961c993da1df95dd1c9cb96542a24205b87251d2c74a5534bdb2e48b964ae93b6058951d1d2cee254d47271c993ae1d293a51c9c7561de94c51a0cb961a094ee1d593a91a0cb961ce873e4f0457f2e5a2024f0a21a535445f2e3845e5508ef6555445f3b88ede54e416f2c78b1a7a7415b17f82f9038c0e265a8e9a65740e33a88e9e66b406b46d80e21e9806a12583aa165869e13ea20a3c6816e0f28fae3e790823f7815a5fc97d25f286825f9872615f852a11784125ef47272e48b8e06381aa06c971a5d297e11a0cc2a31c90b9117d7ca1e9971a06a8591056c16e0f28f9e3f787a60568196164415b117810e05b83ca3ea8f463e98fce3e69f02018990e63ca23e61a815a1a045af0648135056d90e04380620dc87a62e48b96104990630a8c721c681361b0815e059815a841941e463863635c8f0663685ae2f6445f05b83ca3e78fde3ea8f463e98fce3e69f0201887a61c98ff288f98e263c986a1178412641871a1b08fca841416f60e985a5ee853605b4f1b874811e5e4843d05bd83a1e98b922e3810e3fc81963f88fda3f78f323d3893a5ff8f1a5c8804e02480d204f816e21b88ee26089da6134f1b3c6985946de18a0384f1b2e4951e4ae8942079984d1c9c7266434d37064809203347af1eb97c615798cd1ebc54a15197f11eac6a67ed472761697f20f290e63fc445f11797ca5c681aa15f445f043845e1a0c1360649729172cd360f2411734da23d038c6820ea811613e8466038872660f87ae63c87aa63844672e586e21e641170388116878859a5f39812605a2561ea980d045c11616697cd045c4ee0ea806a1258b925ffa2360f28fae3c8982630da22a60440e30ea806a1258b922e580e216697ce0608d965ff98125ed982a0f28f9a3eb9f027be8f2288f8116600980a10184ee608846660940e30ea850e13e8d061a0838e2c78afe0bd82fa08982165f3983e88280e210f84523c6a1d23118c9247c91b630685ca174851612440e32e48b8e2e581ca03f80e207991ee01284761e691f253e94f689094f2263996d47cd1f26178532889585f88898f947cd7f265d852e64351ef2e48b8e2fe91ee47c91fa48391b6367898e35e998d60fcb1e2bf85e20be468360f86822e3964d60fc6825998ee21a08eea5978a7a29686aa3978dee59846832c78b1a89697ce1a0a25e1c0859a1c9979f2e5979e4f1c7561d2873e4f1579f2e5979e55b873a4f5579f2e587321d193e51c9d79e63e468319fa25a1c98a7a29f86821924727125806a0ea983e0f28faa3d180621c997cf2c78afe89882f91c9c18e646813604397ce07587ca63646832e5879a1b0861689683aa01a84962c78b8e2bfa24e1a0836e0be818e17fa26a89b985e36985b643690123a7872589bc0620f28f9a3ea90da3d1846a005813589ad84665a83ca3698f9a43685b5893e1e289683aa01a849629e8a7e181864e874a262063a26a61197da01883ca043a24e3ea626b898859a899c7c61f298e1898cb8e2e5821e0db625f2e5879d896cafe2c782f5895d8122e5867e1ec879e60562532c78b1a29e8a7e) (ReplayFast.packedGroup 6 0x381583f21a897960ec4fe3a0a1a560acb6e2ce5057348905506ecf5606e42070b18205609c15e15c81bd608c23282c581747391d201248bf230a05a22f50af0d4821e7d6502b42b89a240a581325c897a21689e95fbc67a1e085c21fa86420fb860528ddef628d556f0e086052b0c99a4ba46db11686d920dcac220d53e75fb883d4f1c7461ce956d1ccd3c61cc93e5007c01e0088175603cace26f9a41602c8d205883068088949600c73a08c955279c99d55ffcabe7df57f37368daa75857ef08982e95f9d7e676b9dee1b39e155f9d7e676686c675d57e71b586ca77a57df2028a022a357d343c84514f5cfca2b29fda4f542ab29882a95f3c38e0e1864d5f2c86202e47331ce87315f1c8c622e8c4e21240df27c8b4a40f40db036800203757bf184860636c85d94f5c2227bb42f32db82ce08a82f1096cb4a84041ff09681fe01247331cc873e4f548832a68881289cd0628956cf2cfa06936ac49a84549fb84396cd27dc24682d41fb27e81f9235c9f636a480320088d5119cb62119428f318828d099cb5a85f40a302882655eecb7a85957b704784810e7c67a69443730dc839d3ffc4ee3ff4ad72a58b3e81b48a32d888a1038c35603843672b583655eccb5e7f949773a18db5239c97625c886a239472717083ba0ed8725228c35e22857ab0b58b963a18b722ce4a2f2018b6e08a8a2d5e9ddfe6d188fe77d579f25e89d95e2ceea49d576337b8eb95d6c35a54652332ab8aa248c57470d6821e0ba571b2dd82f5546c5a21fd54eb2de9f3a0bd54d32de82f552fd21a34991ad3f2cb6e3f254bb201880e7ef549f2af8b567c549c72038c062028bfa271949d52dc8062038935528cb921ec549f3638969523cd8e25e548b2cd8ec151dd27651bcd7a46f4adf201880a2b788c1519dcc26c054532cd8b0a0d682f1513cb3639a539f0e4a176137a1914e6c6ee2ce47b32de880e28087b14e3c76e8234fcb2b2a19903ec80620280fa2b788b93d3cae27e94f331fd8f1b10786092bfcae2280880a388824e2a34a7f83c830929dcb7a1ec4a2713b8d5d1ecce861ebc2ce2ce473737b8e691c9c6420f783e20b686837a4870115fc3aa1824467271835e2ed428f2898845078ccca81e415b3218d0a30640e32d89f6d01ac466038816e1fd806a05b846603883521fd406b01a857e0568b1a29e8a5a2dfa02a36d828e078457f05b8761119c69e038428f2e3a0d652741e32e394be52d8eea52840e305b806a056947a1d88b1e2bf80e217d82f9038e1ea17a80e201a815a51e8b1e2c68a7a29f870a88e864a1a0994a07898ad038c60201a828e24b80e10a3ca7a2c685ea1808dbe0ee83822c78b961c080e2341828e0108c1a89483e21e740e32c68afe3b18a7a29680e10a3c06a0a140e339780e21cd41e312d978905bcb922c78b1a05b81e21cb828e1c187261198f1a15f85a20fb8d961eb87b22f697da12a97b91eccb9236587ae2f697c515fcb922e587b1119cb96880857e534a1121d9956d078c1e205b846687887de2e48b965ed87b31688181119cb922e597de06081d660541e3078816e119a20a1ec854e62b8f4e87847b3633996214f84aa4e344672c68b8e2bf84663af8dee1c7d54e54d85d33ba9545119d54a2e38749117c16254641e305b815a01a947a07887d6516814e2e48a7a296a20a117854e3cc989e1018e666308e425228d7a52e445f633853e62184066508b9229e8b96296999a3998e42522816a4e641e305b98ae01aa20a516854e65d416f056806a2c68466117a1ca341a20a121a16a12286c205b85d200b804229d81e2612994a5f799765e284da516855a61d83ea2f78d5a0f28e961c741e301a845e8828d0612184662c6a16a174848a0108a76872828e1ec81e25ee84da5d141e3117a20a01a8d0612284861198b1a85a85d20108a760a387b23f2855e0784fcb5ea84da61641e311981e23b5a1528814a771078a751ece20a87297da65894523b58b92881952a250981207a9951117c1e21198b1a29e8afe2968ec21ec944e4e797da5148fca11786a63999f8665894633b5954d514c55e154996287798714e7d44e1ec81e2119939e5fb94521578552669a1de62054532bf8b1a3b08a7a2968fca11786a61fb8e667e199a63b5835a881539f51384661ec828e2bf8b1a3b084e6137939e3a88fc9513c4660788b922e5a152060539f5d1855e15497624e3d85a0fb98853f2cb963f293be556816e1db94e91eccafe2c68ec2119806a65299723a887b22e48b9651894be523939e35e816a65d97de4e2cd123c2428f01a8b960a3938a519944e1db816e514428f01a8b9651b93a24e3816e0a3546f01a877e1d9877251d816e51b47b35e287b265254d32e5857e844a2024f5538f2e593a24e287764e34a77341838a29d8a7a0fb8c5e32a8c19078c1e21198b1a2c7971a1c0975a882806a341848a01085d20e28a7629e94d2317841e30683ee32a575b2bf806a056947a2c68a7a29694d617785ee0388ec6)) (q (ReplayFast.packedGroup 6 0x1c9835a159a05e7cb8dee597605f5998ee25984aab59b8a7b3b896691c9cb761598726844494f3b893791c9c3022e6836e0b38b762aa86a628c9f8e7c9894e29e839e38887263998cde8304a7b84296de061909a830a0c63378ada2658e6682b8a6e29e8e1e2528d0e363494f2dd9f8e7c98a322ab82323b896da5528b3e057a0ce3e18f8e0618cc2419909a831894e25fa0ae236a05e85b4aab15993065d48aaa5c18aae08c85d25b5a0ce3e18cc282d6117204a069253cd7a265894d844d3767e3a0fb4de8ee24df60c383e96da830968583ecb463b890925a260af5b08ee25af5f274c28ee24c3583f236983d7b8c1e216684515fbcac67c95533388860a3968e5e29991211c9d09e330909a06183022e6836e159823254ca0ce5fb83022e6836e1e0867a17082ce1c08e8e49d87255fbc232833970554ccaae54c87820b385c21c08e8e19e8726010a18a83e472717086420f89fba1c99ee218255331e085c219e86425fb87ea082822a0fb953282b8609842d54e27d95b9841c036010880a05d896d7c4d05e06181620c4830e2929f11840c2320c460f331783aa357555f1d9955d837cd5214254a728094a5834c29611360b777b9f2e082a0af370a10981ee07a587608b0649b6920bc93620b88da279607b26992d955bc38e55b606b2cf8a197adc8da7ad8979191cb92191549305894914bec16a4be60672dd8b3224d594b2dd822a6528db5817cb76082a0d2287502f40b90c5289c162289602f2dba0792aacb7681e42070858205289e05e292895126cc2be822494b23689b282645673c08eea599a0b62dea06a3ba8352252930e1598e860b39f2e3b08a2626889a65aa968a3808d3a79f94b23c2870a1c185ee1f79d69289cb7a3a18ec27cb8c560b3937e08c8aaa80b96aa2d08b9e42681865538e8605789f60c495ba1cb868a8398a261c1602f37082ce3a18b922de88da2ce89fe5b796ce808c20a77b45673ba83524df823281a930e252a0b658582be159897e26889a65aa968a2368e0279fa09a52c814e35b83063e3822e435e0d655345673ba96160d4937e15996aa2d090b255345673baa0b60d4a06a4c3894a3c08e0258582be4df8232553815e1d9830629f8f8e3d5822e1594e032368b7a3548ec23ae893226ca021159d54e4df94b215985725a280ca070456723689b282ba09a57d952e2df8d6e159494b82d83522dea06a3ba8aaa49d92724df930e5b08232265816225282b62ba82be2e796164268e867cb81864178ec20c4a02e435a05e315872e213968a35b87021c18db23418cda306a03a56e8772553494b058899608c8aaa81983065aa8186215909a214a0c65a296de3808b65215cf8e0619066426885625260d71d98565808cb362cba0220be60672658b422e7909a061905e81960b73ba8ef65c260732d0a0717d5cc1a7a49f5582ccaea2e76067234816281960af2dd883224a456715c845a159608f3e38186419909a253608b057a0ad81ec22a85b606f2dd8a1a2888812082995f657892981ac35a3ba8f02599605b08a989f36d8b3662746ff1bf8315212cc5a212574b0b3974980ac4b27114c370158c360e8602324d828f021828d421d0863f150ef41690ed3e0cf825545fe709187460c453c71d593c57efc73a1d595e95f2c3de5f25fbb0e3838a1be50ff26e90fd7e1cbf23565f7f087a1c17dbcc0a356580b1169d7d4ccc232091933157bc0560e855e7579980a57b5f6b82289297b5d54a15d9309549ded607052c354981624b05f5b11d87097cec2be4e35f1717086067bcc3aa1695eef2d8a1217b4c0b205d5ecb20c8fc97adca6a2ce5e9f0b3971946dc77a46d5e730af80dd79bca9e2d28a196c0c1622349b0177dcc5a20e5def2dea16d37fcdfe3788c193d0cfba3d048832148881666cace6665b030c4a0226c048eb34688e93c1c1563c15daf170857d291c1622348b522e282be1ce8e760c38a423e18a4640f5d7778788fe6d95cc308282f96c0c98a2525a53659991213499a9675cace21689be22e59af26781c5669c9be2168ace837980d602c81657e4a432e288d2058898a6028306290903e3e1599b26f8ba965edeb60ac59773118ce165cc8d2037596f2c2994965ae02284e57231c297221c1595f2cc82f9654c0fe231594b2cd82f9650cbea2fe8ce1118c43e1188451523cbfa2028c06203948d64cc7a21fb592f56b8772550591b0278175643c69e16898cd641c69e63ec5961fd57d3227889a5f458e320f883a7bd807e3138451636e00e20e58cf0d887f5463c2ce2de8e867da87da46358c33158a2562bc20a0ba42030808609627cb6e0be58872fb8c0a357588304a849161dcbe68495867341848d2b9c3820e284f9243c4523369865242c90a2b9890d61aca62299864d619c45210f8c9279b585f2568b39615cdae3a4486321880ea23058476159845616ca5a2ce58572f98c02355584f35e816684e584b612876e1df94dd612d60a1d9954128dcb6e7bc8a35611cc56) (ReplayFast.packedGroup 6 0x2a9dcda6b284ce73d4a4f345848528fcb7a814433b0b0833a534494f65b8ec1251c9a281f89f50c3c3120c38a4a2938af22bd895644c8ed9216cb620d88bb11a6c87a209464b1ae939101acd1a122401b192806a0638726159801a0d4869a57582be216a1e2380947a58fa0c681e966679f894a1db814e35b830e3e3822e83594fd216c01a0d4a05d1a6c352597464b0068352192909a061869a8188ae22169fa655c485b26ca212542469b1c9801a0d495d5192c01a0d4909a061872615995da26c950101ac01a01a89961928ef2848464b0d4963501ac01a0d4806a58d8ef25b0406b00683522168726192a1e201aa0c6251869a87d8ef25b7494757f8ef2574464b058801a0d4885a01aa0c6192869a03d94e22519eca2538ef23bf96e5253d6463b89649251d6923b88efe58a469b1db873a28c9649192c06a8318162006835221687261928a3257f8756574464b03d94e21929eca57f95d23b995f9192d5ea3b8969103dc3120c38a3e82c406b006835242681867c4806a26c9f3a1ce950901ad09a7c4872e428904a061885a0068ae20d487262dd89460938e221a697ce19286527e88e5e32b85f20ab85ee02f80a601a94922bf8a3e7e7865e03d894d289d05e0618a25253dfbe57249474f191b657748873e3a08e4198a3a254485b00683521c9856625188862658859221c566006835258e8ef25b1485b1598352221885a426a0c6538968e3bca1dd251d61a3bc95d9249caaa3bf970d216c1620af9f3a216830d221c1867ce9f12216c73a59b426b09a8019215c15e83547334f1873120cc35a7a745d738985d5096ca9a09646373469881145c6361b885162f08491200cab67d247ab2dea01d0c1c9922bb42573858945090c426448415b2a68255054caa2696401b006937e00688320c08b9a063836e1e98242054815a2d983063e3822e1ea9e7e2528e020538d6e4358b7d1eae1221ea43072b682320afa0620c1814e0589e7e7e99599056c01a1599705054c3022e6818e0db82420068832887815228c815a1eac186426a0c65b7415b08c82be2dd89b281895520c1872e053816254a88da1a9976237b87ea34e8d463af8e5a39f815a3889fa629985d31018651056d1da4758c1a056886625e4153006a21e20c856617496e22cf8151174d94a090caae08c801a20c82be0c08b9a063836e15997521748ada1ea88020c18f860618cc2426824225f89965b7a0ae21686a633788b682d8e59200c14e0589e7e82b47ab1598a325d445d31599752006883228ca0c2426818626c954d090e0c62e78b465b9415342c9555006c8320af83022e6818e0db87a61db85d22498a3200681524d88a962cf823e4d69e7e2528e020538d6e2df830e3e3822e835932908fc76e0af81622658855054c5d20068ada0c08b9a063836e20c892628c876e39e93223e5913a054894a35b8eda38287a9054c152265922e48a86a6334415308c8ada1db82be2dd8a7e48d923a37b8eba3af8d467ea8e1e031ccc6395401b0c08b9a063836e20c85d22498a321db8e7a0af88ee2e2894e45c916a4d8935227c8a962cf89a62a9909286c8a7e42690a2293824208f81864498afa4128eda0c38cf20548802006881e0318885253c76e0af82322ab93223e28f7625389a60328a7e0a0827648d923a195a229253d21248586a65d88dee39a8e5a34e8e7e07848574e3a1b22154927249894d2a9caa60af91e24e349271748ee220c876e39e82be0c08b9a063836e2dd8b8a2ab93223e181863e58cc2426913a49a926e28ca0c25b68ada27c8b3e831903e25f8996233a0ae1a9894a35b8eda3828e5e3998dc23768df2331a06a306881233e8925174c5661749375538caa647845d3538883215993223e3818608b909a57c96d62cfa0c642489965a096ba79f894a380814e35b94aa83585d157cc56657c9ffa5a055f34c88f8a3dd8aae08c80ca09d820a62754e31599751478c9a6058a19920cc72658587264ce8ee21c98b7608c91e28888ada20c961257d99da426a0c657c894a35b94e23e5913a7e995621de8e163b68e6e7e259db06194e383394e120cc83286e9611478caae08c8ee21c9a22288991e647895e2584a21a57d80ca2cfa0c667690a21958f7609da22b082976237b8d3a1838e6a3968dba078622728ca2231c985665834b6737a8b65887c9a65a255f326595f13c1c1523c1621b26995e1445ca5e44562074b68ef24c35523058815e54862032dd9f8d849cc9e517472784987260d48b76159a2023bc9f8e5c162032dd9f8e59761f758d963e265a1e785fa1e55a3d6e27b2968d87ac79e1c061e30888fd5877d6427b29621874e17e42661271c9835284987260d48efe817619b214885585fc9967c4616b0b3a1ad4e1c94e4e161278178ef25c256935898ef25a4570f59a8ef25c3612326596c1845c4d66ae61133878e65842c1e21145bcf3318e6569cda7206a9bcd1c9c7262dd85663bc8efe5c19f8e5c255331a1953182dcdc28454727)))) (q (q (ReplayFast.packedGroup 6 0xde558b3489589693cc7e026a1d9562d58a6a89a9a12e9aa9676dc2270a84ba709510f30f887a5308fa63eb910e4208dca2f38cb964cd932137a02964cdc5612a9c915ffc0e227a556331f968d28dd5b628d956210699de12d99e55d4c07e8284df737d8e5928dca3656d55bb3e790d556dd5b670884da71155b712d84ae709559732ea1420354a375658a3656d9c5d28dd59628d9c42567c5f60ba4a375588a3656590f2713841e7148c2621e8e3e0ba85ea0fb9c3e56e9c2d565ca3643c84b656d9c8612d956210782ea5679c9a72385ea17d83ee30e887a71a959670c95bb1868c7e87ba1d632e4a3728d95b718082e956cc4163964a3708a8a35567c5f610795965678e3e71784b6726559f71484b6723559771084b671c558b5629c5612d9c91562c4e612f9c4555fd57271f8e42729557338e8e3671e5563558957213384a271155736a8849e6a6556370e9a9e12d9c6140bd02e32f552b3008d6544dcace26f913682654cb2b6a0154f3cada3888696813421b0868fd5242c13234989094cbc85226489514b2ce7e80251cf2dc8d528144bbb337970d0d3cad20d38bb9425cb6a2ce50272dc9eb53b3c9b2268a07d1f4c4d668e47371f49026688430756e94ca55c952a4f38ef253295720c199da2cd97521cd95b50c1d5a23b392ca64c8a8229b8a625d495b62de94ca55c91ce4748306053816256590963bb80e22ea95b24cb89be387823255f90aa7cb95626888f8a3dd926a1959ca13b3d75256d94ca55c835e69343075689a5a0d783564b2932e0c1958a53295721d582320c48f8e3d590663e28f763e18b8664c8a625d495b62de8eee2ea95b225f9c4a55f89be56588d284e8ece5ffa0e25679e725585c4b032926a1f381c10c1d4ca55c875608c831264c8e0a2989e76099957e5658ab60c15a5b69695a154adc4a568834269643370cd9529728cdee3ae8e6a540a0be396593364c95a2712d4ca55c8ef256e59335d495b664c8dee56c94ca55c8eee56e5a5b69695b964cd5ba532957264c99d9696d75256d94ca55c9a4f68299db3bb95b164ccad2809585f2058d26728575353295723b995b9532d4ca67695b5532d4ca4b2835a627975256c97ba1a999315d4d75261795a15d4d4ca64392c9532d89e4f39f7e4cb95ba5d48f8a3dd94c95d4c23269654cb7df932e53295a22d88362810957e0328bb22a4975262793ce08c82760829eee1e854cb5d4989e1e899da56d9f7e4cb95ba62793ce08c94ca83381864269236562826a5ee550b15a95095d4d89e4f39f7e4cb87a669395b268695a2712826a5d487ed712da4e56c9a1a56895ba62793ce7df932e08c958a48d909a0619a5b83394c9693d5ba3ba99ea56859db67695b967ac36264e59db3b88ede5689a1a56c594b0d890e964ec69e1fb589f0cb95a256e8ee256d98832dea161617ceea56e58031da8d7a39e8ed95d4c6961ad95715c3cada23156e72588d95253cb7a25356e30e38386190469b30986995b1cbce0f5400b3208cf615080095a4c3360ca568f0f4a1d632c42ab1a982a92aacaaa3bd966157bcefa499503330085d9051d03205154db12f9cad531cbde7e154c330f95ed4ebd4da4eb875e53146d71b5853a18894c1591cd7a52143230c8985d58ec0ca6004dab58ea11a36a9d4d58edcd273d84a672e55fb2b18b6a32242ab2b8821e57e82aa399561b0829e8947bce4238e9e41447e1ca3ae415b26788160564f5f0c791ed20ac052308887a285882a40b8cb9294c52a361468f2148aba2948f5e3908f2649a432f2d8a16107fc2d60cb8af608981fe0bd811e2c3468311d80490e7c7821a9911e38885c20e7868e3998df20b38c921a055ff1e1833e1fb55fb1a9835242b84361fd46db39d87121b655f33889a4d576cb6257655df2d88ad2576c3422ec552b0929529566c3b27a5552b08786ae7a34c8b3af8e5a3978c8a7ea548b2de9489542c6561fd550337c8c4639654e31608fe23eea23d347ca022818b222c98d1d524e05e593544b3138845511c4963574be32f88d8d45cccee72086c61b59c4545ad16a45c4cef1b186ce712446f33b846d045c1160e8542f50b94323b794354f1e17686484e612e9aad435cc2a0e8437b18690d5002c3d200283794e3c2460c4526b2ad9f5d48dcb422689f2148ac8ee28388164f999e9478c2260be427309c8259083c1f608348bf46d88be27a51d721788c146dcada2b489e9238c8e225e517359796ea3bc970545ad16a5998eea593516b3bb8f025bc51235128ee25114f5b047849106fcf5a06f40a7114844202983e9435df02436a1ee2f385b942ccef63b796f1428d93a38e999d424c2be091875e0c5505f0d790e92bbc09201381920344aa72bb8aa540fcd161234d1b25f8a7d33ccb960b094a5334cd0633f87052f0c96a25c886a05d4b67043813d2d1c09a14983d12bdc2c20cc4aef2bb8af613084c66db4af72bb9b32136a1a92bbc4de13884ca6c74aa72a98aee6ac84e686a4aef134a115) (ReplayFast.packedGroup 6 0x9292650dac36a274514f3b7925d3cccede4894aff3bd8f31092c24a2b7d78a494424b2bf83622d8a0422b7824a45f8e421a7830248b880600a804200d975a71d817a0419b96678816221e914d45fcafe0378ade0d88b62810994245f830248b804200d9ca617f975a05e9b9e058816a450517f0d8869e55c515748e8dc649b424b2bf97462b783022bf922e30180422fe803605e8d8a0929f7a45581620d494766e851574559165092c6c20118c0e17683521a8821e09251573ba915545ec69e63351634e98ede4694f333ba9285346c69e5d64adf2bf8ade2d8a1624654af705991812b7d1962bf869e69586c20118c0e176804200d975a05f975a0cf9a562bd978a472925e2b7915533cc9e67da4b3f19692692bfd20203792663bb927508fceee3be9285040cabe28b40fb2b686b681340df33c810248b927634680de03e91621b08f3245e8aae2bf8a32466923e2cf823d3ccc6c2201a1ba45d923a2ab8b3e08f91961a98c0e0119a560cf85da3cc4aff3018c0e3a48afe4885163346914b3b8927503ec0fa48040df03e9202346922e0408cf249d8b42234899639e8b8245d8aae7c8823e42791963b8926e39d80de0ad8b7a0cf82f53f2da566274cef7208cee71b4adf063922e30180422fe803609f816635e8d9e05f83ea2b74d1b346925133cc0fa480915e2f6c6a65d64aff2dd8cf12b7dbd66f8861a6ee4a7f3b89161263c32a091d39e4f14103091810208783521ae86c20118c0e18585da092c2a6181841a1fd4247040917e34680fa48b804200d914a091918a092947d091d1fa26588060af82461d78a7e3f291f5040d17e2b88d1a1b0922e30180422fe80360c18afe097817a1248d9e04089e62f6925226389964ba41030408cde2b74bdb66397e262e854e2f6517f03e9746480508f3b8920d290c2322904d1b03e9a1a48040fb34680fa038917503ec0fa49443373b9925903ec33603e8ef246740fb4238efe1ce82be3bc80fa4908a7e09191da3d3928503ed22e25f898e265921603e915d423cd1a3bc917d0cdcef2346833645f4d1b3468ef249d4d1b34695de4944e77201923a86e926d346d22e52b919e3468efe48b92526888f8e3d58f8a3dd8f860af8e762e08ad27ff908e25f94aa23480de48c54ab45794aa4869e7648552332918a324bf4d1b52c9a22061909a0af873a08c922e52b880653b926e86e9232497951a4868b7a201a1ba203923a3468929546c98671554ef48b94ae4a194b200d80422b4908e05e873a48b94ae1e986c245981627e9879647686aa1969bdd52cd22e46794af3bc8e7a4659a220af8f863e28f8e3dd8f564948ee62e088062b49ffe423897e49b915e86e94aa48e921679d997248654ab08c81627125243201924286e9285525c0ca48554872e582d652954832e387b151fc17e5a4547b64c99d9179c346179425f3888b9609797dd2c6cb262c68a8d516cd063c253a34c38b9f51081625b041bf06f8b9d4e5c54a53b52af4ab89265be53271ce96154abd6fe59c8ef6596522b08c9cd9469cef64974ff31fa87f6072868f0c7991909fc33e09f95365538ee209f953655291a655191be46e868d1e2c2c2534468f1a99ca109fc27e2b399fa552922a4ab427f543954e4c989f23fc878a2e183064ae8e1668695463b7954a0d98b5e4ca8bb608e80ca198897e09f951226d868e547427f032961a09f532743a952d09fca9a09f82593e4cf92550953a3b7953d4b2c69e1fd52af686954548acede55351a73ba954d3fcc69e0d195193e4cf923b88ff13e4d5563bd95590ddc37632090bd3cccdee3cc8e5938cc43e83b84511fccb7219145e70b58e861e183321fb87021c185e61fc4ab32b49fa5254cde24b248cb1aa844d20ec8167b9432b3e4832a46994b23bb947a55f947d0cad1a638b9c7a3e49c8652c91a63bb947a3b78ab20ca8f920388b622ed932643a886e71f92ae52594ae52180ca63389b66369482205922a20e84363909c9d0cacf9203888ca0ca9325232cf922d8897e26488ca2ed432b0ca895251e92ae2acd90e3e4495371791a5232d1a63e483620d788ca51e432b4698f92222832a0d083624e8488b0328ab208ca0463909e410cacf9243a80ca2148b824698ab238b832a418904a2228e324e5949671e89f251e8f1e695823a0c1432b21493963e48b622ec8a660ca814e254945a24f964652c53a351e8eee4e851a752a94b23e48ad2216947a3b991a652b5e732ad9f45790c162264885208ca00249a557f2b3885920edc76827883a313957d736cab6032a04572ec31e06058772688a7d22cc8b227a4f933e4a0c9515c35a1fd51af39f945661d4f933e491a771f91a646b9ca1251cb42251469b016869955bc21e55b5caf2738931447dd1a6f2853e75345e7179911d726df667a287a117fc5fe0ba5c870d89479056cb4a056427f684827d71fc6aa1a7947a71ed4aa717ceee52c5c572d08b9d713ccfa7fa5c2353f95363bc954d696c26e01480d50dec1f6)) (q (ReplayFast.packedGroup 6 0x5d429738b92ae39d8eea29e424f3d780f6257828a093829618b844a18e863e2c642970c781d603d8b0a1f78a622998ba60db86920a78c8e1e6424f03d831e075801e1f78f5e02783560a8831e0758f5e1f7801e03d809e0d58296093842e2c282ad0d5c36e26f8105088ca9a7dc403f0c787de1e682ce1e78f5e03d895a25781d67dd828a0078b920d589fe2db8d9e2ce8e861ba82220db8abe26f85a680e862e3898a8e28b826218e8176041803e5668449389ce265978acb5c186333b9970118bc62e18c8b19088cb6e09382222b28b1a18c82ad221ce7622143570d58bcb03d831e1f781d60db8ba63d789b61e685a61e7828a17083aa19f857e2f28f7e3a398453dfc7de07585a60c78f7d0d5c31e1f7879e0a283567e891693dfc50a3df8dc70479ed1221d66e47c966903dc7de075831e1cb814e22180f60db8b627ff8baa2b38dc64fc92de4d1962208c83123e28f7679c820a85b8799371c31e1f788861e6879e2498fd20c787de1e681d603d836e2d88baa2b397362218dc63b792e2541934a58982328338f8a3dd8fe679c4dc7592934e4b9967258a8dc608c8b4e03281523f9c20a85b4fd34fe8ede4fd40f70c787de221879a1e7835603d93fa4fa8ee224993f529ecede59540f70d588861f7814e1cb831e15a81d63d7801e0a2879a1e79fa203d85665968ede59589271708bc903dd66e4fc92de0d596521c9963229e89a237080f607080be24996424f58aca69049275b3820a77b892529edf2e29e4f7f1f781d6169828a142868e1124e8f3898e65221c1d60c787de3d7879a1e788863df836e2d88baa2978a6229985c21939ed20489eb225a8e8e3f44c8f00786ea3234f7f0c787de1e7879a170831e1f7879a1e78bca0d5828a7e88e774ab8ef23bb8ee65bd42af00782ae3df9919323c64e3df9ed1312c11e05d4bcb0b38e8628fa1ca1c248871f7831e5c545d72dd89310b9d61e26792d900cc03200e81750a2c7de0c7879a22182e20b987de075843216984060c78f5e2e4879e0a2838a04786f21b8847a05d94a602b864e3128bc90a2c31e1f7879e3f988860b882e6075841e10c85a61018f5e2e4850a3118fea175836e0a2908e2ce8e761ba8c8e2a0864d423ca6e29a97ce25a908e27a8cde45a508f2818a0235081e245a45d70b882e61f785d62c99721175c7de10785a61428c462e48b3a39d89b632385d62f0886600f9e913fac31e1f782e22cb9721312c4323124fe71f781d610785a63218d8e5178fe9221c31e07587de10c879a221879d3dfc02e00f80421974e772ce9efe3a18799323c94a1f785a62e4896a26d836e0a7828a2a38c8e3899ebd312cc4a15f4e27388879d367c6f24e64d376dc9cfa1389e452f2ce262f24baf4b0815e4be4b971cc93ad2bfc04e34d468f047868d179c0421794a7f13c8fe51a8c6a255b45d720385d5143c26214349c75238045261c9c601148eb04a88e901ac12a01a490f52e8045240e10a24348871e09f151f9d7d263847b32d28901179c03e82945d78418045143c0ea5f2434f44c932d0d2ce1e324939103dcf523d5818642980f50d1ce8a17543372a9850e0ca43331ef8f7d035c26e035430f04481450b5c9864bc425f0979d3e14d9bb5097c52a1499c05095c4d6095852a1499a79095dae614d9a61092dada6cd855a69a423f7479de61569bd1062c18a70d851e70b418b14a85127164047062804608f82562bf423f08f8256092804508fd1820d88b62859418b0958046062825608f8045095c2562b78045095d482460424b4539259062d20a037cede4834047499825e68682560378046461825e467918a2e387b23b99199011c18a0119201062d266686825d011d276499825e2e380460378ee606287b249b418b2b49fa647a404700a80460108036605825e2e380de06291b247187b23b991c1062d22e05a87a600d8bfa0108256062922e3018d9e1e7824a49d425f0c39251095c33649995de0c391fa0cf830e03791de1e182d6095804200d817e0cc42570c39266037833609591de47e87860d185a21ad87e5095d2762b4834a2eb80de48b8c062fe8d8a486825e51b91be09591e5097c97e0d342570d29a0a2b4825e09589d60d3c34e480425747488061dd92160958e6e39c94864828b561e1923e2059e4d0cdd26657780de0c392762e591de1ec83350c3d27603791e6221830e3b88ef248085e649b430f469921a48b919649d89860c391bd221d1a64998a7e2214af71d88329221cb9a2788036010817a48b88863018bfa3628af62659c024658e7649d4a7f4238a7e460508f4608b961ec908d44fcada2304a7f01080361e1833e05fa155221c0de45191662218b961ec8a7d221d15248b8986459913e450830f05a8d7a1df88860c34e772658ee23b5a1e639d4af70588af5469d266460880e28091a65ea908e1a995fd469d182469872646551a77a7918303791e545fd2763bc9201423d08e3bc8efe4a1508f4239209092cd7a1dd9bfd037c0de) (ReplayFast.packedGroup 6 0xe4ceaa5cb40d740e8f4a0524003035988e6289766133800260b813f0ea8329035c00260b83aa04f9726000982e0e486025fe80520fb8416107986262698be0258c7e0f298b221e80d63ca9f020f5861a17b98950f2c096000982e18097fa01489fe405886e17b80d618b98950e4c13e000982e27f8a6a29598d20e483ee105841e618989a62f8c2238f83ca43c9016231891a62898c65d984e60ca43cb62f8c7e5c98096000982e62c887a32e90c27c083d618685ea6254393000982e0e48416626439304f97265fe8052000982e27f826e0fb841e61898be0258c7e3088e3e20a98b2405886e56542372ca8b020be413f000841a60b402731f8b45000c7ae0e484fa000989a10b8025033c07e21240270338026623800210c9899033c0266239726015800262698be30a87c23eb908204f887e62d883e31f80cd04fd8be5c980561f08fae4208c2a04f98b608d8a6104fc13e5c981ae5d942375c980561f08faa3cd82365f08aee5d9423762f813e06383ca1eb839229a8a56258a13e27988c2246850904fd72601587c23ea8f363d1802662383ca1eb8496000989a10398b611198ca08d886e5d9850223b813e04397c20779471140c86e18f89e9111c002626972601580266238c2a1f08faa3cd8fae420840e62d8c7220f440f21f82370348096033c3fe61840275c98056000989a1f08f9a3eb9f0242080ce62d80266328956618840e62f8c2a21f8729009d72603398b606d80561f08f9e3f78fae4208faa41a8f361eb84965c489ee00998be21f823632f8f0216440275c980ce62d81b601587c23ea8f3627f8c8611186520e180266188096034886e21d944a62c444715a89a9033d72601587c23e78fde15a80ce22198be11197c206785022699861140c7ae12585261614447033844621b83ca25889ae27944475c9856a033888611198bd033d72601587c23ea8f3615a87ae0e480ce5f0976614081aa03480966188a2e36498be5c9844725798c90f2d726015839222a988e1f08faa3cd89260f298be22180ce5f08a2e1114a631ca98c928bc7ae12583925d98502364a15e63248871eb8392221850126bc1da60143cb62389ae01587c23ea8f36000989a103986202583ca03449af21b988e000989a25798ca32189aa1aa997526ac7ae0e484fd269c0021039899257c0561f08f9a7c0800262689561039861255c52a88349272c08a562ea423706d805630a887e0338cb632f89aa03480da26b8c7231e8c762ae88d208d8f1e418895522ad726000989a10c83fe62f986231f80561f08fae4208c2a2c08a5620f8ba9221c9fe21b887a62c891a77d483f2c98a0627f8b0232d8cb246a886e21e8e2e63498b2318a09e381891a3b047c31eb84960e542970a588851ebd8a20ca84da5d946532818a02311a0a90f2c1aa5d94003000988e62884c20e484fa0ca4003628800261883862818a020f298ca32784025c9865233e8c1a3118c5631698be63498b238f8e9e44346530e498a21eb892518fc1ea60143cb000986210084065c998be0158c2a31c90d63eb908242e40cf024819e03440731408329000c00227f83ca3ea8f3601c8c4230f8c2a62c98d262f88aa5d99726018809619480d2033886e09b828e5fe40735d983ca3e9900662887c2634807218587c638e866d01cc07200083ca3e69f023e998a20e48a0a28184da18f989617686c23f3883d1f0c39200083ca3e69f0201c98a2136863e1f0989520fc7c61c647c32ca8b0217c82f918fc61a18f97fa2ca89fe2c082f6087883e13e988e1f08b7d20fc03e5f0809a10d9fce62f463f2ca8b0273040730f2863e62c80723ea8f363d180020f186565c9809619480d2601972621d98b619480720e489fe62884da10f81ea00f92fe5f088162d9463f3eb90823ea8f363d180020e489fe5d9806218f98a2136895e5c9809619480d221b883e23b8149257c9fe22a98be31f895e16d886e32d45b72c889fe2c085b5257c9fe227883e24689271428329194c192194463f000807e02197265fe809609b863e2bf865306a97c2601803e62345b77da883d000c0023ed8f9e0f2d7660f284da628400362a861e27f85b64368f9a0009fce0f598be2ef83a201c805662c88aa5c9400327f800202583a2435972631098be22a98b116dd8a262a861e29b865629c83c61948b2a2c98a06282870617698961b1846a16d800e5b147af13784aa6314693295985918fc05609b94fa0e8463b4218d8518bc37a3ca44cb1279b6d126c49a1329aea12e9b1d132c4e612f9d4d126db3275884b677543b30ec84c613584a273243b30ec9aca1269b090ecc4a61329aad091c602091435723f997d0abcbde2f8424f23e998103dc9a659d403f0c787de1e7824e3d78b9203d895a00f8ba20c787de1e682ae0388bc90abc9fe1eb403f0c787de1e6892600f428b27f982900fc7de0a5803d093c31e1f7879a09383820a2831e07580f67dd8f5e257a03a0a787de7a483b2169429f00d8042))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,10505161318356519),(4,14315832778760),(6,7223873149877777),(7,21244223109),(9,20217631886863),(12,21245010063),(15,25682068111),(17,105667),(23,32936921749),(26,53303467),(28,16241463478316),(29,7047339814490758),(40,12528190827145),(41,8178604548120740),(49,8777846451187913),(51,16315023723145),(53,11440149518883332),(54,18151611834377),(55,13426100597312),(56,115353),(57,6836921314120841),(60,32126884011),(61,7191368841861137),(62,33484804801),(64,59091651),(69,3912342493732356),(79,84524),(81,11440149518095364),(84,2092913033848825864),(86,2093335253306581512),(91,114353),(92,1922197484753781599876),(96,27690344591),(97,211743),(98,8385585190298159),(110,14956658958014472),(111,896327513966534466572),(120,8777570231616674),(126,14675322630318099),(127,3501491213863829141),(128,8601641915870372),(129,93843),(131,18973426985476),(132,18995169469444),(134,4566418394878383238),(136,11970670339856969),(139,217903),(141,108180),(143,2199420146695682416687),(144,8671391777107093),(145,16867991824941),(146,4293630721249009164),(147,4258835430657787917),(148,16798722586636),(149,4293277223831756333),(150,23376050819604),(151,4295741783590068783),(153,30255718093),(154,7223873141223953),(156,1533938094001367048),(158,9857679023157780),(159,25954172462),(161,31854777994),(162,17209721459866),(163,32935873173),(165,33887994048),(167,26213949583),(169,12665898739848),(170,33470890137),(171,122597),(172,7826077119501962),(180,23932512403),(181,7257889295342096),(182,6838640511356036),(185,7050087905925696),(186,82068),(187,15144767796357),(188,55932576),(191,13353362465417),(193,93238),(194,19662099985430),(195,11440149525961220),(196,19662099983374),(197,10066995192540174),(200,1182643179880373492203151),(201,6730611074864262),(202,88108),(203,59081375),(204,20905635635756),(205,61956260),(206,66403985),(209,32812922551),(210,17142202322585),(211,13483184274809358),(213,3808369918563359245),(217,34016166553),(218,30252827281),(220,39209687077),(221,7335878853892539431),(222,13690644608068105),(228,7433265167522312),(229,39203129860),(230,39217813541),(231,8774266181742242),(232,39217809924),(233,20080191621636),(236,16240656540205),(239,21035958691349),(243,20217230548007),(244,20217228447238),(245,20217230544390),(246,10351222040579590),(249,4439682292277390471),(250,30917873286),(279,4042479850026181135),(280,6486455074496136),(281,59088529),(282,21035958691346),(283,10492441101620746),(284,10492234943714826),(288,25009673866),(289,31455795371),(290,31452124810),(291,16105367230090),(292,31455794826),(294,16241463418925),(306,8310940104939020),(323,27025808519),(325,25682597543),(345,21640823327),(351,32797451437),(363,4829407945452687876),(364,21043475932690),(365,14527779408516),(366,21043474884114),(367,16448427742887),(369,4258305194801273417),(370,39605783053),(372,4439753073473970838),(373,31730014922),(374,16655125669522),(377,27553502854),(383,64320160),(394,13219823701662),(396,17350627487809),(397,53310635),(398,10387031881980974),(400,13081444705446),(401,8811239547181722),(402,17144228184729),(407,7753915220167812),(416,1792708966340283141252),(419,6731987746365065),(420,17209454072986),(422,22279223282185),(424,50677401),(437,6556808622396967),(438,5660923447027194394),(446,25550480554),(447,13479879285156878),(455,65126446),(457,14112633700895),(460,12806291751487),(461,600638190227451559449),(466,58784302),(472,29976774701),(482,66404511),(490,8916930101606060),(492,1948551218563944980),(500,4256187252598905352),(505,7473476685623472),(508,8918854247750298),(511,3701241504894470),(512,1551520861901215186039304),(521,11406618723912196),(523,4259294493437692048),(524,27565323921),(525,4403868042440053420),(526,1549749397164411139404305),(528,15695473642116),(529,15696547383940),(533,5444222691562503697),(534,59093185),(536,15971962423431),(544,1876493624795238932),(546,2182562408059122193),(548,4439755275991616150),(552,59085457),(556,8213379964543113),(559,2300806873320189403272),(562,17142334442632),(565,15208048386696754),(568,16386830994574),(569,2198916836179791387780),(570,27702433451),(576,1159216066543669386232968),(578,5985183859569875473),(579,31734471363),(584,4511953607518947994),(587,31858448555),(590,201485),(593,1750498178957590033),(594,31998188233),(595,66443412),(596,66447031),(597,20218437193225),(602,16383207118022),(603,14321487285390),(604,16383207117966),(605,66431675),(606,16383071587470),(609,59082385),(611,31720559780),(620,19661701529105),(625,99982),(628,30252810385),(637,19661164658193),(638,8741145934869076),(646,11970670340647492),(647,11969020535539732),(648,11970670340647444),(649,14538715573272081),(650,34022477977),(652,127701),(653,14041632233997),(655,66443451),(656,1126911498020117295633),(657,2254584679219609105),(659,33737496747),(660,6597182617747481127),(669,17415879103675),(671,33885083301),(674,1197013590535555301868706),(681,31721605165),(682,17350644515392),(684,34022474423),(688,7046783062809104),(690,33887940673),(693,6677218756628),(695,58820217),(697,46226083),(699,18151609473545),(701,29976778916),(702,7444245549811274778),(703,18145167022601),(707,29712021162),(710,17281662946454),(719,5046604515971968017),(729,4830535838628321796),(741,6768205732806190),(743,14177451647503),(746,30256771280),(747,8880637338467855),(748,30256771232),(749,30256767136),(750,17139119787144),(752,4294759446736347274),(756,6561611423455139883),(757,33999107220),(758,65372817),(781,39220169225),(786,11772274744966),(802,1197059743353617554960546),(815,48349893192),(816,213845),(820,16318107055770),(821,8777846450663608),(822,8530729728574626),(827,6697285622725691),(828,1059843060325487896240260),(835,8425243860378778),(838,98961),(839,4295746193206367394),(842,12815647313023564),(845,8390120394225709),(856,33885100204),(858,7155734524663464994),(869,122574),(870,32126883466),(871,4006951489216804523),(872,17349448419500),(874,8315629300906029),(877,66450645),(879,17212950832818),(881,11773486375055),(893,33481140920),(895,8918513877615778),(896,34011454125),(908,6486455074492550),(918,33484296376),(922,66450676),(942,66447596),(946,10774465837557287),(947,896327513761860304401),(950,13449173917031486),(961,3589081871039508782596),(962,31452124815),(963,201515),(964,203625),(965,10351841726713381),(966,16798873380017),(967,7588219999861902358),(968,208749),(969,221977),(972,14044978541132),(973,207625),(975,17144231334584),(976,151309),(979,34022452889),(981,217873),(982,31455794831),(985,201493),(986,203541),(989,215833),(992,24266312269337),(996,33887993902),(997,221983),(999,201509),(1000,203557),(1004,33484280503),(1006,203559),(1010,50675254),(1013,34022468244),(1019,203571),(1020,6803251856741513),(1022,215863),(1023,16311526971047),(1024,17419644291804),(1025,204601),(1027,213819),(1029,28506688165),(1031,4511425704497862283),(1032,213837),(1033,2338025114115746641038),(1034,6362500855786379272),(1035,43652272712),(1036,16174089332370),(1037,191301),(1039,17273598334602),(1042,215881),(1043,217929),(1044,199535),(1045,4273499685822697996),(1046,201581),(1047,59091601),(1049,217935),(1052,8883537141147848),(1055,7444104811786046486),(1056,208745),(1057,188199),(1058,12530075127439),(1060,19661703626254),(1061,4566454200288515226),(1064,8600958076514920),(1066,4566420599288202402),(1067,50672264),(1068,58784377),(1069,62773927),(1070,24753131276345),(1071,7335878509758284834),(1074,12674428250409017),(1077,39219120644),(1078,199475),(1079,6838365632402564),(1080,201523),(1081,156453),(1082,59091616),(1083,188269),(1084,28507736741),(1085,16040145817797),(1086,2310120247737570400922),(1087,14252498297486),(1088,26946637683756),(1089,191337),(1090,203637),(1092,15695473642133),(1093,33481133752),(1094,33484280504),(1095,3176526907431739439),(1096,8883525434524190),(1097,211839),(1098,3027448872040131490312),(1099,6903672856501586966),(1101,32002907849),(1103,8776878598490248),(1106,51182177),(1109,17345813475957),(1112,33881687673),(1114,65126592),(1116,13079559566899),(1118,59081392),(1119,51216481),(1123,34007774905),(1128,16317984118956),(1131,17418840562348),(1133,17140329846928),(1139,34010920621),(1141,8178677567555720),(1144,57750661),(1147,16798722586681),(1162,1876317633397928465),(1165,24202295128593),(1178,9856648229432337),(1193,63823590),(1194,62773993),(1196,34007774903),(1202,50684064),(1223,32123213450),(1224,19670831480345),(1225,12798751178271),(1228,8878989144768023),(1249,17337741787672),(1250,32123213455),(1251,19662106279438),(1252,17144228180121),(1253,6552966777304107),(1256,14177456421903),(1264,2301059428187762159778),(1267,65376951),(1268,8738252460667415),(1273,14595962014368),(1286,2328006287038678049295),(1287,33881651265),(1291,8883534302855198),(1297,16317982808109),(1299,66447515),(1300,33739319441),(1301,25952346257),(1302,31854777999),(1303,62770347),(1304,29130286),(1305,14316511207469),(1306,8776950407862416),(1310,16240656597037),(1314,66443419),(1316,33881686080),(1317,13770074366473),(1319,32808217284),(1320,34011449019),(1325,31733160643),(1327,14044990863981),(1328,39222266377),(1329,33885114028),(1330,8776878597959816),(1331,8738530569809983),(1332,66404506),(1333,31733925933),(1334,1626381703966952278029),(1336,2001853407806115343),(1337,12806291783231),(1338,66447520),(1340,16317580155052),(1341,10313970974198788),(1344,33482459832),(1346,25945993777),(1352,8739896604500495),(1353,10103418794548232),(1354,8883192468707500),(1356,17143946896533),(1364,19662107328025),(1367,1774244517161117179423),(1368,4229353629568518),(1369,8597104265027629),(1373,20150940388452),(1375,59085505),(1378,22859012653),(1383,48581280),(1388,17143959741093),(1389,11704364718605),(1390,52775111172),(1398,59093151),(1401,2328115997152212191802),(1403,33337178689),(1404,17136700190358),(1406,2338007311236588990626),(1407,25953136799),(1422,2182315153502777873),(1443,2165429203027643910),(1464,25549696675),(1465,62759567),(1475,8776879538801800),(1478,53821594),(1480,8809312305101978),(1482,20217631100425),(1485,59091664),(1486,33604335282),(1490,65631907),(1492,16313948932745),(1496,66450156),(1505,4439155489700871180),(1506,51180129),(1508,33887993976),(1511,2199205137617264938126),(1513,8317005546682424),(1516,34022474448),(1517,25009673871),(1518,66418336),(1519,6556962062936210),(1521,1996074744839839223940),(1529,8316592448919611),(1531,17143954774676),(1532,4257602202076471341),(1535,14389803561616),(1536,13449173369910831),(1538,1755761321939948297773),(1539,15973171958408),(1540,4295322396969738382),(1544,10066997341336081),(1545,4902734380209545740),(1550,4566490343100471972),(1551,16383072345223),(1553,8883537142196428),(1554,15418152484383),(1555,6021283025603812881),(1557,17351061132474),(1559,2180252260906483094061),(1561,16311525660298),(1562,14936870577318),(1565,896201024909645196305),(1568,66421407),(1569,31863167139),(1579,81941),(1584,16868134970027),(1587,30249676976),(1590,17414535352517),(1598,25952344736),(1601,50682528),(1603,59081361),(1606,10877042234505),(1611,7893823229296159),(1614,50691232),(1618,59091649),(1620,8177645701663889),(1623,15146256009364),(1626,10105484690102798),(1627,128660),(1628,7516303142908893722),(1630,4511425704489997978),(1638,30256766665),(1641,4187377981426866377),(1643,4902630614198654984),(1649,8142874722520726),(1653,15489718126728),(1658,59081406),(1659,17144231340728),(1662,34016178336),(1668,174873),(1670,65389249),(1672,19662509981209),(1673,8597649458778632),(1681,204595),(1683,3701240692755983),(1684,8601232952322093),(1685,50687647),(1686,9293629689696774),(1692,3753197108367465481),(1728,1425851497592925201),(1742,4401716971380695085),(1779,8777844702417592),(1800,58818606),(1811,17350254254764),(1830,8914934680862868),(1832,17419498778786),(1835,8318657665536657),(1838,14181890072719),(1845,8174890991516205),(1882,23666968621),(1885,7331833062660668),(1899,16792699367085),(1915,66418324),(1917,16315023724741),(1921,2254761083836634001429),(1936,2784589441151505),(1941,20079520533005),(1942,34021161147),(1943,25543392918),(1944,13287999749782),(1945,4566173758381447842),(1946,4566173758384342178),(1947,11971017158466116),(1948,9856644067895313),(1949,59087561),(1950,30253355662),(1951,27836912270),(1952,31186830984),(1953,13353362459780),(1954,34007760532),(1956,8847113526539938),(1957,2125489689979423114394),(1958,33733826186),(1959,53835424),(1960,32138435755),(1961,66450668),(1962,25550483114),(1963,31858448015),(1964,17209454042763),(1966,17209454057099),(1968,8739484307071497),(1969,17350624860777),(1971,14183645126737),(1972,11497396838026),(1973,17336668029489),(1974,8354875116201114),(1975,27295045803),(1976,603190032627275552990503560),(1978,9436912354597380),(1980,25816287888),(1981,27432946341),(1982,199467),(1984,199463),(1985,4439367835568381575),(1986,17144223945273),(1987,34022746337),(1988,14536653850295825),(1990,15146121791633),(1991,27836909713),(1992,24202299088921),(1993,33860665872),(1994,4293623424367744527),(1995,66447547),(1996,8777913827689634),(1997,1803695023931531268),(1999,33484271767),(2000,59089056),(2003,7047339142091398),(2004,34021172956),(2005,566865534806481813436712090),(2006,8808967500543115),(2008,33999107225),(2010,3970641080187719812),(2011,17349177596067),(2013,16452047937679),(2015,98969),(2016,29712807607),(2019,34022471867),(2020,11979542804607061),(2021,4367839247170372770),(2022,32797451427),(2024,33481125529),(2026,8918925657080994),(2027,66441957),(2028,14818675486108680),(2029,17419512426680),(2030,49903267),(2032,161567),(2033,16247379041997),(2034,19662106279450),(2035,20217633197574),(2036,34016174240),(2037,16383207119558),(2038,16863704746628),(2039,21525329923172),(2040,65389201),(2041,19662508932622),(2042,17350253728940),(2043,14595962014345),(2044,4566243645827679394),(2045,14321487286926),(2047,65389264),(2049,285751209015182340887686158),(2050,33618519735),(2051,66439877),(2052,33484820696),(2054,66450152),(2056,66418197),(2059,109243),(2060,7047339143139972),(2061,34022478008),(2062,16386434632887),(2063,17280321821380),(2064,30256763552),(2066,59064474),(2068,34019063995),(2069,16455824414892),(2070,129749),(2073,31729223835),(2075,6132227945704501333),(2076,24202298038801),(2077,17131724417160),(2080,17418838718651),(2081,32125832847),(2082,8169929207717385),(2084,16864778488452),(2085,16247379040923),(2086,16383207118025),(2088,16313948932740),(2094,3753896878814827068),(2099,10071464107322385),(2100,4185826495614497429),(2102,15968868846728),(2103,17413587686564),(2104,66450107),(2105,13288006053552),(2106,3500820990655270020),(2108,31871047845),(2109,31726066340),(2110,33862763032),(2111,8310943866968593),(2112,19662099984910),(2115,15421656855129),(2116,17142348886200),(2119,150285),(2121,62740135),(2122,33860678160),(2123,33875358280),(2124,20432863768),(2125,6196578976277004),(2128,185097),(2129,970295055904879676420),(2130,1893767016478941188),(2131,34022726317),(2132,50691217),(2134,185125),(2136,57770655),(2137,57767584),(2138,53835412),(2139,57767572),(2140,7614145052117177),(2142,5992634740136460),(2143,14537822081400337),(2144,12660651620364),(2145,50691248),(2146,50691245),(2147,11084677324422),(2149,17416687291012),(2151,31863166629),(2152,31326309001),(2153,8319617181243044),(2155,53818516),(2157,17144229513944),(2158,34022468292),(2159,14183645102673),(2160,50672276),(2161,14389802781321),(2162,31856088719),(2163,1804118820294498826),(2164,12426759756070417),(2170,4510367901828070554),(2171,20217230544393),(2172,32126883471),(2174,17347406264441),(2175,2236333553466789681826),(2176,34022464187),(2177,25807602192),(2178,122591),(2179,20218436406793),(2181,10351223251426343),(2187,15968868846756),(2191,39489129999),(2193,2272414842542296218774)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s25671,get4 s25671 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s25671 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xec919e5979e3a3909dfd4c9c35e45a4aab2aa964d4bec0ae05e52e717e8eb94b8c5663ba94414b7d3024c18eea4c352c35e490b342ca1fa5c252af4c293023bd93054a9ca5e39552876809a3e67d85121608fe23f68fba002defa002520b4829309496c0b249687f5497c26e6e4525b0cf8175323cc8e147851a6fe5243785868f1a39c9148fd2ba268953548ce23e6fa522f14a85366ec522b31c8c8274c51031f39101489d7fe04152232dd82b1483c11674d520b3b9930d18ecc8218ea20d47eccea42151f709b820d439dfaa7a943336fa9bca6fe9be60dc90e60cc51f333e84ee24b82de3a182ae35651eb013819247a434742a834547ae23e3d0813936dcdb643c51df2269ef52b0cac203dc9a203d42d70b592ed421c9564218a51476df020f251d3043819a4744147019814620940d701984d623f80d627b4ac32b092ed474c87223d8c2687345af04385ad473c61e7f349632589ea1472cd163d6475b58295ae1d695411cfc73e4729326599473f4fb873e51051cb1d5876e57551af5bb91ae5264c0334996a92f9cbe63008d593a4cd163a451c75629c91470db4646cdce212b9d79418dc924189c2546bcd265a751ab2f99529469d37a3499355467d662349962d466d61e205962d462dcfa6dc84ae7674743384823a1d05187725854271147431d08625415c5ee31d4fab170857d21dda0e77388767724d8368381926f243d30f4908636048ab8609b690a6c29a834475322a8fa91cfc7521cf93a93f4cdc241543770dd8fc53b3cb423b34a533208a51239cc3e23947af37c87ad3e9cfa6524405701583a527bc8fe27b468f072868d179c02e17942ab0d482a9240cfd2240518337a95f907fdfba07f4ff30478ff145cc6aa72843232e48321459c526538515330a9a4d453d1ae3ae50272e49025264c99248a51473be9309450d5224ee81665054dff202880e37f51337809d7a1539bd90f7c2620f7864d443cee650f50cb3b996d9429ce221a18e613bfd69e3bf96a5425c96e011508f7b68d5911ec67e76b43e711e8476306804a38a83e541ac7ce77c50631389aa1036ccbe85080d940fc02e0fa4a8b2dc8a8940ecb727c64feb36581823f9cd7a6ff457f0ea857e7e486053f7c9b67f54b5b2d6850a24d893227290153f4c3860e0843d0b6c26243782da7d64fcf196937d3e9d41e3bf8ee65bc4d4f353a1fd0d5cb5a0d54f7f6f29f2a753483f20f9bc90eccf7e71c40730ec80713dfc7ce7184f5f86984fd3d1c65a0c14f2b03289920704f0360489e13a3cb062cb8ebd39dd1ce0ca434f6008d7a059834d389cc523198e6137fc97a0114ddf02ca18d174c67a37b9f3e19e8e2237b8e5a17487e936acb620d08bb5222c9922224d933648daa73c84e66b14dab13784e26da4d936e29d0a1369e39361c8ea36742ff0bf82f534ccd3236184c21319b75361db3a7774d3373f9cde1339ad133bc09631fa145335cc2238d8885323dd9e14d9bc131eda8266e826e6c64c773a18709318ddca6c984b67554c4f6809d9e2559d11310d9be6dc89566b74c3f202880e25a8045126c49a0ca4be32f88c3e6c684d26d44c3f13984ce7704be376f9b461359dfd2f7d03e3b04bcb1a9a0352efc48a04994d12e5db5e6c884c26af42232d282212dac92e2938ec1234cb6a39f8dde3af476b234984a4ec876a50d4b832e09971132d5661329b761289da1132c4ce1279b11129c4a663c977212d9891129c4a662984ce5da44a7128849e5e0449b12684a62e584a21324b971299d9a1339b09129c4d213584a66bd4b7f1499d112b8c9fe42548d361293dd12cdf3239743b30ec8ae212c84e253644b36ac84b26ba47b323487b12bfc56a06d819e69c48ab3cd8afd1bfcbf64a946b333b917222a86ca70f42a725a896e35b814e1bf8ed9039c6b203982a52d1cad20994ae30ec97f10b7c48a01a84860b78b391ccc7322e58ae21d687724f64ae355793c92a6dd8638d9d8129ecb7a8204a6337f8a2f7ea8e69280c6b60788e5927ecae21ab9fb527bcc320198825269c11e05f45b725889dd0bbc41a24682ed077ca8e07781d62ca97190bbd01610788c5077ca8e26981d62ca8b0207781ce0bb89fe5f185b526bc4ae12d9841269c1d60778a8e269981d26acbde53c49a72a389a60778b222c0892a07388ba075971e606887623d9675269c1d65d340cf35480cd224cc4e2248a8e3388ac6211495f2a3832702b8325249c9fa8438a962a8936d22ad17271a48870268c7e149968d212c53e1539d3920fdd1a1569dd913ec4fa20add6a0ca44ff13f8daa0ca47c352880450d5c9b67f1424f093835666247af1aa8cd51cad6665988ede59746333bb8631194c4d6656463f66499aa38f993d0f2c52a0f2462f33a88fe34c45030e28a062808501164ceaa66745872c889fe2c090f2405889a24c45230e28a062808d063178c19140cd067e544471958e42428440f148a215093c8f609343cf31c8c2243243cb1868c820f343c30f08329) (ReplayFast.packedGroup 6 0x3f3966518ed8ea63c8cde10a83fa2779a0e746893e18e8556150855a7719d4e6f2879a2568d9d055ddd65d881551ffd202188d2763bc9251055ddda1889dd231c8c1e3e98e2e1ad8cb251587f61fa90c243183520cf872e414905a05583aa46b41572ec8c723078cea63998ee2248ed23b896a64de943e34b89a248d8b422ab823204c9dce42681be27aa17e41f815621b87fd224d6aa4df944235fa1d248d46233e986b633794567bd89ea7729dce23c8ac25a743d303583360f48621220c5fa22046237749dd618888923ae85fa3ae8c6628f917a0389dd20e09dbe39092665979376439865a71883060d085ee43b48937b19dde2248e4217e9dbd224d6a25c08d2604f462345a92c25228eba28f94d225388821f685f20fc868a7719db674686220c1488376f94561fd87ea39093060d4833e1cb96a25ba960e268937650e8b423e09f210f4c88203880d67758336109917a76f9b1e0f496a24d5866658b488303583367759b1e0f487bf5a8969e3ba96a90f4c8fe23e9dca4779dcd0a2dbca099c10e47a414b32083d1050cfde2978265035c3360a280d5001c14200181490a2c69e0a245072dd8ec214187951d2c11e12cc17a4be9f050a2c6aa0a243270d789d10a2d2e618b40d7035833612c934a1d294561fd87ea0d4833e0d8849a0a28e5a2dd94b60e08bb2220807a3fc832603a860219743272dd882e041828e60f82fa279a0950a2d34a2ec8c522dd842a3328cde067882e0479cba0c9817602285862118b922368bc20a2886a2b18b362248e461ef474b1fd94561d24883220844d1d2c3620cf934a1d2813d2ecd30e4c28ee24c04aab5ba801a50e499b4b886624da474b4ab857226644b30358b760cd838252d874a79d84b22aa8ad23968e663199f3223789c224d4aab79d879618b44b379d87962dd8b8e18b8ad22ec8c521e58b7652d849a0e08cca12c87be1808b760bea066270ca3240547bf2dd94b60e08e5e29b9f3223789362ce90160b897ed12cde92345985612c47972dd8eba2538ec20a3a03d1d2c3364d28fa5141cb2e72b42ff48292d9035c33614182fe03546331d295490bfc38210887965158632119835e2d880460bf479710883f601e849a0e089c245e80e22d89072361906a5228eba2538a3e5348ec231985f20d09faa2aa87be1e590ef38aa03a2a1a245361c07a41c8b62038917a2e384220fd83822b48e5a39995da3198a6e2a08e227cc8aaa23887be361879541cc0360118c3e26f922541ac9c23bfd17a18b47bf3d087be53f4aab047809e80c913605e49c310883f612686323fc8f424d283aa0ca89c24c0969e46ba0fd270c3aa0ca9f265528ee2300a0fe5aa499b4ed9536159954518cc4224d28632270899918ccaaa4db87ce3bfa1c65e940d7141849a0cd80d618c86b611387ea1fd94561ad8e5a3198382686833e3718dfe06793027c98a3e4398bab0f887a118cc0d618c8acb1a79455294c04e03446330cd934a035917a141849a0cd92ae067811e83683f249640d703586325d88a51270c6023964633035862e522932653440d703585060cd86322708a3243c49c31aa94c91cac05e395463303585060cd97627bd8fa62b495da1aa89c1035c3360ee80d614183360e0916a2b39136011862e3ae894e439805e475462f1ca86322b28efa5c240d71418336035893e7bd916a4d283aa0ca862e27083424cb40d77bd9ece2779e2e7879b6678c801221e80d5270c49a11391fa220cdc6067462f0fc862e4b691464c145070cd842a14147d3515835a5674507141833610994562208cce337833610983fa141818e31483822ea88a2270889a01187d243987ce2aa48830cd842614194562204f4348b9d3a1499bf9220c50606383360fe84267bd87d21f38c520e0888233292024398a537f88fa5266c94e3e94883141818e0cd83fa1099ef61f487ce32b962e5878baa25f899a082916a119905e58d888258f499b0ba894e0d78aa91f4da1e6d18be278097a6748804e2558f420524327047832518bd06a66f9a3a68f87d268b99f633a8c3229490ee18b45070cd83fa10985063379ef641c87ea1fd917a27a899a24f9ece72e9b6678c9e1e06788fe4bb499b7bd89ea4e692ee4ba93022669b6678c88fe787539b41a934f66f81b2004507341c91fa41a81b606a893e2779b6547ed2ee4b687ce5e9507366f9a3a6879a2e1f388fe58b506b06a9b726db91fa6b7419f06799be06599d1141c3361418baa45e8f5b4d292c1141c336109849a4d3917a1fa89e24b08b7a3b08b262cb8e823d68f01126c5061264bab4d284264db8b622ea97362b390720ea832a2f8906a1f38e3a597536f2aa87ce3bf9b4677f88fa77e534f0cd934a0cd84260ea832a2f887d21f392da4678b6d035c1aa03547d31f499bd472ca5e25e419f06781aa69b4f5b2e4895a3678f592dbc1aa6db428b2db89fe2e4895a0a28d9e472534b3ae8602253506b6dd84d679247bf1ef90694d1d0aa7cc8e662978ca94cbc7f6)) (q (ReplayFast.packedGroup 6 0x1bdc0ae03583fe10183ee142854a3968e2e10086f65d885960ca94d63648896142884a8498d35225c06a2dd8e4624c89360a388964f380fa3758ca240f9221212cc1e31c8cb24318f9e2639b6e6ae8c3666f46f702b80d60fb850a34b854b45a85963e040af03586f6168884a1bd80ae0358596107841a105832a4d28e5a180a1c20ba87de18c88fa2dd85e60be8b2a2c78b320ac893215296e614f48fb23e898f2ec813226348fb6db9b4666f9a8a09b91a5212cf5a02b46f73e9934a02bc0d602b8fce5d88fde1bd8b7683d850a0ca80f24e2884a85984e218c87de36e46f73f780d61688fde14280ae0358fce5d88d120e285961ad832a03c931e4e295fe01084e20ab86322ec9f3205786f6501472b46d872a22f46f7142838a1bd844a3998ac646d8ada7fb88f91bdc1e233786f627a90f623e40af3f7a0f602b498f5a796a63b896a902bcfde1428fce5d880d60ca884a18c8d0e2638b7616886b602b97b604789ea57f991a33784493f7cd2e3f3d16a83d850a3e0d2c228f8b7a2da454b15286313d7cdee3e94f4761b992a3bfc61a6454de737989c613f91ba4d14ed327184fe46e81e13a6d23e54446d768099f668a86d66854e932b0930125bcc9a25b4e4b49291fe3bc9271391cb760be85e62ca82b1343cd36155898e34397b600fa1652eed1162ee4e03680853a68a4dd729ba011151da3266f819a67443af0eb9d2d14fc54614f4dbb1548d0d36bda6e6ec9bf234a9ba9307cc1e30a9cf5151c5466ec853a6f045471548546744453f6f99d2614f9d89366de3e765854e6fc40b702d9add220db726bd854e69b454b2208549362db726b785426bd4a8713f89c3152803e2a148fb23e9e322709b6d361da368229bf1360dcfa6ea855e7394d2b31f8c2a32ca15a79544e36fd9a6e1389ba9343dce67858d0b1389b5d263c0b626384e2791855a6fd484b2129d3533acbae4ef4c677cc8e652dfcc2a55d80552a3da0268f854e6744a874619c31152ca861529d3a14e9d9d2a1dd8a7868542749454b155854a74449c323d9e25263dcfa1569ba9212dade1389ca902ddb721569a6d02bc06a5ed811e21280ae02d896a060833e798450b142898d269de3273b84e26d948fb75d88fa23c9b61220c7de471484b269817625a833e2a19e6113fc4fe74e9d121539bb113fc4fe21285426fe44ff767855a6f043af78d855a6fb40d70eb84fe03583362708a8e77486ba1ad94563969b1e126945e3278c9611380fa01ea03222089ea7f69bca77391d27724a8f0358c865178499270cd2e13f48832dd89c220b46bb0d486ba1fd414723f814513fc3ae03584fe45a98ea63c92c25228eba28f8b7a3438d963638c86774849a03c8e0222044ff13f879728f92c10a8cd826c742930a882922a344ff13f8d123d746f737599ed18ec28a4d343af03587963ae8dee2df8b7a3b08eba0eb863a180945118ecb7e0eb917a1c7863a4b743af45a8b7e1268c662de8d966669ef63b08d0a3638c9a1198b2e28f948a2daa1f236694d20eb896e00b8342489879a1cf819e1bd92ed335d2664b892512dfcb7a3b08d0a28f8f5d1e5c0d62df8c661e548933218c9680447971e588920cd4c670d58d952f0c4961214b7f03587961268d120cd838225788922b49a1a7f89ffe5769f760bf819e01e84223968e663198c967cc8d8a00d9e7a489495f321945d237de2e74b9e1e3099561224cfa6146863218e8bb11e5cefe4b0474b0659b6a6dd8cd66b746f77839e1623f9b5d146c6a651545131469bc21449bb1149c1961499add18ec57204f451b1468b7d141c33e641428b06d81aa6d941571bd8dba17640d705585061e59762141833603581561e59a1a38b80e223b9dd67768cea0a29dd23078c7232c90c64168d2a3a69dde1809c161aa8e9a7779dd231c8c1e38b8cb243390062b49dbe3998e220c188923b986750a2c156141833603587962b495da7f89a1a038814223b9dd677698ea63c842610a83fa18e9a0e7468e466c7849a1d282891e5de761e58efd141c1560358336141976234b87a61ad9dbe51587f61fa83520cf8e2e7759dda2ec8d7e3a69dde2379dd23078c7232c90ce4018602705867717b867619b9db609b861a68383f674648df7758e9a7778bb2337842a6838e46392849a36188de3768bc1237cb7663a98f20e08c062378b3a049a0660b89b1e24c808a06489e61979bca21a895d361cdae1bc8e9135fd6ee006943d34bd7623e9450705580d60cd8b7645a92c21418ec239f8e821a783d34b787a60e09dbe1fd83520cf8aaa39092e277492524da842a3369a0e032967d055c33603581560f44d174d08ee64de463b76f9dde3978e9a388937a3d19661055c15618e9dd92f0c382337842a0789a0e457949645d463b2b495da7ff9fe26868b6238b9dd633a863a7748c1e31c8cb24309f0234584220fc86966839d1a5ca85562f04d177758cea2d89a1a7f89ffe2b495da18e80e276f8e6638883062248ed62f0c79e7714893) (ReplayFast.packedGroup 6 0xe28d524b09f320558912279897a29793c1055c0ae354817a3fc84961e988ca2ec86323d083ae0669bc904ac54a16284fe10e87f605e8ff200e84961e9a1a204a818e0798372232412b13fa1a202b8c4605e8d06355858a152843a3fc8dfe00e84961e9838a22c88ca04a8cca335412b4b787be28b87d100ec0ae05e84fe152858a3118d060ca8d5a357876223d8b7210e87ea122858e00e812a0498b3a3ab8156182458b10d84fd0dcca863d0858a3f88fa23ee8a960dc9caa73ea23e6ea4a9774a923278a4a8773487d26f29dca01883728478b6528bc1b20659bed232db1e6dc9ade4599a6d163c782121454b13f80ae311817a341838a45a8fa62328d52152843a3378cca28b89da074858d28bccca3e980ae3118db9152c4fe3e980ae2328d52868817a13b84963118d0622c8c3e34d854a73b9dce78d9d2e787837214a843a3e7910277e454b1528fa62688d91232d16a02b8c4605e8677332887513fc4fe19d88ca1ad843d23dd84263a84c65df48cb1ff817a02b8c4619d84fe332843e3938fa60e28a2d21dcfa6341838a3578dd21ff9e6919dc4fe02b8c4605e8d060e284ee8728d5a37f8dd207844ff45a84fe2a5464b3a182dd13fd2c245a80ae311817a341838a13ba1ca4688dfe2dc84fe24485a21c78b6a0a18e8604990262798cce7d59872658855a5f644ff15185a24b7428b13f864a773828a68c464b06b81b268344ff6c7828a66f436f341848a047819d05ec4fe0ea8179094d26e4529251062c64a03e810505ec4fe02b836e10688760948422396818a23287a638b832a358860205e891a19d417b02b84fe0db841a23286ba06284221fd8d6221d825239686021fa831e07291160279fd6179817919dc5ee2a188f67469dd276f9dca7058c7e3099fde19d48f712890527449d9e75e88f675b4a876c79b726b79b4634b9b3e23dd1da43048cb06282522f2887713f842a0dbc18a094836e21d86b6113436f21d818a09486b6515836d1aec51218c436f23d825233784fe0db887623289ea125818a1ad87ea1fd87a62ec819e0c78f5a1e986ba35f8c8e006967e032936923dc8760db832a3628631232c63a2ec48770db8a8618c436f06282522f2825206286b613f841e515836d163cdfe7ea90aa7cc8ebe3978b06472436f0948cde13f841e02b836e3549ef627aa1ba18e93024bf92ea4bb8ac282e436f0948cca33784fe107818a1ad87a602b832a3748d8a0db900227a436f317838230f863a4609e6a4ba858e43c8875062cfa609484fe062836e108a0350dbc2520628fde23241db2de836e0ba418b0948fde13f8dc623d842a3378c4237981da0629c21379c4fe09488f633280ae34f8c5e0e08dbb30f8cd742a8a2d310c0ae35489ea18e8d3524fcdee53a48f73f7832a3629c211f4ddca23d9dcd094c4fe380916a1f484fe380893e36e916a40b809e10887f61fa831e310842201e92de33583aa0ca916a1e992c20e080ae2de865e1808e6a33fa0f22aa825247b84a22a64dbb24f842a13f4c4f836916924fc4fe380916a1f48e0213f80ae4b792c218e8c4e24f8d520ca8d8a1c749e31289a0124fd16a1e992de278893e3b481aa3799285313ce02310cdba1c7458f362858e3f88fba31084a2313505334b84a27679d8e7659d7a48a8c2642e4d2f6dc9b626da922a8608d2d3b4db726b79af666f8cf6421463b18e9a0e6c781ae7734d8b36e8d8a1288ed140fc33e0ba44ff13f84f940bc5121c74ed3744852a767418b0628db902ac0aa25e4a971a7843d13fc4fe1688fdd270c7de39144ff02b8fde16584fe3b48a9627090031ad950246f86323748d3a46e8f831ad8a0207893452a5c0ae3f785960ca84fe3b486b6540814e15a98863588d5e30191822708e9a4ae951254d8a9654b4de74b781321ef44ff02b84fe1c786b65408de60ca8f823a694653b4c9c21c74de718c84fe1c780ae3748d3a3b48de63964ed313f8ed21c74fdf2a19c213f3cd3a3519e6a7cc92a632a49af00089ae5df4b2f3c08f822de8b2e4004dd3374914d3e0cd5e3408f013dfc6a65404f5b4a19a0d3bcdcf26da84ae7654e4b7399d8a12b9b5d2a5c1322a54e4756d9aa1380ca861c74dd784c9375371c5127084dbb7469d4e1509dd92a5cb422a581bd364d16a392854a2678b7a59f8cc642a9ff10dbc2fa0b0836d34de2064c0498f244898d323d4423b8942930dcc8e3df45bf16f878203c4c1f0c78dc5157cc36679454730785450d2c55e51842a37e8834a0fa419f06782a134bcc2632c469b21e902e1a6453b34b853a6bd81ae7644d2f78481ae6d74d0f785803e7244c376a881926e64c1f3079b660649bed307c1ae0689a6d2dfce0200f99e5144c5124474b1f3908b7d052c5560524b0b7cd9ced294c09629446f71bd8ec1263c97a279496f6799aa206b9c8923ec06a365945e4e2896d225cac62b690151bdcb0a80f454b5aa962e3bc969d035dade67d81ae74b40af03580ae0fb850a15286f65d8884b1688fa5))) (q (q (ReplayFast.packedGroup 6 0xe81d610183fe168859a0a68dfe0358d620338c5a4449df63f59169035c9aa358838634180d645a40cf075859a02b89aa35885a20a6832a00e84020ff84060fb838645a8dfe035911634088e207980ce519429b00e90b602b41ef19d99bd078db6273a9e22772806285241d7075829a3e941d702b803a27181e207b916a7088c363418332075848688089a90ccc0ae00e89c607881ee70883320db833a18a433302b803a27181e207b9c2230d84f23528d521258d0645a83860eb8d820f48bf67b880fe5d4834a0cc43d30e18cd50ebc3863418d4a14581f20f8833a1e741ef02b803a27181e2146871e515840a07b87da0dbc34a6f29bfa14c9be50d2c36e776834a771436f14d852e78641f37cc90aa20241e30e18cfa32782ae1bf8c19075cfa60e18dfe45a8dd279a836e13e8d0621d90aa0788c5a54081d63a3840a25e81f244f89d90dbc38637f8dd279a8c5e0fe83f60fc8c1a7ea81f23408db607942df0fea0190a6c51a4b041e753291165e741db37490aa28041d72978a8286d41cf00e83f251540d742a8e59033e1be59f969e26096b501dc4fa2dc8d520ca88f60b7403b03386aa0f4803a035851a033403b03580ce02b803a33e92aa3638c9607380761ad81d6113407703580ae00e92aa07396e633e8d8e3258bfa0338fa634d828a02781d610884fa4e2811e01d41d71108e664e4807a2b6a031073c0ae00e92aa03580ce07386b611086ba02b803a4aa80ce2f281cf00e80ae33e8d8e3258d964aa80d60338fa634d819e02d81ce1af842213e81d63549e7e0eb41d70358d3606780ae00e80ce4aa8cfa3638c9602d81ce10882ae38ba05627a849621b8dae0db87d21499ade6ae91526da41cf3e98e660738d5246d41cf3e9950280d8c8610a887613e40d703380ae00e8cfa079a1ca4aa8d9636382ae32580d616681ce075832a35689aa40e81da1058e45076ce662258449035c03a02b8cfa3638bfe2fe86fe0ab80ce0a6803a0798d9625996e60ab80ae4aaa1ca0338e2e3e985a635483d210b86be1a5970e14481da34d80d617891121be86d614e80963a688dd144cd3600f896d0f4cfa602b803a4aaa03603341e703380ae00e8cfa36382ae1bf89c62ff81e60a6c5962808dee35641e700e80ae33e8d8e3258c9a36592aa0338fa6079859a3548d3680d842e1af85461ca81d9079c74a16941731ff81e1033c0ae00e916a05c81e64aa829a1a780cd0a6c0ae45a8172079803a4aa96e61c786fe0ab92de0a2a22e0ea916a10892de02b8cfa0caa05615c83d1079c1724b0916a02b803a33e81e6192853e10887ea1fda20a365871e14484f286788fa01a848a1218b7226e9e7e0dc8d9e0a6823514fd16a05c864a88b42933ab8691079c17200e80ae4aa8c4d05cd2c245a80ae00e8cfa16585a20ca92aa3658d8e1c792de26a81e687296e605c841a035896e2df87de14e417300e916a02b92c2165832a4aa8d961c785a24b78cfa3638c9a26a81e65b9a1ca2368b723258bfe2fea20a1e9853e027892a26b807e39187de0a4a18e392810624888a63a18b1a05c8aaa4b8876914fc03a45a80ae4aa869e11241e72dca20a79f81e6106855e1f7853e47c986e5f5855265141e7168859633e854a203931e0798371203c9c214f480b7ea8dbe79946bb29f86b91d2d0fe26a467768084ae67c464b02b92aa00e40cf1fd81ca11340b70338a2e02d436f0db9b1d162c13284d443b2dd995d086c60277b417b202880e42540cf19d9a6d02ddbca0669dcd00ec0ce1a7803a02d9456033403b02b817a08684f23418f0a02b817a08680b60338a7e00e8d060e28dfe16280ae29f84f24b7819e10887ea10e864a1e1892d192c0ae34184f23178a7e8678b724b7819e10887ea1638306122802e1fd807a1e9838a298865e2aa8bf6180899a0f4874a6f6421b03380b600ea22d04acd06192892d033c03a02b817a341838a45a8fa61ff812901dc0ae341838a3529f321af81da08680760338ada85c8e5621790a91f4c1960db46776c781a66d944ff01d81d902dc0b621280b6168817a02ba1ca37f803a341838a45a812b1aa812902dc17a02ba1ca37f84ee341838a13f80b64b08be67fa8a0102dc4fe05e80ae8728dfe00e8d060e280b6162c6b604a40b702b817a13b84fe24b832a87292de1c780b604c87be2dc9e5a2dc84ee24b8e860a18126008802e341a1ca37f838a2ef865e1f785f21c0454b11287e215744ff05e80ae8728dfe13b803a341838a45a8fa634d812a105842e13f412b540812913fcdd237f80ae11285462cb8d462468fce79a9f3239491d632a8866279443b02b8d0607943af0a1837300b9f4d0dbdd1a7348d2a77441e70d48bbd055ca7625688e904ad346396403b02b817a341838a311803a13c8a7e055848a010812a3748f8104ac17a02b803a10a812a055842613c836e51592dd055c4f2311867645a412b107803b02b8c4613f854a162803a10e812a35492c23378cca515817a3fc8dfe02b8d06) (ReplayFast.packedGroup 6 0x2ab8bb20e3853914bc30214b85471e8a18914bc38e0aa8aae14b8bb10aad2c20aaa0f914fc53a09a87ed14ec63225196a514bcee218c89465aa452733083d112bd55212b8311121ccca84443b3121928e1dd83b1145d2ce4a887724b145136849e71140ce1e2b69bcd13fe12a4c144f313c87761de93b113cd92e50d44af53792d205793dd121c77a0ec40c734f9e667cc80c50d2c34a50a446307c9601114c2322629f126c08f6e28e8281104c1e2580440b40386dd0f9cdd64da43d32a88a210ecd2b61df92910ebd5a656b8ede56a438f1c99e9d0a7c29e27143875458772564436f1359dcd0d2c34a510434f3d38dee27e8e1a0809f3e10aa0750d2ceea50e434750f83333b894410c8d1223bd943d0c7c38e7e641ef07b8ef607b8ee2570430f0e38bee0e08c12381860907bc1ee57142ef1aa861106fc9a206f41d329681d10b7c04e16b42a30e283e50a6c4be0c342930bb90f107cd6163ba960d07bceea56f41e33b89615076c45a54d41d7376a00906fcb4204c81bd072c75e0af815e07286d9074ca560ac8a4e7ae41cf10b8e65072dfc2424417f1ce8735048c1620488852382a00505ed12e600405301491f505cca4a49a412703299ad03bc0ee4dd40d70359439048de427c2899103ec16203e8f523ca40ff3bb968103eca263b59f1103bd37a3b7937d036d6be3b796c1035d4423b7943d033ce0e0d340a72d380a502dc2be29040af32b8dc242940a72d49699028c1a606c99b101dc1ae69a403b00e80a210080a601d8fa5029c07645a803a02883fe101a03501dc0b61e980a600e807602880ae0ff85964b08d620caa1ca10180b238b8e5a7fa9c4e2fc83ea18588ee07b8ef246291c231c866e1a6900a4208cbe32c887e30a94662469ce902dc0a601d80ae028a1ca00e84060ff85960ca80d642d80b64708ef24628e425c18ed603340b742d859616883fe87284064f38e22540911602d89ea3579466340896a7b340d702885960ca803a0ff80a601d80ae872840602ca0860fa8ca632889aa02d871e4708ef239097060c18776033c9c239240b72dc85a20ff840602c8e663968a563ab9eb27b4817e1919fd60c88dde1fb40a700e83ee028c03a01d80a202983f610280b645a40a7028916a01d803a02b80a613e9eae02c817a1a78e31029c0a24b080a245a80d602b803a01d80ce0fc83fa31780a202c83861fd87ea72ea18e0c78b9200781760a781221c792de18e80a624687e686589fe2348ae27b68c1a3a18ba9029d2de03688ee354832a02985727749dbe0d29dc9036d2de1ef858a04f40d702881ce45a40cf13c9459029c1d668340a300e807602983f610280b63e9803a029841202b80a201d83f610280b61ff950202c82a20e184fa3419f323998ada13f40b73fc84f9028c0ae00e80a610295021048e5a0fd80760e1818e02881d203f80ee0728d065168ff20ec8496480961e7cc9c8e3998ac6824963e078881e20688722c29dcd029c6aa01d80d6118803a0f8845202b80a603380b5035c0ae00e807602980ce3e982de00e40cf02c87ea1fd8c1e72e831e13e81760fe8122396911637d860217990b60768969029c076029846200e83e2114945602b80b70e184fa3e98d067ab81721ff8345029c03a0fe8e5a5158f5d028c3f613e407700e80d610080764b080763e9803a0358412102911602b9502033807642d8dfe0e186322ec8c363419f3235580b603e898d01dc03a0358402036916a035803a10287ea0a681260fd80da03380ae1c78c36341851602d860a3ab80a23548af601d40a310283f61048f0227a8b222c5863622b817a1e180a667180a277b41270a480db00e80d6104840a80d40d703581264b040d70a68dfe00e81f20ff840604980ce02b86323e98bb21658d620368d9a23b854624680d50a1c2ce1c141f306781260338bb105ec68a839412705e916a00e81f20ff840605e80ce0e180ae165829a37f8332151855e3618b2e1f788ee2dc8912246871e0358ffe0a18e86796812640986921c089e636c91d679a40d744c8a8e035834b39086990ccc17a0a4c0ce4b741f305e80ce06792dd05ec17a03381f21518d3507cc17a0cc80ce00e838602b81f216983fe3548d4a34f88be46d880631941f30a4817b02b803a033817a2f241db1f988bd05ec6b6540838632484060fe8cde1fa84fa3418502145834a05e81f2076434b27a89e62dc8d522e481290cec2d64c0433300e84121018293033819e34d41d727899bd036c38634184060a1806a0498291035c0d678a40cf075859a0ca85a200e84020ff84060fb818e0e180ae0a68dfe70880ce0cc80da2738bba45a4333341848a01a812645a82935408e5a7cc8d5a3ac829239940db23b8a8e470918a3bc8e421a680d6246891651989727b0887e59e8e5a03689420a3925d035dbea1539d8d033c1d6168829a7088dfe166832a00e84020ff84060fb80ae0358a8e4708ef22208e42033886e32f90d23cd8aee079dbc212b9ba9033c0ae)) (q (ReplayFast.packedGroup 6 0x70c692580856a19d833e0d687de816942a4c096ca2e282be08c96f227c8aa239e876e4c88f8a3e5913a1a5830617496ea3838f1e3b6884e35b95361a2815e236894a0a9967e25f80ca07046971a4960219d833e50a87de5bc876e1f88b72029832a492857e5ba95362da866260246932dc86763a182ce5ee87de39a870217ca16d010c352010468b4c0942a54d815e5bc877e3fa96b519dc6765bc4683352802919dd64e19d8ee65bb4677492857e45a465f8378329192c0a60d88bbd191da9e1349aa918ec63a6c5849e6bb463b13384b6751462318885e317884ce12799b5188c63a13384b6188463b31e849e6bc826e69f4637702826e710462b6198bdd188dd4a09b9c0d178d9ba12d99fd16bddfe38f9e39146c92e2938eb5002df0200243ab0ea867e18143a353d83a1031cd12146402b00a80c50a8c02a0a8459f00a8d4d0b6c02a0b6459b00a9f31165c02a280458b00a8a8915fc02a45c41ff00a81fd0e7c02a0e7455f00a90dd154c02a336454f00a9fa9152c02a42a454700a865d14fc02a7a1453b00a9e9114bc02a7a5451b00a8c19012c02a01244132fb9f6d0ebc9a614684de1399ac107bc1ee0eb41e310481e2584452773384da6c344131049605146dd061369b85110c442418433b83e93690b5c2d60ce898a265969d0b5d6b60b589a25a5438f2168362472838d145dd5e6c184ce76543b30e283822b988290a7c23284081c23e287ce7ec425300a838a83a41733a18a4d041c4da731410375a80e71f78275037c02a3ae95022d78ad2322404300a9f6208786a20b282c6039402b0948042037802a4a040df0378add00ae05a00a40433a5804245880df0408029010c252499402b094804257b8029010c04200ac02a49b404305c8042041802a3018bea037829e0298d5a243429f0948f3248740df09480dd010c25201080df0379205010cbea00a88ee3018d5630382523818042029832a52f9e4a1229db212d9b8d05cc02a09491564994107094802a041914a4589281041c02a094916249540470b0834281240372d7999900ac25200a92664868ade1f091e620180467c7915e094926626d9e76038803636a921645d920258e919500dc0463018bea02983627d089b6357948a812402b0a78046494923a2d7999a48588162fa8bfa0948ce24998a9e011880600a803611980e2457810645d899e0329a4a38d8e4279b907641e904e3c9817220e429f094978a49942530a78622480825214685a2094429f26182530948ad2576829d094d25245f83b268682510ecc93e2dea1620299a1a1e98c063058bfa2fa976235783b2494801a45745071f2803913cd5d2572881657344ef7b6a0f1124c7c212444af33799a5124c7860cf81fe7a2445f1179a5e1399bad117c4de1369a75110c44213784da6aa44436a584e670a443f12d9d510f9c11e01a9e9a2ce427756da17a39140a7029859e2b240a7141869e029827637b831e0a7917103dc0f63a443731c7834a1da876607c4303057845d09dc4f209d85060d2427709d99060d480a62de83021a7829e165a18a0ea8ae61e889520f98d3e79983e2110843e336837212484f90f9c276029983a3b043b34658a610e3cb5e7f4a042277427712b80a625d92b23a1869e7cb8a3e57f82ce1f0838e3788d3e0ec83520d887ea0f989264b7871e0d2872e4f4815e0c48f8a3dd83aa24080be808827512bc0a64ac8e861a784ae2ae9f2e28f95fe0b387c20e38de234f83b20d887ea4b7871e0d2872e0578232159831256883aa2408f8a19880be7ec44af0e383520d883e5051cc3205143b313b87de1c1438f0b394d202943330ec8515098df5208040f703d8525029c4f202941c3549a101029c0a60708262695834650c426307080a6695942a02981c26958331070c1c25bb838e07084ae2ab82622ec863214f96a63b3961112bc1c27df93850e3c1c242c9701070c52e08c838e4b0803a3a780a66958a32098984a12b8f8633081c24f3969e5b2822259f41c30299a564b082620e3852e2ec823261284ae3e38f563e18cc228c8632057803a3a78ea62dd853a5b2967e2a88a1a0f480ca81b8812082897e20b85e60708d4212483aa15a84f914ed3ce029452f14b838f14e82323b892c22ec8a32098854655384121d9838d151c53a2ec853f1a7826a63e453b3b89f7e4df452759f899e5a740b758096b602d969d098c0a61a787825b880a60819a561e082ce57c9f827aa829e09891e21a040a702984f30d899050aace9e00e40a70c182aa5bb85060aa942a4b082aa14e96f213c8a321a787a61498bb215180a639c8e1612586c200e8e9e18c871a27d924649396ca5a7901a3e18f962a88cc244e857e2868eda16a882235d8d722358d69149d2c20aa853a28c869e2ec8526082a16a86b82c60ea97bd149c03a3a78ea618c89f65b285263e1453b0aa852f7df93690aac5060aa83450e3cee207896de5aa82be61d42ab0c0869e2ec82aa2ab852e0e387a214f438f14b82aa) (ReplayFast.packedGroup 6 0x23e412b1258129163c49616345bf12585bd169c496488459f3ea83290a8c2a20ca454f2d68329146c59e0ca447b11e83290b6c2da0ca44f7125908d13be14e0ca44eb12589a9124c496516448f12591a1122c4964534483125a05511dc496293446712597b501ac49601a43d31259fe90e7c49665e438f125892d0d9c49662140f312580f10cbc4964e24317125931d0c4c49642242ff1258f090bcc4967b742c713d83290acc4ea0ca42a7125848109fc496169425b1258d6107fc49635941db125848d072c496122417b3528329053c496356412712582b103ec4760ca40ef3548329021ce7e3ab868100ad7362d58abe3f58dea86e88d203b9f0e3ae80863a0891a828802a20d40ef8038dfa52740d7033801e03596664c38b620389fe20d789d2228905e4df862e5c196aa4f9968a5b786660bd881671d80db17f944d035c0d64b682fe3bb9306456857d035dfe20d789d2228905e119862e2d88bb625fa04a0ba948a0828d220358eee5a896825b587b25ae40d758b961e58d87b258f40cf007990e68680ce13f80ce007836268680a60ca80e255f9f4243a80ee25f832e03580da26d8d624f980fa5a196da5a9881604c9aa503ec0fa3b796aa300968a17196dd03ed6a25a0985e5b540db03697065a096ba790950a03e40cf00780a60d899fa5ee9fd225f957e0d98b62686832a05e814e03393525a0968a5788e0e39e876e4c88f8e3e58f5644e8eda54381d26098d7a28d89b659e40cf007814e05e80a60d897ba7f4994a0d99a1a0ca80ce5b793625b595f622293225ac8f8e26d869e3d5969a633813215a8125033c01e053817a0d897ba0d99a1a03393765c1823258393223e28f7607640cf05e836207f8186033825a0ad94d1033c14e03383627f4897e02981ca0ca425b0d882320c2872e64e41ff053817a0d89fd225f99fa2a490423db81fe2d280ce08c80ca79c926a2849129033c14e0d89fd20d9937e4d589b65ee935a4ce80ce4ca41ff41b836267e8a920a98dc253a41db62b9e71053c17a0d89fd267e8a92295957e6528366686990e0298b8e4c3928a4c192fe4ba8e0e08c89f207687aa4bb92d62d28e7a0af876e053906e62b8259053cb8a06191262be83163b688ce0538d6e0e341db27c82323838b8a26d97ba4bc92d62148f1e3e2932105ec362643817a1e2929505ec3627f4897e55f994a2d880a60ca817a858940650893fe072c132534948a3f4944d05ec36267e8a6655f9fd20d99a1a26d97ba05e937e4dd933a4d4931a4d681ca797417b0d899fa5ee9fd226d8a92299957e6529a1a076943a5c196d65a096ba5838fca7978b8627c885208e8e1605e827d076c3621e283625ee9fd226d957e51093fe50493e203393b5072c0ce09f40db036888a84b41034de80ca5a1401f00792c2040830600796ee19d80a60ca924a00e87120e79601040c676072942a0cf82c2040930200796ee029832a0ba971a5a78d6246b81326db8712580878607f41cb00796ee54d8676029832a0409302072960280b96ca2d382c61dc815e076936a08e83123e18cc20b3857200e8ea23a783d208282fa2dd969e358813269d9b3200f9b810b1d5361dc81024c0815e076936a08e83123e18cc200796ee19d80a60ca81ca58082f25b28b4e2a8803a3a782a762b8a21076df7e19d410300792c22f6867502ddb5e6c88b96134a19e6e0401f00780b604082a607680390a9c0b62de867600780a60a998c28148b690a9c6760298b7a02d9e5a14641db19d801e029832a2a98d063579fae3159cd634c8e363df96e9040e19e4d240b719d80a60ca82c658081da19d80a60078b7a858942a124948a5138c5681582a65bc82c6580876e39e969e0caa05a5b28b4a00e80b68549afa04c930102dc67650a80a60ca810219d9f7e4da8b32029832a49283b6180853e0ba835a1f7930218880b60279811124c0025bc8b7a19d801e858942a0b196021db969e029832a534835a4c081325da9afa1f784fa13b84990b1c2ce7cb9dee17c8c750a9c69e19d41c35408dee1538e69007c6767df8b7219da16219d869e4da942a08c82a658082be0708b7219d80a60ca87ea515872e4c0830a3e3822e54d8b6a116857205788566ef8d6e0078182252967e80c80ca67f42a74da81c22dc8676029832a3a19f8e12482ce4ac88325ba942a0c19302463866254d857205798de6f187f206041c319d9f7e1a496022dc8676029936a07082a6185823a174a05a7a285e62f596ca50a862a0ad82c65138aa21d79fca37b8de23e296ea1768f763fe8e1219886b20a0862600e87d61b38635174c6761a78676029832a1a4960254d845a2dc8b6a0a9936a18385d200e460f1858676029924a4538202107857e5ba86622a645d319d80a60ca8dee18096ea1989cb61369af10a9d36a19d83065bc86925808fca50a93223e1900e1db8e7a0af867a0708b72029832a54d8b6a1169c421b785aa0a996ea37b953218342a719d80a60ca845a3909c521078275)))) (q (q (q (ReplayFast.packedGroup 6 0x17d860203981073988295039ccc60a540b329a8a5622e842a22d40530088d3a2dda16201480b20da9a1a0d8864a633885a7f487ee0ba89b617c80e6101986a1e840e7029810606080e6079816a22a8e4246c40e706080e6390816a1a684b607c40e713884b61ad40b302980b20e384f901bc14a01b40b30148dee0088b7685880a60e3803a0d284621c7876611680e601bdcbe13684a9014c0222dda16234e80a60c7848a5138ebe5c68e6e0d8835a165834a4b784621c789b20af860a1d9845a3e185aa10240230298052008825a6308175008c0520e280a601b8b7a02c81ca00b8022151860205ddf2e0e340b301480a6341806e1a78b7a5118c561fa9f2e1638261023c4c223d406f1a7805234180a617681fe3178c561fa858e080405301484fa08785fa01480a602c85fe13e821e180996e0ab806e6baa1c231783b209684822de8db61be870215786220ed842a0fd8516151859e1bf8c26023852a55840b30ab806e01484fa08780a618085ee0ba835a0d8903e31784ce09694461208b7a34082fa1a782ca0b58f0202c81750b5dd5a03da09a0b540b327a8f0203a80b217842af01484fa08786020ba820f0d8803901bc05213e821e02986020ba836201b849e00e406f0ab805213e821e029860265b85ee1e99b1e6a09b1607d86ce0968e9636d87221a78c6240685fe01b8fee3c48f6a0ef85b208386622f18bce0ea8cb216f42af029805213e821e18082ea0d884b600e421f01484fa31780a6129821e09694462de82ae0b784b612898ea7b682e271842df029825a014821e13e8c5e5118b7a12982de5db9eda0b89a9d0b7c0a601484fa0878c5e0ab825a5118b7a129849e5df9eda0b89aa10abc0a6096805208784fa31794462de84a60009eda0b89a9a01484fa08780a60968b7a317944612980027b682e270e84ce711421f029996e39a8259070d35e4c585664d9405302980520ba81c218094ea09641f31369ba5070c05209d414b39284b612a4053029825a014836200e87de1f8833e0d480a62de86760708ce633f8cfa3af82ae106860217b83ee190814a07c9b4a6709ae26a39b4209b861a087933507cd4e61b281f24cf99ca6a4826e1ac414b6be9b0e66d9ad6539809605242af302867602984aa15f837107cc6ca4e541c31f780520d8803a1f880a612381f204184e212a8e4202982ae51185265408ed65c140530d8803a02984b613687de1f8833e01481c21b78b7a3af8e821238e5a07c837272f41f30298c5e51141c302987de19d8259014c7de0298c5601482ce19d8cd207f405302987de0d8803a12d84da1f8835a0cf825a0d984ea01485ee72f81c20dc40530968b7a315944612d8002136805260c9cbe72c9eda1da86c60b882de07c405310686020fb8642014833253981320e19409014c6be7049d7e6819d720de8f6201443030c0843d178c4fa02984ce12d866a18e9d667438c82178466b13384b675245e302985e21e9861a87b8fbe401866a19b862238e860213246ff1bf9ad51c0cc621279afd1bec6fa6c345bf6c185be6da46ff6b6849e6b746fb6cd849e6dc46ef18383026c844ab3929afa12a9abd130d76e1309755080c60a1b88201149c52612d84aa6b346df09680a515bc56e4b64303133849e6be41670c093b2059940d09dc27602944e31389b451b6dd026e084da785419b0668bae4a746d703d9ff60b546bf74984b674546bb2d8a04a85982ca0a940bb29c8a6a28280b91a5d47a02941e70798699041cef204184b61a546b772d9af21369d791acde0212d9b551a8d95a5e884da614469b6999a5e12a9a6d1a5c4aa6b142af0ab848111dc06a3678475074c0a60d88b6221687ee0bd86ee074469357a95861d7940118dcd0631781fd17fdaf26c6849e6d145bf1279b2d167ce426c144e36bc84aa6ad447701a847640782a5041c1066c141cb34181c9117c45e13843db2de817305c8ec1054cdc205443770dd83d9016c05a17f40c70e280c5163c58e029459316f80a5072c1ca02942270c781c1068c67e167416b45092f64a6816a4af419b0638cea2eb941902ec0ba01240a361f988a3aa986d01dcb262c886361649955004c07600480a206699cd01dc1a201d42170898216012468b085822609446836e184d26ca40a30288afe004463766599922ce40a32bf80a1031cc8603143ab180842a17e8c790bbc5c20ea42df37b82ed06dc93a0b7419b069819a66e41a3068863501dda7206d807519ec91e43e46773a1828518dcafe69c81926ca462b317814d179cc5e179462730c8bd1183ddc66d784a276245ff309887a33b455f4df855e087934245b8eee15f9375157c21e34543573898df2182434f7aa80fa157421f0d3937a45b857e087434f3b880cd0cac0ee0d5421f37580cd010c0e2010916a838821e28a86ae0d340870218329125c49618a43ab0ea832905cc49605c45e71258da1176c49646a441312584110f9c4960f940a70298329074c49607445d312594c5171c496) (ReplayFast.packedGroup 6 0x2eca6e29c82c608d83ee020841a0e08b1229a8a5602e80c602c81de09f4003000823501dcebe4b0400301d82c61808b262c080e60008cfa3af8629039cb2a2c082f5000c38201d841a02083ee02e80c602c803e29b80760b183ee1078a6a2958a722c48382106808202e80c602c81de000841617a864e1808e62082804a2c889fe2c080e60969f6a25f810609f812e06094e653381421d686924289a2621e8ad504bcb02858410729a8a6e29c8a5665184b65e140e72c986022c08ebd02ccb2a2c880b1031c3ee10782c629a8a6e14880f232a40bb17a86022ca8b262c0870a3af8a7d01dc1f201d40b304b80b901dc0766488b022ca995a02c80020be83ee61f80c6105993e18682b20df89fe012901666087fa180814a30e8da603986c23b28ff66918fbe42f810633982fe5fa40c72818c8231f99a26648c52031410761f809a0f540e7369861a03c846666897ea320855a02683763398bc102cd95a648841664f89fe01290166608b222c089362ca8b26115816a1b3870a02987c613c40770fb841a08d8b222c089fe012901624d8b2a2c980e60ac80021c286023b180765e3977e5dd81461b395e501dcb262ca82b21c2800229b8a72105864e2c88b0227f804a40589363b1807602c994e0a6993502cca6e29c864e01988fe07f8f4656340772c98b2a0ac870a27f804a40584160008b023b180b207981762c08b2a21e841e01d40e7106823629b8a72105864e2c88b0227f804a40589362ca8b26039810607286021868ec608084e6653972e23f957a563887a3c68075080c9fe01290165e38146563881656041ff0449eea3ce8f4a7be8f2211b86261b38eaa64941cb5de84e664a410764584e65dd40e761b84e65d7404b0a58049028ca6a29b81c9012c04a27f90f202880e610781067bc416b087995a12f977d039c0e6090804a27f90f205a8586113416b2c88b022278931039c13e0398e9629f8109028c23601280a603989fe43c8a6a2958602028829279d803a3a7814b5eb84e666a40a329b80a61808f3e0128242039808a27f90f22ca8a0a2c081fe04280a2041844e03a825279f82f6858836200e8e9e111816a5fd40a307f8a6e29c824217a864e18080e60809a52028814a3aa8efe0c1424303989fe01290f229a8a560fb83fa0fd88c624682620298236090860205197a1098cb2a2c082fa27f804a43c83fa29a8a560fd88c627280e63a58a6e1808261039c0e61808235039c0e617d82350a5c04a27f90f22ca85f686b420329a89fe295804a0a4810a333852107fc20263740e703981f317a8235041ca6a29589ce65440e704f810615a80e609081f2134977d039c04a29b810615a89fe43c8a6a29c8a5624680e6000852233388c60fd864e07f82020c1861a64584ce5dd420364a84ce5de41ff5d784ce61b41f315a814b09097a1041c04a2c989fe29a8a6e29c8b0229581063cf814a0a48f1a0fb8ec664f992218f864e080987d052c10604f886e64498de635990a36980e6000852231b8cce6408e3e3088cba4418dc9041c9fe01290f22c98b2229b8b022958d223b1814a64a98de07c80a604141f31399779052cb262c08d223b189fe01290f229a8a6e29c8a5607c8f3e07f8f1a10683ee231864e272814a1398039052d7ae5dd979a052975d080c61a56f41ff348820107ccd2207c81fd098cf3e0a541ff0298b262c08ec601281fe161991229b8a56398990238f966907fc0a62c98b023b189fe01290f22c88a6e295810507cc0a62c98b023488ec601289fe43c8b2229b8a5607c81070ac8586153810507cc7c663a404b012813d079c3925cf40b3079994e02c977d079ca6e29c864e07981f23aa829a07f9776098975d0a6d91e61e82631b3861a55a41f366181fe5eb41e75de81fe64d414b1868e3e56f404b079804902dc2425df97a2134976d012ca6e295823617d860202d8a6a23080e600080820128a0a0ee88620fd8252052824207c8521090c24219498e9090c4ce139990902dc0e6000823617a860217d808201283822c98a0629a8a6e29c8b02295842a22ea19e3cf83fa09085523b1826203980022ca8b020bd829a0a5804626f82ae02e847e1e680b50abc0e60008b2a2c99cba87a80b71cc98f602d84ce651429b2ca8b020bd83624b042632ca8b0227582960d682f5087c4ba12d97a1080d8ea64284e65db41ff01988fe0a689ed07cc48232a41e729a8a56107841a23041cb32a8d1d05dd9863aa994d051d77e3aa97ad02cc112051404b2ca8b020be8b222c0893617a85f602c86020e08a0629a8a5601288c21548f1a341810b0398001012c0b218085f617a808223b886e0e08a0a10a83f603a841a012810a03980021a28a7e3a5814a05d98fe64498de635990230e80663698e3e20990363724177133994e65997d630e8196873414b5eb978e5de976e5d7979a5d08c3a38f8885039c0e65df849e5db40e712d84a263a40b302c89ca0e08b2a2c88a0629b8b0229580a624d80ee146a1ae)) (q (ReplayFast.packedGroup 6 0x5bd403f008800a00f9f2e0b3905500fc69e00392ca01487a6028833e00f92dd016c2fa1518b3203a8cf1014caca003c00a1e985a21078bca00392de620803f0d2801a007400f002869e2dc87ee003a1621e8400f0ba89520ed83ba0e0860217a81ea07f8589002c03e13e850a002805200387e2036400b7cb8e860b3800900fc03e013c6aa028403f00f832645a403f197827e13e40171579e765979636587888a01193ed003d71a1f88051002c28631d87821f785f2726400702c803a0029dd60019bf60659b6d001c0060d09c91001c00e0019e460ab9f75003c00a0169dd5002c0d20039a3a10d800a78e400f0019e460139bf66db81ae5b99e31002c04e6fd800679196e60139bf6027800a74d8c7e0019e4606d9b6e78c9c9200f9e161069cf614280620e9a1f23e68fae1b09f02436908210b9dfe18791ce005800e789846a01f9dea1738251013c1b66db800a74d809a0649a3a1069b6e73d850a018843610b9e3a77f82d63e69f024739fce78586161869dea1b88791005cc2a21c8cb5002c006791840268e800a0fb80166fd81926db40173278962142400b100804e68e4007002806600583ee0014017019800a0fb806600582ae775824e14d851e14c856e6fd9d9a0809e15019dd360199dd6001852a09340077758006016de3206c9b6d013de3206b9b6d005c13e00240070019a3a0199dd62db80d200582ae4b640170059dfe01987ce77540273078499005c00668e8066775800a10983f278e9d36016852a2559e263ed8fc224e8f663cd829a6db88ee17d804e294813a707886e00582124054007019849a002802674d842200140270fd8009001c0266db8066775807a3ed893a0229bf6065810e001408b019802601e9f023f69dd614a9dfe1a39e161ed858101eddd63209dfe103a23e785868e6fd40270028066775842a78e8c7210883f677f9d360099bf601e9e4a0f390c27c0840e0f29e1677a86e2119407b002807a10a9e3a1089dfe0fd9d360099bf602782520ab860217b82d2312402700280263ed8fc643890820f39e4a1809c1e17b9dea18681f616e8bc63908885019dc92002806602482b1019c00a7668416106841e0fb9dfe68e9e3a74d922a02585428838fc23f18f3642080660229e26309887a32e9a5a16b9c1e1809e49022c00a0228c6a0a49a5a70786020a540670029d9a1069a3a0fb9d36150a20e3ed8f0e10784167248cf623b9b6e0448472019803e0999bf5019dd9a150a20e3ef900677f800a78597e618785ee17a9e4a70785ae09b8671001c00a04d800601988ee8719e25015c0e200e400b0cd9c92015800a024c2ae083827d015cc8231c82c5002db6e73d800a78e840610c9d361729dfe02482ca73d400b0029a3a73d80563e69f0202482f60b79d350bdd72a1558d0d0b7c3fe2c79dfd06dc2ae09f400b06d843678e82ae09f9cf630a809210b9dfe0e68f9a7c0840274d800a3c5924276642c70b19e390b5c39673d42cb3c58d0d093c2ae4ae41b700e81172e680cd02cc2ae02c40d300e836272440936fd82ae6db833602480d268e8192045803a0939a1a52284fd045c2ae09f840674da23e06d8fb5034c33610d80930349e2678e9cf630a9b6e018811668e8192024887a0e841170cd840273d9e3a30a9b6e018920d034de3a0349b6e73d8c2a0cd81160ff9d35034dcf678e8c2a6db80620cd9dfe0b29a3a06480920b79c1e0bd80d221b82d60a39e490bddcf66db806256e8f2d0b7c06209b875243542d778e8c7230a85ae55d94c1045c06204542cb73d840248342c71019d350abdc920d780390a6c0be78e83c631f805a5ca844e7898fc67bd908221b85fa0a5ccb63089e490a4c86e21e8842789426318084fa34183d2023c60213e87623ac808e04a425f49c92623bb91fd095c6e240c8bc1093c362812424b1a884de1399755090c38a25a88e621a825108fc32250b41072d7810508dc486152414f341814d089c41e56c421f087825620f84e6092421f097823d080c0a611987820c441ff38a83dd07cc1f27249c661339aa907cc1f2139864507cdc621359aa107ac53e5c641c34bf81c209a9421079c60e0c086ed077cb062dd8f0105aded605a8505073c0a685b82fa0b0873d072c79e05fc5f25ce40873ae80863af41771aba07610a861105acb9a06380d501bc06e392414b7699a0621e9da901cc3820e28071051ca8212c414365b973904bc6da04b84e61379abd04bcd0a739410728f8495039c21a29e40df10d81cd023c08e23d84ce1369835031c70e05f40bb2d8847502cc0760128d35020cdee1aa80dd01dc0761a98081028cdee0c7857d020c08201d80a2332976237b8225028c0762f2808301d9a1a2ec40774b7804b2e680d5000c002295885a1058b2a2c98a6e2c082fa1808e5e01d40032ca8b020be841a020841e27f804a405800202e8b222c089365a680c60e080e607a80b216d827e0ac83c20fb80a102cc3820fb80b209f82b1031c24e5e397a223c9795) (ReplayFast.packedGroup 6 0x272803201580f5001c05203980fe067828a03c8006126811e04180b615e98f207c803a2e88125041c05206780f2126811e041803903cc0f2014819e12484f903cc05203980fe03c825903fd8ea06a977d03ccc5e01480f25118cfe13a84a6067803a36d8b5e7c39eda0988dee04680fe33899d6810831a06040ff00e84a601480e6067828a01180e20ba8ba603d8032603814623040f7032855d03cc052124819d039c19e0a29a0e5cb973266f80e613184a200199f26808d0604781da03c815618d40f32448a7629f40eb6668031039da0e13599bd014c04a002401b08185c20148019005c20a05440030008015036c00218b40d3000825d033c00207240c3000873d02ec00246640b7000919d02cc0020b940ab00091fd029c00209f409f000962d026c00258d40970009661024c0021e6408f00094fd022c0024fb4087000879d01fc002597407b000963d01dc002599407300095d501ac0025c84067199874100bc25a1c5802d00cc0325a240631d39821014c05217086861bc81d6016c2da0a840530d395f100cc05200c8ee600292120209685014c0fe00c403f058a0ce35e996900cc002587402f3498005009cb5e2b497b237b8086277402308e8b3d006c2ce14b401308c9269002c00245a804e002400f000878d002cfa6000cd1a1a78012000800e0028795000c36200480020748695004c116003801a5ee8011006c00e00880a62dd82ce0be80123a19f2e09887de05f40134b0800b0028012029801a174800e104950214e814e00882ce0a187de5c640130008336029802e01a838a009803a002800e00095fe0b38b76535824a0be89360f985a60e7845e11f8e8a004859679f828d00bc00214240130048bb1009c00a0038002029863200993ce033830657f84420d187de1dc812d002c00e000800a28f402703d89ea0eb400b029802234e800a2dc838a79682362958a5a04a401f0239ded006c00e1fa8002029801a1b8860618282620cd401b00084f9004c19a0598ee22e7400300680021f7811600f801e0ba400345e8002003803e00c80a60b38b7601c400301d80a6006849a02d869e1fd803e00c863200083fa257821e72e811e2e485a5000c0a6006872e000803e00387821e1869e1fd8be2016863200b849a396844e18085920098012077a16d00bc49a0ed83ba1a78382029842a0fd8ff20878316344802e014405b4ab803a12684563e4823e07b8572057938e3e3822e158861a6c584e676e4053166818900cc022014869e1fd83b6006800e1e180a600f849a18c92c22ec80320fd8ff208785c651791b62244033126806a0169cba00980320cb844e51a8241016c0123c089ea140945d014c0a612680b60068b8e02e401b01499ea000803e1a787ea006801f180801d014d9ea003403f003803e0088b720869e5900fc0e6003400300385ee0008eba7968b72008400300385ce17085de000806600e805a00f85ee17a85aa1b080a61e982ce80b95fe0bea1c20ba835a1c889262dd901a40490f24428052018807a6d49b5a6d38c2e2858dce50985665b4407b139807a781969901ec4e604c9e064bf406370684e66a140530188051019c0a61fa825612640630d680a615a943e4cc85665ab927e49e93124e0a07206f8066030826e4278f060ae81f9000c00e000802217785ea17085ce02987ea09586e61ba810a129867a2488439000c5ea018800e29f816e01f8001016c5ee177800e17085ce016816e01e808a29f82ce000408b00e8e9e3a8807a00385ce17085de17b805a00f9e0a79483ee750861e07b407f0b3800d000cc5e2c3800213d80a501ec00e17385c217785ee01685ea018c7de0ba405b02987ea09582aa132403f02985ee1778e5a10a803a17a9f3e05d800e17085ce08987ea09586220ce401f08992c1006c2ea1f78141003c0a601880222dd800e317803e05b800200684f60b0807a50f801a078801a0038062317803e168841a42b80a6000816e0088b7613d82c21a7805a29f801e01e938609a87ee1e8970a5528eea116970267793ce040407b029803a0068712078405b006930a029803a1c492d500fc05a006c062006803d01cc62a29f8cfe34084a60428b39016e186018800e4b287da0d6835200e83820088b7602983b6179862a29f92c20ce8cfe34084a60428a322ce82e214f8622016809e02a400f006800e13e401b029838e018400f01880a60e38062008800e16882760d4801a00740631a780721688061019d23604c9029018df7e019801e01887ee006c33e00e80a61e9a0fa0788bb218c83462ab87123b3801a5a9406301c806602987de4b0806211040737df801e02994561fd833e12682a600b846603c82f201e8f0225f83360ee83b612682f201c8b7624d8546204820a180822a2b58846070889a2278f3e3ec844e38783e901ec07a17586d501ec07a01f836e6d9407f139868101ec03a77884ce6e1406702980663ae824625340670f680a5018c2ea1808225014d5aa4dc8662))) (ReplayFast.packedGroup 6 0x20118009000c00200480164438016001801200280e2157800e2a880021d580e21578b9a03580da3b98b4679d9ffe5af810225f81620a74017001801200280e2157800e2a88b9a035818e00094420368b4679d9ffe4e896c200c897e0329e421ee829d001c002036801200580be00680060c194421d1800a038855e1968b9a03580ca00c818e1aa8cde60393a202181826f7401b0048ee600280e215780060c1823a2e680d600580ca00c80be004800250f970a5a98eee5c08cde60396be262803e55240070028b9a03580e2157801603280322b380be004800e283818e2d8800219f801e008800604f82ee11e805e6758182143801a0c3821661180fa142401b170867e3888cde0d58019001c716001401b19f9e820b3813e478844a0f88019008c00a2e680d6038855e00580ca00c80120038a0e000943e5c296a65528eee01897023e38022419803a5af401f0028b9a03580e215780160328032004800e2838002007943e5c296a65848b4a3bb82be39e970229080225af401f0048ee60028b9a03580e215780160328032004800e28394425aa96163be8a465c180225b04017004800e00280e22e680d6157800200786661968306009970a51096aa5c18b4e08c802e2b48e2200580c2585954e024870e15d9dc60379a29009c01200280e2157801e1968306199800e2e680d6000802a08c80265a997022d280365848016552816a04c806205781ba3e340372b496a62d28aa228382be6888e7a2908f863e296be330904a0088032205899e08880ae22340273b98011008cad238887ae12b40170bb801611e401f004800a038855e0038b9a0358b62000801e008802600ac012000910d009caa208c87560a08f6e3dc8186408a1020c2816206981962ba8af23b996a65af890620580e9008c0120028b9a035801e15d954d007c01200280e2157800e2a88b9a035818e2d88002008970a51096aa2d3802e08c80c60a096163db8f720618cc2068801e0c180327f9999a4e84023004800a038855e0038aa22e680d62d880020368ee67ff943e5a9897e08c87560a084523db8f7a5af81863d5999a00c81c604c801f08c827208281ce0be82b60c24013002801279d801201d808a003800a2e680d600080da337809e038855e08c8a0e0078df2669809a262803e023401f1aa9119004c00e00080962d3800a038855e022823201d8aa22e680d60638032032801e02780ba02c80b608280da1aa802232b8e5a3708a1a004906d008c88e05690463709022184890a04f401f00c8002022800a038855e0038aa227c80e215782322e28b9a03580da7ff8b462b4897e0488099003c002003804a01e400f000800e43296dd003c04a000c05203c80561578232008800e02a8b7a002803639b8b363a1807203082be5548f86000802a01e801e0278b82026999a00c926a19580a1007cb7a00780ee1bd9e7686b828e3ae4003003800a00780260ca8001009c0363a180c20638056157800e01c955239b807e3e182be009800a41b90422de8232008809e816807a2e0809a666803202c80ca49a8222390880100dc056003855e009800a41b807608c8036023a0ce3e3906601380428168079013c01e13b4043003807e2de809e00e809a3af999a37080ba79b403737b9f0d009c0761578232004c186004402300380563db818601d80421578232004e0ce023400f002805a00380125858eee2ac960d004c00e0028ab2015800a038855e6888f8a3dd800e816867e01a800a2e680d6063805a0308056038855e2d7801e02480125c1954605780220ca999a5a880ce00c98da1f18816783402336581823f996b9004c05a024800a2e680d606380c201580e21578eee199954e004815e00c9bde00d8181003c056016804e0028b9a035818e03080e2157801e0c1800e196806e0af9a223e2a05a3dd8ffa008803200d9e760608026033806a5aa954e4e896c25c18b4a0199be61b48a4101bc00a5858eee020960d01ad6de3bb96d5013c04e034405b00280e21578e865d282ce0078b5e814817a01b8656196830647885c20818952016806901bc00a038801e014855e39d805601b80a683880cf3bb823200295465a8a0ce3e28f8e3dd9066004803a00c80365ae40a70078052038855e553a0e201897063e28aba3dd827a08282ed01bc00a3a19f0e3a180ce77b4057464944215f806d00ec98a613401f029801e0e3803a04284a600780e60028046015401f00e801d03cc0e200240a700e80e605c849900ec03a002406f50e8eee022403b011803a03c80a60d797ba02480c201b40f3029800a011803a0d788a20c997ba00c9ef6107841a02480c205280f2001403b002803a02940f312d9b7e6de887a67040e72d7800902dcab61448a1d007c01e7cb405704a80c202481e5001c006014818e029404b28c80d900ec35e1ae4007001818e0128039001c052039803a0a28006)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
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
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z815:=zu 15 1 [13,11,31] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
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
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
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
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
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
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1454:=zu 27 1 [25,19,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1457:=zu 27 1 [31,19,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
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
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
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
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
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
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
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
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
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
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  intro h16 h56 h64 h70 h78 h84 h87 h90 h94 h120 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s25671 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 27 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u84 Z1021 84),(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.2.1.1.1,(zp false [6,39,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u84 Z187 84),(zb 57 0 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1144 u70 70),(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1964,(zp false [23,51] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.1.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (R (zp true [31,55] [32] 0 1 (by decide)) u56 56) u120 120),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u90 Z1353 90),(R (R (zp true [28,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u90 Z2991 90),(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z724,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z724,Z724⟩,⟨(R Z1515 u94 94),(R (R (zp true [55,59,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(R u64 (zu 63 0 [59,47,31] (by decide)) 64)⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 35 0 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u84 Z1037 84),(R (R (R (zp true [14,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1780,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1780,Z1780⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R Z271 u14 14),(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1161,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u127 127),Z1161,Z1161⟩,⟨Z2006,(zp false [27,54] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2770,(zp false [18,53,57] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1407,(zp true [31,41,59] [] 0 0 (by decide)),Z1407,Z1407⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u64 Z3070 64),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u78 Z807 78),(R (R (zp true [11,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1577,(R (zp false [5,6] [40] 1 0 (by decide)) u70 70),Z1577,Z1577⟩,⟨bk45.2.2.1.1.1,(R (zp false [5,24,30] [] 0 0 (by decide)) u70 70),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zb 5 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 42 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1089 u87 87),(R (R (zp true [21,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1858,(zp false [18,53] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1223 u20 20) u56 56),(zp true [26,35,61] [] 0 0 (by decide)),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2050,(zp false [33,53] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨(R Z2809 u56 56),(zp false [20,27,51] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [59,61] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u90 Z1442 90),(R (R (zp true [35,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,bk109.2.2.2.1.1⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,59,61] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1599,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),Z1599,Z1599⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 14 0 (by decide))⟩⟩,⟨⟨⟨Z152,(zb 51 0 (by decide)),Z152,Z152⟩,⟨Z1106,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1106,Z1106⟩,⟨Z1887,(zp false [20,51] [46] 0 1 (by decide)),Z1887,Z1887⟩,⟨(R (R Z2654 u20 20) u56 56),(zp false [17,20,39] [] 0 0 (by decide)),(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u90 Z1281 90),(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2082,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z2082,Z2082⟩,⟨Z2946,(zp false [23,27,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [7,22,61] [] 0 0 (by decide)) u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1466,(R (R (R (zp true [38,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),Z1466,Z1466⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,(R (R (zl 61 1 [60,63,53,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R u90 Z927 90),(R (R (zp true [14,22,62] [] 0 0 (by decide)) u87 87) u127 127),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1636,(zp false [6,20] [40] 1 0 (by decide)),Z1636,Z1636⟩,⟨bk49.1.1.1.2.1,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zb 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 29 0 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨(R u84 Z1025 84),(R (R (zp true [14,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1731,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),Z1731,Z1731⟩,⟨bk113.1.2.1.1.2.1,(zp false [9,20,30] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1149,(R (R (R (zp true [22,37,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1149,Z1149⟩,⟨Z1972,(zp false [23,57] [40] 1 0 (by decide)),Z1972,Z1972⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (zp true [35,55] [16] 1 0 (by decide)) u56 56) u120 120),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (zp true [28,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2173,(zp false [3,23,39] [] 0 0 (by decide)),Z2173,Z2173⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R Z749 u16 16),(zp true [7,59,61] [] 0 0 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1528,(zp false [20] [40,46] 1 0 (by decide)),Z1528,Z1528⟩,⟨bk109.2.1.1.2.2.1,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 36 5 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨(R u84 Z1041 84),(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨bk43.1.1.2.1.2.2,(zp false [17,53] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z302,(zp true [7,37] [32] 0 1 (by decide)),Z302,Z302⟩,⟨Z1165,(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),Z1165,Z1165⟩,⟨Z2021,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2021,Z2021⟩,⟨Z2780,(zp false [20,23,30] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [47,55] [32] 0 1 (by decide)) u56 56) u120 120),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1411,(zp true [31,47,59] [] 0 0 (by decide)),Z1411,Z1411⟩,⟨(R u43 Z2225 43),(zp false [3,39,53] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3094,(zp false [30,53,57] [] 0 0 (by decide)),Z3094,Z3094⟩⟩,⟨⟨(R u78 Z815 78),(R (R (zp true [11,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1581,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u70 70),Z1581,Z1581⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 7 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 44 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1094 u87 87),(zp true [21,41,47] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1866,(zp false [20,23] [46] 0 1 (by decide)),Z1866,Z1866⟩,⟨bk113.2.1.2.1.1,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z354,(R (R (zp true [14,55] [16] 1 0 (by decide)) u56 56) u120 120),Z354,Z354⟩,⟨(R (R Z1227 u20 20) u56 56),(R (zp true [26,37,62] [] 0 0 (by decide)) u127 127),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2056,(zp false [51,53] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨(R (R Z2836 u87 87) u120 120),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z596,(zp true [7,14,26] [] 0 0 (by decide)),Z596,Z596⟩,⟨(R u84 Z1447 84),(R (zp true [35,61,62] [] 0 0 (by decide)) u127 127),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨Z2242,(R (zp false [5,9,54] [] 0 0 (by decide)) u70 70),Z2242,Z2242⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u127 127)⟩,⟨⟨Z883,(zp true [14,21,28] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R (R Z1620 u87 87) u127 127),(R (zp false [5,33] [46] 0 1 (by decide)) u70 70),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zb 14 4 (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 51 4 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1110,(R (zp true [22,26,61] [] 0 0 (by decide)) u87 87),Z1110,Z1110⟩,⟨bk45.1.1.2.2.1,(zp false [20,57] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2668,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2668,Z2668⟩⟩,⟨⟨Z386,(R (R (zp true [26,55] [32] 0 1 (by decide)) u56 56) u120 120),Z386,Z386⟩,⟨(R u90 Z1287 90),(zp true [28,31,41] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2090,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),Z2090,Z2090⟩,⟨Z2973,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z2973,Z2973⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,28,47] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1473,(zp true [41,47,61] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,(R u64 (zu 62 0 [63,58,54] (by decide)) 64)⟩,⟨⟨(R Z959 u20 20),(zp true [14,26,59] [] 0 0 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1646 u16 16),(zp false [6,27] [46] 0 1 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk49.1.1.2.2.2.2,(zp false [6,23,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(zb 20 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(m.conC 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u84 Z1029 84),(R (R (zp true [14,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1748,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),Z1748,Z1748⟩,⟨bk49.1.2.2.1.1,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 7 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1153,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1153,Z1153⟩,⟨Z1986,(zp false [24,53] [40] 1 0 (by decide)),Z1986,Z1986⟩,⟨Z2734,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u78 Z498 78),(zp true [37,61] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1371,(zp true [31,35,59] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨Z2178,(zp false [3,27,39] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z764,(zp true [11,21,47] [] 0 0 (by decide)),Z764,Z764⟩,⟨(R (R Z1542 u14 14) u26 26),(zp false [3,17] [46] 0 1 (by decide)),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 38 2 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1063,(R (zp true [21,22,61] [] 0 0 (by decide)) u87 87),Z1063,Z1063⟩,⟨bk107.1.1.2.2.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z309,(zp true [7,61] [32] 0 1 (by decide)),Z309,Z309⟩,⟨Z1169,(R (R (zp true [26,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1169,Z1169⟩,⟨Z2032,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),Z2032,Z2032⟩,⟨(R Z2784 u120 120),(zp false [20,23,53] [] 0 0 (by decide)),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [55,59] [16] 1 0 (by decide)) u56 56) u120 120),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1423,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1423,Z1423⟩,⟨bk107.2.1.1.1.1,(R (zp false [5,6,18] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,(zl 59 1 [58,57,51,43,27] (by decide))⟩,⟨⟨(R u78 Z819 78),(R (R (zp true [11,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1585,(R (zp false [5,18] [46] 0 1 (by decide)) u70 70),Z1585,Z1585⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(zb 9 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 47 2 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1098,(zp true [21,47,61] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1877,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z1877,Z1877⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z360,(zp true [21,31] [32] 0 1 (by decide)),Z360,Z360⟩,⟨(R u84 Z1244 84),(R (R (zp true [26,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2064,(zp false [53,54] [40] 1 0 (by decide)),Z2064,Z2064⟩,⟨Z2893,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z609,(R (zp true [7,14,62] [] 0 0 (by decide)) u127 127),Z609,Z609⟩,⟨(R u90 Z1451 90),(R (R (zp true [37,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨bk43.2.1.2.1.1,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u70 70) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R u64 (zu 61 0 [63,53,29] (by decide)) 64)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (zp true [14,21,62] [] 0 0 (by decide)) u127 127),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨Z2476,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Z2476,Z2476⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨(R u84 Z173 84),(zb 53 4 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1114,(R (R (R (zp true [22,28,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1114,Z1114⟩,⟨bk109.1.1.2.2.2.2,(zp false [23,27] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2675 u120 120),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z396,(R (R (zp true [28,55] [16] 1 0 (by decide)) u56 56) u120 120),Z396,Z396⟩,⟨(R u90 Z1336 90),(R (R (zp true [28,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R Z2099 u120 120),(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u90 Z2979 90),(zp false [23,39,53] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u78 Z698 78),(zp true [7,31,61] [] 0 0 (by decide)),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1503,(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),Z1503,Z1503⟩,⟨bk107.2.2.1.1.1,(R (zp false [5,18,30] [] 0 0 (by decide)) u70 70),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,(R u64 (zu 63 0 [62,61,47] (by decide)) 64)⟩,⟨⟨(R u84 Z971 84),(R (R (zp true [14,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1668,(zp false [6,39] [46] 0 1 (by decide)),Z1668,Z1668⟩,⟨bk113.1.1.1.2.2.1,(zp false [6,27,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 23 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 33 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u84 Z1033 84),(zp true [14,47,61] [] 0 0 (by decide)),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1768,(zp false [17,20] [46] 0 1 (by decide)),Z1768,Z1768⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z263,(zb 62 3 (by decide)),Z263,Z263⟩,⟨Z1157,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1157,Z1157⟩,⟨(R Z1993 u70 70),(zp false [27,30] [46] 0 1 (by decide)),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2757 u56 56),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [41,47] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1393,(zp true [31,37,59] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨Z2204,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),Z2204,Z2204⟩,⟨(R u64 Z3057 64),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z774,(zp true [11,26,61] [] 0 0 (by decide)),Z774,Z774⟩,⟨Z1573,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),Z1573,Z1573⟩,⟨bk109.1.2.1.1.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 3 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 41 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1068,(R (R (zp true [21,28,55] [] 0 0 (by decide)) u56 56) u120 120),Z1068,Z1068⟩,⟨Z1849,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z1849,Z1849⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z341,(R (R (zp true [11,55] [32] 0 0 (by decide)) u56 56) u120 120),Z341,Z341⟩,⟨Z1204,(R (R (zp true [26,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1204,Z1204⟩,⟨Z2046,(zp false [30,53] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2802,(zp false [20,24,30] [] 0 0 (by decide)),Z2802,Z2802⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R (zp true [55,62] [16] 1 0 (by decide)) u56 56) u120 120) u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1437 u20 20) u26 26),(R (zp true [31,61,62] [] 0 0 (by decide)) u127 127),(R (R Z1437 u20 20) u26 26),(R (R Z1437 u20 20) u26 26)⟩,⟨bk107.1.2.2.1.1,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [11,47,61] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1589,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),Z1589,Z1589⟩,⟨bk109.2.1.2.1.2,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zb 11 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 48 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1102,(R (R (R (zp true [21,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),Z1102,Z1102⟩,⟨Z1882,(zp false [20,33] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨(R (R Z2650 u20 20) u56 56),(zp false [17,20,24] [] 0 0 (by decide)),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩⟩,⟨⟨Z369,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),Z369,Z369⟩,⟨(R Z1275 u26 26),(R (R (zp true [26,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2076,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),Z2076,Z2076⟩,⟨bk113.2.2.2.1.2.1,(zp false [20,53,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z617,(R (zp true [7,21,62] [] 0 0 (by decide)) u127 127),Z617,Z617⟩,⟨(R u84 Z1456 84),(R (R (zp true [38,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨(R u84 Z922 84),(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨(R u64 Z1629 64),(R (zp false [5,57] [46] 0 1 (by decide)) u70 70),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2484 u128 128),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨(R u84 Z181 84),(m.conC 3 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1128,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),Z1128,Z1128⟩,⟨Z1955,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z1955,Z1955⟩,⟨bk49.2.2.1.2.2.1,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩⟩,⟨⟨(R Z402 u70 70),(zp true [31,38] [32] 0 1 (by decide)),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨(R u90 Z1343 90),(R (R (zp true [28,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u90 Z2987 90),(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (R (zp true [7,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1507,(R (R (R (zp true [47,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),Z1507,Z1507⟩,⟨bk45.1.2.1.2.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(R u64 (zu 63 0 [62,47,31] (by decide)) 64)⟩,⟨⟨(R u84 Z1017 84),(zp true [14,31,59] [] 0 0 (by decide)),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1675 u94 94) u128 128),(zp false [6,54] [46] 0 1 (by decide)),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 27 3 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u84 Z1022 84),(R (R (zp true [14,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,53,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z189,(zb 57 1 (by decide)),Z189,Z189⟩,⟨(R (R Z1145 u70 70) u94 94),(R (zp true [22,31,61] [] 0 0 (by decide)) u87 87),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1965,(zp false [23,51] [46] 0 1 (by decide)),Z1965,Z1965⟩,⟨bk113.2.2.1.1.1,(zp false [17,39,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z455,(zp true [31,59] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R (R u90 Z1354 90) u94 94),(zp true [28,47,61] [] 0 0 (by decide)),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,20,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2993,(zp false [27,33,53] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [7,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1516 u94 94),(R (R (R (zp true [55,59,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.1.2.2.2.1,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 0 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 35 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u84 Z1038 84),(zp true [14,59,61] [] 0 0 (by decide)),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1781,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1781,Z1781⟩,⟨bk113.1.2.2.1.1,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z272 u14 14),(zp true [7,28] [32] 0 1 (by decide)),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1162,(R (R (R (zp true [22,55,59] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1162,Z1162⟩,⟨Z2017,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z2017,Z2017⟩,⟨Z2777,(zp false [20,23,24] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [47,55] [16] 0 0 (by decide)) u56 56) u120 120),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1408,(zp true [31,41,61] [] 0 0 (by decide)),Z1408,Z1408⟩,⟨bk43.1.2.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z3080,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3080,Z3080⟩⟩,⟨⟨Z811,(zp true [11,31,59] [] 0 0 (by decide)),Z811,Z811⟩,⟨Z1578,(R (zp false [5,6] [46] 0 1 (by decide)) u70 70),Z1578,Z1578⟩,⟨bk45.2.2.1.1.2.2,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(zb 5 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 42 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R Z1090 u87 87),(R (R (zp true [21,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1859,(zp false [18,54] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z351 u87 87),(zp true [14,28] [32] 0 1 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1224 u20 20) u56 56),(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2051,(zp false [33,57] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨(R Z2810 u56 56),(zp false [20,27,57] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [61,62] [32] 0 1 (by decide)) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u90 Z1443 90),(R (R (zp true [35,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u70 70),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,bk109.2.2.1.2.2.2⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,61,62] [] 0 0 (by decide)) u127 127),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1601,(R (zp false [5,30] [40] 1 0 (by decide)) u70 70),Z1601,Z1601⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 14 1 (by decide))⟩⟩,⟨⟨⟨Z154,(zb 51 1 (by decide)),Z154,Z154⟩,⟨Z1107,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1107,Z1107⟩,⟨Z1888,(zp false [20,53] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2662,(zp false [17,20,51] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨(R Z379 u16 16),(R (R (zp true [22,62] [32] 0 1 (by decide)) u87 87) u127 127),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u90 Z1283 90),(R (zp true [26,61,62] [] 0 0 (by decide)) u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2084,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),Z2084,Z2084⟩,⟨Z2958,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [7,22,62] [] 0 0 (by decide)) u87 87) u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1467,(R (zp true [38,59,62] [] 0 0 (by decide)) u127 127),Z1467,Z1467⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,(R (zl 61 1 [60,57,53,45,29] (by decide)) u94 94)⟩,⟨⟨Z936,(zp true [14,26,28] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u64 Z1638 64),(zp false [6,20] [46] 0 1 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.1.1.1.2.2.1,(zp false [6,23,27] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zb 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 29 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R u84 Z1026 84),(zp true [14,38,59] [] 0 0 (by decide)),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1742,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z1742,Z1742⟩,⟨bk113.1.1.1.1.1,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 8 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1150,(R (R (zp true [22,37,62] [] 0 0 (by decide)) u87 87) u127 127),Z1150,Z1150⟩,⟨Z1975,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z1975,Z1975⟩,⟨bk113.2.1.2.2.2.2,(zp false [18,20,30] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R (zp true [35,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1360,(R (R (R (zp true [28,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),Z1360,Z1360⟩,⟨Z2175,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2175,Z2175⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z750,(zp true [11,14,41] [] 0 0 (by decide)),Z750,Z750⟩,⟨Z1534,(R (zp false [3,5] [46] 0 1 (by decide)) u70 70),Z1534,Z1534⟩,⟨bk109.2.1.1.2.1,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 37 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1042,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z1042,Z1042⟩,⟨Z1807,(zp false [17,53] [46] 0 1 (by decide)),Z1807,Z1807⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z305,(zp true [7,47] [32] 0 1 (by decide)),Z305,Z305⟩,⟨Z1166,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u87 87) u127 127),Z1166,Z1166⟩,⟨Z2022,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2022,Z2022⟩,⟨(R Z2781 u120 120),(zp false [20,23,33] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [47,59] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1413,(zp true [31,47,61] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,(R (zl 59 1 [58,57,63,51,43] (by decide)) u128 128)⟩,⟨⟨(R u78 Z816 78),(R (R (zp true [11,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1582,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z1582,Z1582⟩,⟨bk109.2.2.1.1.1,(R (zp false [5,27,54] [] 0 0 (by decide)) u70 70),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,(zb 7 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1095,(R (R (zp true [21,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1095,Z1095⟩,⟨Z1874,(zp false [20,24] [40] 1 0 (by decide)),Z1874,Z1874⟩,⟨bk113.2.1.1.2.2.1,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z356,(R (R (zp true [14,55] [32] 0 1 (by decide)) u56 56) u120 120),Z356,Z356⟩,⟨(R u84 Z1238 84),(R (R (zp true [26,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2058,(zp false [51,53] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨(R (R (R Z2837 u87 87) u120 120) u127 127),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R (R Z2837 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z602,(R (R (zp true [7,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z602,Z602⟩,⟨(R u84 Z1448 84),(R (R (zp true [37,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R (zp true [14,21,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,⟨(R Z1621 u127 127),(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zb 14 5 (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 51 5 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1111,(R (R (zp true [22,26,62] [] 0 0 (by decide)) u87 87) u127 127),Z1111,Z1111⟩,⟨Z1913,(zp false [23,24] [40] 1 0 (by decide)),Z1913,Z1913⟩,⟨(R u84 Z2669 84),(zp false [17,23,51] [] 0 0 (by decide)),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z387,(R (zp true [26,62] [16] 1 0 (by decide)) u127 127),Z387,Z387⟩,⟨Z1293,(R (R (zp true [28,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1293,Z1293⟩,⟨Z2093,(zp false [3,6,39] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨Z2975,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z2975,Z2975⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,28,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1477,(R (R (zp true [41,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1477,Z1477⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [5,18,20] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,(R u64 (zu 62 0 [63,54,30] (by decide)) 64)⟩,⟨⟨(R Z960 u20 20),(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1656,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1656,Z1656⟩,⟨bk49.1.2.1.1.2.1,(zp false [6,24,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,(zb 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 31 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u84 Z1030 84),(zp true [14,41,61] [] 0 0 (by decide)),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1754,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z1754,Z1754⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 62 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1154,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z1154,Z1154⟩,⟨Z1990,(zp false [24,57] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨Z2754,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1383,(zp true [31,35,61] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2201,(zp false [3,27,57] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z767,(R (R (zp true [11,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z767,Z767⟩,⟨(R (R Z1544 u14 14) u26 26),(zp false [3,20] [40] 1 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk109.1.2.2.1.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 38 3 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1064,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u87 87) u127 127),Z1064,Z1064⟩,⟨bk107.1.1.2.2.2.2,(zp false [18,20] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z310,(R (zp true [7,62] [32] 0 1 (by decide)) u127 127),Z310,Z310⟩,⟨Z1172,(zp true [26,28,59] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z2041,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2041,Z2041⟩,⟨Z2785,(zp false [20,23,54] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨Z559,(R (R (zp true [55,59] [32] 0 1 (by decide)) u56 56) u120 120),Z559,Z559⟩,⟨Z1432,(R (R (R (zp true [31,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),Z1432,Z1432⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u128 128)⟩,⟨⟨Z822,(zp true [11,41,59] [] 0 0 (by decide)),Z822,Z822⟩,⟨Z1586,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z1586,Z1586⟩,⟨bk109.2.1.2.2.1,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zb 9 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 47 3 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1099,(R (zp true [21,47,62] [] 0 0 (by decide)) u127 127),Z1099,Z1099⟩,⟨Z1878,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z1878,Z1878⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z363,(R (R (zp true [21,55] [16] 1 0 (by decide)) u56 56) u120 120),Z363,Z363⟩,⟨(R (R Z1251 u87 87) u120 120),(zp true [26,47,59] [] 0 0 (by decide)),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2067,(zp false [53,54] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨bk49.2.2.2.1.1,(zp false [20,30,33] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z612,(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),Z612,Z612⟩,⟨(R u90 Z1452 90),(R (R (zp true [37,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R u64 (zu 61 0 [63,45,29] (by decide)) 64)⟩,⟨⟨(R Z908 u26 26),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1625,(R (zp false [5,53] [46] 0 1 (by decide)) u70 70),Z1625,Z1625⟩,⟨Z2479,(zp false [6,17,20] [] 0 0 (by decide)),Z2479,Z2479⟩,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨(R u84 Z175 84),(zb 53 5 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1115,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1115,Z1115⟩,⟨bk109.1.1.2.2.2.1,(R (zp false [23,29] [40] 0 0 (by decide)) u94 94),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2681,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z397,(R (R (zp true [28,55] [32] 0 1 (by decide)) u56 56) u120 120),Z397,Z397⟩,⟨(R u90 Z1337 90),(zp true [28,35,61] [] 0 0 (by decide)),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R Z2100 u120 120),(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2983,(zp false [23,53,54] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨(R u78 Z710 78),(R (zp true [7,31,62] [] 0 0 (by decide)) u127 127),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1504,(R (zp true [41,61,62] [] 0 0 (by decide)) u127 127),Z1504,Z1504⟩,⟨bk45.1.2.2.2.1,(R (zp false [5,18,54] [] 0 0 (by decide)) u70 70),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(R u64 (zu 63 0 [62,61,31] (by decide)) 64)⟩,⟨⟨Z982,(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),Z982,Z982⟩,⟨(R Z1672 u94 94),(zp false [6,51] [46] 0 1 (by decide)),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 24 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 33 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u84 Z1034 84),(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1771,(zp false [17,23] [40] 1 0 (by decide)),Z1771,Z1771⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R Z268 u14 14),(zb 62 4 (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1158,(R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1158,Z1158⟩,⟨(R Z1994 u70 70),(zp false [27,33] [40] 1 0 (by decide)),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2759,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z2759,Z2759⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (zp true [41,55] [16] 1 0 (by decide)) u56 56) u120 120),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1397,(R (R (zp true [31,38,55] [] 0 0 (by decide)) u56 56) u120 120),Z1397,Z1397⟩,⟨Z2206,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2206,Z2206⟩,⟨(R u64 Z3063 64),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u78 Z804 78),(R (zp true [11,26,62] [] 0 0 (by decide)) u127 127),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1574,(zp false [3,39] [40] 1 0 (by decide)),Z1574,Z1574⟩,⟨bk109.2.1.2.1.1,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 3 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 41 3 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1076,(R (zp true [21,28,62] [] 0 0 (by decide)) u127 127),Z1076,Z1076⟩,⟨Z1850,(zp false [18,30] [46] 0 1 (by decide)),Z1850,Z1850⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [15,27,33] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨(R Z347 u87 87),(R (R (zp true [11,55] [32] 0 1 (by decide)) u56 56) u120 120),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1209,(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),Z1209,Z1209⟩,⟨Z2047,(zp false [30,54] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2805,(zp false [20,24,53] [] 0 0 (by decide)),Z2805,Z2805⟩⟩,⟨⟨(R Z587 u16 16),(R (R (R (zp true [55,62] [32] 0 1 (by decide)) u56 56) u120 120) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1439 u20 20) u26 26),(R (R (zp true [35,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [11,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1590,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z1590,Z1590⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,(zb 11 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 48 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1103,(zp true [21,59,61] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1884,(zp false [20,39] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨(R (R Z2651 u20 20) u56 56),(zp false [17,20,27] [] 0 0 (by decide)),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z372,(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),Z372,Z372⟩,⟨(R Z1276 u26 26),(R (R (zp true [26,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2077,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z2077,Z2077⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z618,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),Z618,Z618⟩,⟨(R u84 Z1457 84),(R (R (zp true [38,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R (zl 61 1 [60,63,57,53,45] (by decide)) u128 128)⟩,⟨⟨(R u90 (R u84 Z923 84) 90),(R (R (R (zp true [14,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1630,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1630,Z1630⟩,⟨(R Z2485 u128 128),(zp false [6,18,53] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨Z182,(zb 54 5 (by decide)),Z182,Z182⟩,⟨Z1134,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1134,Z1134⟩,⟨Z1956,(zp false [23,30] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨bk49.2.2.1.2.1,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [31,41] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u90 Z1347 90),(R (R (zp true [28,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u90 Z2988 90),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(zp true [7,38,59] [] 0 0 (by decide)),(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1510,(zp true [47,59,61] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R u64 (zu 63 0 [61,59,47] (by decide)) 64)⟩,⟨⟨(R u84 Z1018 84),(zp true [14,31,61] [] 0 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R (R Z1677 u94 94) u128 128),(zp false [6,57] [40] 1 0 (by decide)),(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨bk113.1.1.2.2.1,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 27 5 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u84 Z1023 84),(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z194,(zb 57 2 (by decide)),Z194,Z194⟩,⟨(R (R Z1146 u70 70) u94 94),(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u127 127),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1966,(zp false [23,53] [40] 1 0 (by decide)),Z1966,Z1966⟩,⟨bk113.2.2.2.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z459,(zp true [31,61] [32] 0 1 (by decide)),Z459,Z459⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [3,20,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2999,(zp false [27,53,57] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [7,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1517 u94 94),(R (R (R (zp true [55,61,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.2.1.1.1.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 35 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1039 84),(R (zp true [14,59,62] [] 0 0 (by decide)) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1782,(zp false [17,30] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zp true [7,31] [32] 0 1 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1163,(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1163,Z1163⟩,⟨Z2018,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2018,Z2018⟩,⟨Z2778,(zp false [20,23,27] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [47,55] [16] 1 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1409,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),Z1409,Z1409⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,33,51] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3092,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3092,Z3092⟩⟩,⟨⟨Z812,(zp true [11,31,61] [] 0 0 (by decide)),Z812,Z812⟩,⟨Z1579,(R (zp false [5,9] [46] 0 1 (by decide)) u70 70),Z1579,Z1579⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 5 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 42 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R Z1091 u87 87),(zp true [21,38,59] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1862,(zp false [18,57] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z352 u87 87),(zp true [14,31] [32] 0 1 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1225 u56 56),(R (R (zp true [26,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2053,(zp false [39,53] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨(R (R Z2834 u120 120) u127 127),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z592,(R (R (zp true [7,11,55] [] 0 0 (by decide)) u56 56) u120 120),Z592,Z592⟩,⟨(R u84 Z1444 84),(R (R (R (zp true [35,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk109.2.2.1.2.2.1⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1604,(R (zp false [5,30] [46] 0 1 (by decide)) u70 70),Z1604,Z1604⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 14 2 (by decide))⟩⟩,⟨⟨⟨Z159,(zb 51 2 (by decide)),Z159,Z159⟩,⟨Z1108,(R (R (R (zp true [22,26,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1108,Z1108⟩,⟨Z1889,(zp false [20,54] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R u84 Z2663 84),(zp false [17,20,53] [] 0 0 (by decide)),(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨Z384,(zp true [26,47] [32] 0 1 (by decide)),Z384,Z384⟩,⟨(R u90 Z1284 90),(zp true [28,31,35] [] 0 0 (by decide)),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2086,(R (zp false [3,5,54] [] 0 0 (by decide)) u70 70),Z2086,Z2086⟩,⟨(R Z2968 u26 26),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [7,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1468,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1468,Z1468⟩,⟨bk107.2.1.2.1.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R (R (zl 61 1 [63,57,53,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R Z957 u20 20),(zp true [14,26,31] [] 0 0 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u64 Z1640 64),(zp false [6,23] [46] 0 1 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zb 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 29 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1027 84),(zp true [14,38,61] [] 0 0 (by decide)),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1745,(R (zp false [15,33] [40] 1 0 (by decide)) u16 16),Z1745,Z1745⟩,⟨(R u113 Z2521 113),(zp false [9,27,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 0 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1151,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1151,Z1151⟩,⟨Z1981,(R (zp false [24,29] [46] 0 1 (by decide)) u94 94),Z1981,Z1981⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u78 Z492 78),(R (R (zp true [37,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1362,(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),Z1362,Z1362⟩,⟨Z2176,(zp false [3,24,39] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z752,(R (R (zp true [11,14,55] [] 0 0 (by decide)) u56 56) u120 120),Z752,Z752⟩,⟨(R (R Z1540 u14 14) u26 26),(zp false [3,6] [46] 0 1 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 37 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1044,(R (R (R (zp true [21,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1044,Z1044⟩,⟨bk107.1.1.2.1.2.2,(zp false [17,54] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.1,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z306,(R (R (zp true [7,55] [16] 1 0 (by decide)) u56 56) u120 120),Z306,Z306⟩,⟨Z1167,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u127 127),Z1167,Z1167⟩,⟨Z2026,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2026,Z2026⟩,⟨(R Z2782 u120 120),(zp false [20,23,39] [] 0 0 (by decide)),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [47,61] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1419,(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),Z1419,Z1419⟩,⟨bk107.1.2.2.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u128 128)⟩,⟨⟨(R u78 Z817 78),(R (R (zp true [11,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1583,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z1583,Z1583⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,(zb 7 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 47 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1096,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1096,Z1096⟩,⟨Z1875,(zp false [20,27] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.1.2.1,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z357,(zp true [14,61] [32] 0 1 (by decide)),Z357,Z357⟩,⟨(R u84 Z1239 84),(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2060,(zp false [51,54] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨(R (R (R Z2838 u87 87) u120 120) u127 127),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R (R Z2838 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z603,(zp true [7,14,59] [] 0 0 (by decide)),Z603,Z603⟩,⟨Z1449,(R (R (zp true [37,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1449,Z1449⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R u64 (zu 61 0 [63,57,53] (by decide)) 64)⟩,⟨⟨(R (R Z905 u20 20) u26 26),(zp true [14,21,59] [] 0 0 (by decide)),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨(R (R Z1622 u87 87) u127 127),(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨Z2435,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2435,Z2435⟩,(zb 17 0 (by decide))⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 53 0 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1112,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),Z1112,Z1112⟩,⟨bk109.1.1.2.1.1,(zp false [23,24] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u84 Z2670 84),(zp false [17,23,53] [] 0 0 (by decide)),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z388,(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),Z388,Z388⟩,⟨Z1306,(zp true [28,31,59] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R Z2096 u120 120),(zp false [3,9,39] [] 0 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u90 Z2976 90),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u56 56) u120 120),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1490,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1490,Z1490⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩,⟨⟨Z962,(zp true [14,28,31] [] 0 0 (by decide)),Z962,Z962⟩,⟨Z1657,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1657,Z1657⟩,⟨(R u49 Z2505 49),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(m.conC 11 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨(R u84 Z1031 84),(R (R (zp true [14,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1755,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z1755,Z1755⟩,⟨bk49.1.2.1.2.1,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(m.conC 6 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1155,(R (R (zp true [22,38,62] [] 0 0 (by decide)) u87 87) u127 127),Z1155,Z1155⟩,⟨(R Z1991 u70 70),(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2755 u56 56),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R (zp true [38,55] [16] 1 0 (by decide)) u56 56) u120 120),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1391,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Z1391,Z1391⟩,⟨Z2202,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z2202,Z2202⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z772,(R (R (R (zp true [11,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z772,Z772⟩,⟨(R (R Z1545 u14 14) u26 26),(zp false [3,23] [46] 0 1 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 3 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 39 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1065,(R (R (zp true [21,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z1065,Z1065⟩,⟨bk107.1.1.2.2.2.1,(zp false [18,23] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z320,(R (R (zp true [11,55] [16] 0 0 (by decide)) u56 56) u120 120),Z320,Z320⟩,⟨Z1201,(zp true [26,28,61] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2043,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z2043,Z2043⟩,⟨(R Z2786 u120 120),(zp false [20,23,57] [] 0 0 (by decide)),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z565,(R (R (zp true [55,61] [16] 1 0 (by decide)) u56 56) u120 120),Z565,Z565⟩,⟨(R (R Z1434 u20 20) u26 26),(zp true [31,59,61] [] 0 0 (by decide)),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u128 128)⟩,⟨⟨Z823,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z823,Z823⟩,⟨Z1587,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z1587,Z1587⟩,⟨bk109.2.1.2.2.2.1,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 9 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 10 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1100,(R (R (zp true [21,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1100,Z1100⟩,⟨Z1879,(zp false [20,30] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨Z2626,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩⟩,⟨⟨Z365,(R (R (zp true [21,55] [32] 0 0 (by decide)) u56 56) u120 120),Z365,Z365⟩,⟨Z1254,(zp true [26,47,61] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R Z2074 u56 56),(zp false [53,57] [40] 1 0 (by decide)),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2916,(zp false [20,30,51] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨Z614,(zp true [7,21,31] [] 0 0 (by decide)),Z614,Z614⟩,⟨(R u90 (R u84 Z1454 84) 90),(R (R (R (zp true [37,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),(R u90 (R u84 Z1454 84) 90),(R u90 (R u84 Z1454 84) 90)⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u70 70),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨(R u90 (R u84 Z920 84) 90),(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1626,(R (zp false [5,54] [46] 0 1 (by decide)) u70 70),Z1626,Z1626⟩,⟨(R Z2482 u128 128),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨(R u84 Z177 84),(zb 54 0 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1122,(R (zp true [22,28,61] [] 0 0 (by decide)) u87 87),Z1122,Z1122⟩,⟨Z1939,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z1939,Z1939⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z399,(zp true [28,61] [32] 0 1 (by decide)),Z399,Z399⟩,⟨(R u90 Z1341 90),(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R Z2101 u120 120),(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2984,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z2984,Z2984⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R (zp true [7,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1505,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1505,Z1505⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R u64 (zu 63 0 [62,59,47] (by decide)) 64)⟩,⟨⟨(R Z988 u87 87),(zp true [14,31,47] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1673 u94 94) u128 128),(zp false [6,53] [40] 1 0 (by decide)),(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 24 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 33 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u84 Z1035 84),(R (R (zp true [14,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1778,(zp false [17,23] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R Z269 u14 14),(zb 62 5 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1159,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z1159,Z1159⟩,⟨(R Z1995 u70 70),(zp false [27,51] [40] 1 0 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2768,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z2768,Z2768⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [41,55] [32] 0 1 (by decide)) u56 56) u120 120),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1403,(zp true [31,38,59] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u64 Z3065 64),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u78 Z805 78),(R (R (zp true [11,28,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1575,(zp false [3,39] [46] 0 1 (by decide)),Z1575,Z1575⟩,⟨(R u109 Z2328 109),(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zb 5 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 41 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1077,(R (R (zp true [21,31,55] [] 0 0 (by decide)) u56 56) u120 120),Z1077,Z1077⟩,⟨Z1853,(zp false [18,33] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.1.2.1.1,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z348,(zp true [11,61] [32] 0 1 (by decide)),Z348,Z348⟩,⟨Z1215,(zp true [26,35,37] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2048,(zp false [30,57] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨Z2807,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z2807,Z2807⟩⟩,⟨⟨(R Z588 u16 16),(zp true [59,61] [16] 0 0 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1440 90),(R (R (zp true [35,38,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [5,6,54] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1591,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z1591,Z1591⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (zp false [5,30,33] [] 0 0 (by decide)) u70 70),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,(zb 11 3 (by decide))⟩⟩,⟨⟨⟨Z139,(zb 48 3 (by decide)),Z139,Z139⟩,⟨Z1104,(R (zp true [21,59,62] [] 0 0 (by decide)) u127 127),Z1104,Z1104⟩,⟨Z1885,(zp false [20,39] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨(R Z2652 u20 20),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨(R Z374 u16 16),(R (R (R (zp true [22,55] [16] 1 0 (by decide)) u56 56) u87 87) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R Z1278 u26 26),(R (R (R (zp true [26,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2079,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z2079,Z2079⟩,⟨bk113.2.2.2.2.2.2,(zp false [23,24,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (R (R (zp true [7,22,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1458,(R (R (zp true [38,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1458,Z1458⟩,⟨bk43.2.2.1.1.1,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R (R (zl 61 1 [60,63,57,53,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R u90 (R u84 Z924 84) 90),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨(R u64 Z1632 64),(zp false [6,17] [46] 0 1 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R Z2486 u128 128),(zp false [6,18,54] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(zb 18 2 (by decide))⟩⟩,⟨⟨⟨Z185,(m.conC 9 (by decide)),Z185,Z185⟩,⟨(R (R Z1142 u70 70) u94 94),(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1959,(zp false [23,30] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.1.2.1,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z429,(zp true [31,47] [32] 0 1 (by decide)),Z429,Z429⟩,⟨(R u90 Z1348 90),(zp true [28,41,61] [] 0 0 (by decide)),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [3,18,39] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2989,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z2989,Z2989⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [7,38,61] [] 0 0 (by decide)),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R Z1513 u94 94),(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2312 45),(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u64 (zu 63 0 [61,59,31] (by decide)) 64)⟩,⟨⟨(R u84 Z1019 84),(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [9,20] [40] 1 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 26 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 28 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R u84 Z1024 84),(zp true [14,38,47] [] 0 0 (by decide)),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.2.2,(zp false [9,20,23] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 57 3 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R (R Z1147 u70 70) u94 94),(R (R (R (zp true [22,35,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1969,(zp false [23,54] [46] 0 1 (by decide)),Z1969,Z1969⟩,⟨bk113.2.2.1.2.2.2,(zp false [18,20,23] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R (zp true [28,55,59] [] 0 0 (by decide)) u56 56) u120 120),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2155,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2155,Z2155⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z748 u16 16),(R (R (R (zp true [7,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1523,(R (zp true [59,61,62] [] 0 0 (by decide)) u127 127),Z1523,Z1523⟩,⟨bk109.1.2.2.1.2,(R (zp false [5,20,54] [] 0 0 (by decide)) u70 70),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 0 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 35 3 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u84 Z1040 84),(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1784,(zp false [17,39] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z300,(zp true [7,35] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1164,(R (R (R (R (zp true [22,55,62] [] 0 0 (by decide)) u56 56) u87 87) u120 120) u127 127),Z1164,Z1164⟩,⟨Z2020,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2020,Z2020⟩,⟨Z2779,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z2779,Z2779⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [47,55] [32] 0 0 (by decide)) u56 56) u120 120),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1410,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u56 56) u120 120),Z1410,Z1410⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,39,51] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3093,(zp false [30,33,54] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨Z813,(R (zp true [11,31,62] [] 0 0 (by decide)) u127 127),Z813,Z813⟩,⟨Z1580,(R (R (zp false [5,15] [40] 1 0 (by decide)) u16 16) u70 70),Z1580,Z1580⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 6 0 (by decide))⟩⟩,⟨⟨⟨Z88,(zb 44 0 (by decide)),Z88,Z88⟩,⟨Z1093,(zp true [21,38,61] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1863,(zp false [20,23] [40] 1 0 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z353,(zp true [14,38] [32] 0 0 (by decide)),Z353,Z353⟩,⟨(R (R Z1226 u20 20) u56 56),(zp true [26,37,61] [] 0 0 (by decide)),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2054,(zp false [39,54] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨(R (R (R Z2835 u87 87) u120 120) u127 127),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R (R (R Z2835 u87 87) u120 120) u127 127),(R (R (R Z2835 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z593,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z593,Z593⟩,⟨Z1446,(R (zp true [35,59,62] [] 0 0 (by decide)) u127 127),Z1446,Z1446⟩,⟨(R u107 Z2241 107),(R (zp false [5,9,30] [] 0 0 (by decide)) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk109.2.2.1.2.1⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [14,21,26] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1619 u87 87),(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,(zb 14 3 (by decide))⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 51 3 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1109,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1109,Z1109⟩,⟨Z1890,(zp false [20,54] [46] 0 1 (by decide)),Z1890,Z1890⟩,⟨(R u84 Z2664 84),(zp false [17,20,54] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z385,(R (R (zp true [26,55] [16] 1 0 (by decide)) u56 56) u120 120),Z385,Z385⟩,⟨(R u90 Z1286 90),(zp true [28,31,37] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2088,(zp false [3,6,23] [] 0 0 (by decide)),Z2088,Z2088⟩,⟨(R Z2972 u26 26),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [7,26,62] [] 0 0 (by decide)) u127 127),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1471,(zp true [41,47,59] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,(R u64 (zu 62 0 [63,60,54] (by decide)) 64)⟩,⟨⟨(R Z958 u20 20),(R (R (zp true [14,26,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u64 Z1643 64),(zp false [6,24] [46] 0 1 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.1.2.1.2.2,(zp false [6,23,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zb 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 29 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u84 Z1028 84),(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1746,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z1746,Z1746⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1152,(R (R (R (zp true [22,38,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1152,Z1152⟩,⟨Z1983,(zp false [24,33] [40] 1 0 (by decide)),Z1983,Z1983⟩,⟨Z2731,(zp false [18,23,53] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(zp true [37,59] [32] 0 1 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1365,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1365,Z1365⟩,⟨Z2177,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z2177,Z2177⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z758,(zp true [11,21,41] [] 0 0 (by decide)),Z758,Z758⟩,⟨(R Z1541 u26 26),(R (zp false [3,15] [40] 1 0 (by decide)) u16 16),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zb 0 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 38 0 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1057,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1057,Z1057⟩,⟨bk107.1.1.2.2.1.2,(zp false [17,57] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z308,(R (R (zp true [7,55] [32] 0 1 (by decide)) u56 56) u120 120),Z308,Z308⟩,⟨Z1168,(zp true [26,28,31] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2029,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2029,Z2029⟩,⟨(R Z2783 u120 120),(zp false [20,23,51] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1420,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u56 56) u120 120),Z1420,Z1420⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u128 128)⟩,⟨⟨(R u78 Z818 78),(zp true [11,41,47] [] 0 0 (by decide)),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1584,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z1584,Z1584⟩,⟨bk109.2.2.1.1.2,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,(zb 8 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 47 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1097,(zp true [21,47,59] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1876,(zp false [20,27] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [15,33,51] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z359,(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),Z359,Z359⟩,⟨Z1241,(R (R (zp true [26,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1241,Z1241⟩,⟨Z2062,(zp false [51,57] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨(R (R Z2839 u87 87) u127 127),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z604,(zp true [7,14,61] [] 0 0 (by decide)),Z604,Z604⟩,⟨(R u90 (R u84 Z1450 84) 90),(R (R (zp true [37,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 (R u84 Z1450 84) 90),(R u90 (R u84 Z1450 84) 90)⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u70 70),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R u64 (zu 61 0 [63,57,29] (by decide)) 64)⟩,⟨⟨(R Z906 u20 20),(zp true [14,21,61] [] 0 0 (by decide)),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1623 u87 87) u127 127),(R (zp false [5,51] [46] 0 1 (by decide)) u70 70),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R Z2457 u16 16),(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 53 1 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1113,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1113,Z1113⟩,⟨bk109.1.1.2.2.1,(zp false [23,27] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u84 Z2674 84),(zp false [17,23,57] [] 0 0 (by decide)),(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨Z389,(zp true [28,47] [32] 0 1 (by decide)),Z389,Z389⟩,⟨(R u90 Z1335 90),(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2098 u120 120),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2978,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z2978,Z2978⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,31,59] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1492,(R (R (R (zp true [41,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),Z1492,Z1492⟩,⟨bk107.2.1.1.2.2.1,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,(R u64 (zu 63 0 [62,61,59] (by decide)) 64)⟩,⟨⟨(R u84 Z970 84),(zp true [14,28,47] [] 0 0 (by decide)),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1659,(zp false [6,30] [46] 0 1 (by decide)),Z1659,Z1659⟩,⟨bk113.1.1.1.2.1,(zp false [6,27,30] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 33 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u84 Z1032 84),(zp true [14,47,59] [] 0 0 (by decide)),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1756,(zp false [17,20] [40] 1 0 (by decide)),Z1756,Z1756⟩,⟨bk49.1.2.2.2.1,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R Z244 u70 70),(zb 62 2 (by decide)),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1156,(R (R (R (zp true [22,41,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),Z1156,Z1156⟩,⟨(R Z1992 u70 70),(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2756 u56 56),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u90 Z505 90),(R (R (zp true [38,55] [32] 0 1 (by decide)) u56 56) u120 120),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1392,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u56 56) u120 120),Z1392,Z1392⟩,⟨Z2203,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z2203,Z2203⟩,⟨Z3052,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3052,Z3052⟩⟩,⟨⟨Z773,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u56 56) u120 120),Z773,Z773⟩,⟨Z1572,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1572,Z1572⟩,⟨bk109.1.2.1.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 3 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 41 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1067,(R (zp true [21,26,62] [] 0 0 (by decide)) u127 127),Z1067,Z1067⟩,⟨Z1837,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z1837,Z1837⟩,⟨Z2575,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩⟩,⟨⟨Z323,(R (R (zp true [11,55] [16] 1 0 (by decide)) u56 56) u120 120),Z323,Z323⟩,⟨Z1203,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1203,Z1203⟩,⟨Z2044,(zp false [30,39] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨Z2787,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z579,(R (R (zp true [55,61] [32] 0 1 (by decide)) u56 56) u120 120),Z579,Z579⟩,⟨(R (R Z1435 u20 20) u26 26),(R (zp true [31,59,62] [] 0 0 (by decide)) u127 127),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨Z828,(zp true [11,47,59] [] 0 0 (by decide)),Z828,Z828⟩,⟨Z1588,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z1588,Z1588⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(zb 11 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 47 5 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1101,(R (R (zp true [21,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1101,Z1101⟩,⟨Z1881,(zp false [20,30] [46] 0 1 (by decide)),Z1881,Z1881⟩,⟨Z2628,(zp false [17,20,23] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z366,(R (R (zp true [21,55] [32] 0 1 (by decide)) u56 56) u120 120),Z366,Z366⟩,⟨Z1273,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1273,Z1273⟩,⟨(R Z2075 u56 56),(zp false [53,57] [46] 0 1 (by decide)),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨bk113.2.2.2.2.1.1,(zp false [20,30,53] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z615,(R (R (zp true [7,21,55] [] 0 0 (by decide)) u56 56) u120 120),Z615,Z615⟩,⟨(R u90 Z1455 90),(zp true [37,59,61] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨(R u84 Z921 84),(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1627,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z1627,Z1627⟩,⟨Z2483,(zp false [6,17,53] [] 0 0 (by decide)),Z2483,Z2483⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨(R u84 Z179 84),(zb 54 1 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1125,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u127 127),Z1125,Z1125⟩,⟨Z1943,(R (zp false [23,29] [46] 0 0 (by decide)) u94 94),Z1943,Z1943⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R Z400 u70 70),(zp true [31,35] [32] 0 1 (by decide)),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R u90 Z1342 90),(zp true [28,37,61] [] 0 0 (by decide)),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2102,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),Z2102,Z2102⟩,⟨(R u90 Z2985 90),(zp false [24,30,53] [] 0 0 (by decide)),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R (R (zp true [7,37,55] [] 0 0 (by decide)) u56 56) u120 120),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1506,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u56 56) u120 120),Z1506,Z1506⟩,⟨bk45.1.2.2.1.1,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R u64 (zu 63 0 [62,59,31] (by decide)) 64)⟩,⟨⟨(R u84 Z1016 84),(R (R (zp true [14,31,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1674 u94 94) u128 128),(zp false [6,53] [46] 0 1 (by decide)),(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 24 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 34 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u84 Z1036 84),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1779,(zp false [17,24] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z270,(zp true [7,14] [32] 0 1 (by decide)),Z270,Z270⟩,⟨Z1160,(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),Z1160,Z1160⟩,⟨Z1996,(zp false [27,53] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2769,(zp false [18,53,54] [] 0 0 (by decide)),Z2769,Z2769⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [41,61] [32] 0 1 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1404,(R (R (zp true [31,41,55] [] 0 0 (by decide)) u56 56) u120 120),Z1404,Z1404⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3067,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u78 Z806 78),(R (zp true [11,28,62] [] 0 0 (by decide)) u127 127),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1576,(zp false [3,57] [40] 1 0 (by decide)),Z1576,Z1576⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zb 5 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 42 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1088,(R (R (zp true [21,35,55] [] 0 0 (by decide)) u56 56) u120 120),Z1088,Z1088⟩,⟨Z1856,(zp false [18,53] [40] 1 0 (by decide)),Z1856,Z1856⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z349 u87 87),(R (zp true [11,62] [32] 0 1 (by decide)) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1222 u20 20),(R (R (zp true [26,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2049,(zp false [33,39] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R Z2808 u56 56),(zp false [20,27,30] [] 0 0 (by decide)),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z589,(zp true [59,61] [32] 0 0 (by decide)),Z589,Z589⟩,⟨(R u90 (R u84 Z1441 84) 90),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u56 56) u120 120),(R u90 (R u84 Z1441 84) 90),(R u90 (R u84 Z1441 84) 90)⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [11,55,62] [] 0 0 (by decide)) u56 56) u120 120) u127 127),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1592,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),Z1592,Z1592⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,30,51] [] 0 0 (by decide)) u70 70),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zb 11 5 (by decide))⟩⟩,⟨⟨⟨Z141,(zb 48 5 (by decide)),Z141,Z141⟩,⟨Z1105,(R (zp true [21,61,62] [] 0 0 (by decide)) u127 127),Z1105,Z1105⟩,⟨Z1886,(zp false [20,51] [40] 1 0 (by decide)),Z1886,Z1886⟩,⟨(R (R Z2653 u20 20) u56 56),(zp false [17,20,30] [] 0 0 (by decide)),(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R (zp true [22,55] [32] 0 1 (by decide)) u56 56) u87 87) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1279 u26 26),(zp true [26,59,61] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2080,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),Z2080,Z2080⟩,⟨Z2942,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u84 Z1459 84),(R (R (zp true [38,55,61] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,(R (R (zl 61 1 [60,63,57,45,29] (by decide)) u94 94) u128 128)⟩,⟨⟨(R u90 Z926 90),(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u64 Z1634 64),(zp false [6,18] [46] 0 1 (by decide)),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,20,23] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zb 18 3 (by decide))⟩⟩,⟨⟨⟨(R u84 Z186 84),(zb 56 5 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1143 u94 94),(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u56 56) u87 87) u120 120),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1962,(zp false [23,33] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [31,55] [16] 1 0 (by decide)) u56 56) u120 120),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u90 Z1349 90),(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,20,23] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u90 Z2990 90),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R (zp true [7,41,55] [] 0 0 (by decide)) u56 56) u120 120),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨(R Z1514 u94 94),(R (zp true [47,61,62] [] 0 0 (by decide)) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(R u64 (zu 63 0 [61,47,31] (by decide)) 64)⟩,⟨⟨(R u84 Z1020 84),(R (R (zp true [14,35,55] [] 0 0 (by decide)) u56 56) u120 120),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk113.1.1.2.1.1,(zp false [6,30,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 27 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
