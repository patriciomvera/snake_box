import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s43814 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 66528306077753) (lf 6567806592340562624548) (lf 57349)) (node (lf 303139) (lf 109964249595932) (lf 303139) (lf 303139)) (node (lf 9224227824150620029098) (lf 95669054717996) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885001) (lf 801728703729385480) (lf 16711885001) (lf 16711885001))) (node (node (lf 79790579942186610048679940) (lf 3293455) (lf 1044938479589195826) (lf 79790579942186610048679940)) (node (lf 11342749833) (lf 83564762955792) (lf 11342749833) (lf 11342749833)) (node (lf 8412634141899923931268) (lf 116561655005256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827459) (lf 882793497290637324) (lf 827459) (lf 827459))) (node (node (lf 113810124955783) (lf 3211577) (lf 113810124955783) (lf 113810124955783)) (node (lf 12819226795) (lf 6641584554839210524696) (lf 12819226795) (lf 12819226795)) (node (lf 100344237589254090412032012) (lf 1004410478438940684) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282128667113555558440) (lf 846774596010393614) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 12282224791) (lf 3342691) (lf 12282224791) (lf 12282224791)) (node (lf 103915996881045) (lf 16643981340) (lf 103915996881045) (lf 103915996881045)) (node (lf 942163) (lf 950363986388828202) (lf 942163) (lf 942163)) (node (lf 140203773452463) (lf 103365100175396) (lf 140203773452463) (lf 140203773452463)))) (node (node (node (lf 1204363) (lf 8523833403) (lf 936852087592583204) (lf 1204363)) (node (lf 125905692598437) (lf 954870333990141982) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638576082975) (lf 102266258800686) (lf 34638576082975) (lf 34638576082975)) (node (lf 2056413) (lf 8560036922513145774088) (lf 2056413) (lf 2056413))) (node (node (lf 900812294652502148) (lf 3522841) (lf 1062957271447273528) (lf 900812294652502148)) (node (lf 102816082665643) (lf 139646432673808) (lf 102816082665643) (lf 102816082665643)) (node (lf 57729259986953) (lf 136354475212896) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 9002758782482003574796) (lf 1925315) (lf 1925315))) (node (node (lf 1225023080250834952) (lf 3293511) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 131404458745999) (lf 9150395792063801491480) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707800064226900869260) (lf 1062972117136277518) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638012073) (lf 7674701296663068655630) (lf 15638012073) (lf 15638012073))) (node (node (lf 88520954929289) (lf 3342703) (lf 88520954929289) (lf 88520954929289)) (node (lf 65424633258023) (lf 7822176178857304195102) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206549) (lf 1098994319501459506) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577896691) (lf 801734202898137130) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 4630814725) (lf 1148555360443547838) (lf 1044926379994841126) (lf 4630814725)) (node (lf 88859811120685952419553314) (lf 1144021519950659638) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 140200551833775) (lf 7822239241346715402292) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321693) (lf 936852085713534984) (lf 6510321693) (lf 6510321693))) (node (node (lf 1155085) (lf 3260709) (lf 1062963873886077008) (lf 1155085)) (node (lf 11611234469) (lf 12080021520) (lf 11611234469) (lf 11611234469)) (node (lf 114912455598217) (lf 950357387037261832) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 855787292689154060) (lf 6778560549) (lf 6778560549))) (node (node (lf 46731190542357) (lf 3440975) (lf 46731190542357) (lf 46731190542357)) (node (lf 92487031319405306755432466) (lf 7822338305145354944536) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532684431) (lf 122607493185586) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943787) (lf 1098966279941685268) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671579275) (lf 3473789) (lf 10671579275) (lf 10671579275)) (node (lf 31339772813353) (lf 123155906297886) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777875) (lf 129757338894444) (lf 1777875) (lf 1777875)) (node (lf 136905641320661) (lf 12617777208) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 1044928579018096682) (lf 2617368583)) (node (lf 31338833174565) (lf 15033172003) (lf 31338833174565) (lf 31338833174565)) (node (lf 46734412161093) (lf 113261912113206) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 7010402336126691033100) (lf 1827023) (lf 1827023))) (node (node (lf 918828891447050372) (lf 3375405) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304812884109) (lf 1144024264971190288) (lf 130304812884109) (lf 130304812884109)) (node (lf 15772262603) (lf 87970326142988) (lf 15772262603) (lf 15772262603)) (node (lf 7986798631) (lf 7674512145478718750734) (lf 7986798631) (lf 7986798631))) (node (node (lf 954862087250813074) (lf 3359067) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 64325255864371) (lf 927837185984806940) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750363153) (lf 122608164306980) (lf 53331750363153) (lf 53331750363153)) (node (lf 69826438094895) (lf 1098959680723943444) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 88521357615247) (lf 878301993096364056) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576115755) (lf 113260972589096) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510288981) (lf 720652915320127496) (lf 6510288981) (lf 6510288981)) (node (lf 7986896951) (lf 936856485370658884) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 155655) (lf 113643491687329514818043960) (lf 9002776810074652622884) (lf 155655)) (node (lf 1351843) (lf 116561319460892) (lf 1351843) (lf 1351843)) (node (lf 9224227823600260169882) (lf 102266124582956) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761939) (lf 936836692550746120) (lf 761939) (lf 761939))) (node (node (lf 79791760605869320014209030) (lf 3440913) (lf 9002893911361545863218) (lf 79791760605869320014209030)) (node (lf 1044928033423917192) (lf 954846689523597328) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302198343) (lf 113263388508236) (lf 5302198343) (lf 5302198343)) (node (lf 876611) (lf 1071944681640542220) (lf 876611) (lf 876611))) (node (node (lf 927837190347636870) (lf 3473723) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11745419407) (lf 7822176175558769311768) (lf 11745419407) (lf 11745419407)) (node (lf 130305886871749) (lf 1062972117002059788) (lf 130305886871749) (lf 130305886871749)) (node (lf 16712016103) (lf 103363622928398) (lf 16712016103) (lf 16712016103))) (node (node (lf 31337759301653) (lf 3309929) (lf 31337759301653) (lf 31337759301653)) (node (lf 846776247694688404) (lf 954875276826345500) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1990867) (lf 1044951123436044330) (lf 1990867) (lf 1990867)) (node (lf 16040960209) (lf 1044925284241702948) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 1597587) (lf 16846315707) (lf 1098981674178215972) (lf 1597587)) (node (lf 125906229502117) (lf 900827139132686376) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216672815) (lf 113261375242286) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826971) (lf 846770197561163784) (lf 1826971) (lf 1826971))) (node (node (lf 2885804043) (lf 3473693) (lf 1099008059235991608) (lf 2885804043)) (node (lf 6862972516324592599178) (lf 900812289282998288) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259970569) (lf 9372062992111659581512) (lf 57729259970569) (lf 57729259970569)) (node (lf 1597603) (lf 801717703244398604) (lf 1597603) (lf 1597603))) (node (node (lf 10134659219) (lf 3457353) (lf 10134659219) (lf 10134659219)) (node (lf 1417385) (lf 102264782405656) (lf 1417385) (lf 1417385)) (node (lf 1695823) (lf 116011094409236) (lf 1695823) (lf 1695823)) (node (lf 7449976939) (lf 9002947934765865107470) (lf 7449976939) (lf 7449976939))) (node (node (lf 720660063086346376) (lf 3309941) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 93696104730989123407757334) (lf 94568603549726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 14966816824) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315699) (lf 882798996190953514) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 13221568645) (lf 1040505) (lf 882808892198256678) (lf 13221568645)) (node (lf 100617059377319) (lf 918841538850160698) (lf 100617059377319) (lf 100617059377319)) (node (lf 1144019321196298414) (lf 113261777895476) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 761933) (lf 1098981672299167752) (lf 761933) (lf 761933))) (node (node (lf 15944059559941) (lf 3211559) (lf 1071984267280367720) (lf 15944059559941)) (node (lf 95119232770189) (lf 918836583665713168) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 103363220594696) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241445) (lf 1062952875548573708) (lf 15638241445) (lf 15638241445))) (node (node (lf 83418980840614172431630340) (lf 3244369) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816485367955) (lf 819741997224149020) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125265038) (lf 14966816928) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 9002749779680795328532) (lf 1941613) (lf 1941613))) (node (node (lf 1279038238836817932) (lf 3383707) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 66524279136297) (lf 9150539910550412492830) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777815) (lf 134155385405556) (lf 1777815) (lf 1777815)) (node (lf 136905641205941) (lf 127554087092280) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 13355786375) (lf 3178761) (lf 882808892466692138) (lf 13355786375)) (node (lf 57728185999399) (lf 16644595832) (lf 57728185999399) (lf 57728185999399)) (node (lf 97926681115941660810297348) (lf 139650191573046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 9002650696090946486284) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1171471) (lf 3457327) (lf 1171471) (lf 1171471)) (node (lf 25841409253391) (lf 1144026463994478608) (lf 25841409253391) (lf 25841409253391)) (node (lf 15772246155) (lf 1004396184787566604) (lf 15772246155) (lf 15772246155)) (node (lf 15638257863) (lf 87970460139534) (lf 15638257863) (lf 15638257863))) (node (node (lf 1237015) (lf 3539291) (lf 1237015) (lf 1237015)) (node (lf 31339638464533) (lf 900819985864507420) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085573325) (lf 950352991003951142) (lf 123709085573325) (lf 123709085573325)) (node (lf 17114718443) (lf 1044938477575929876) (lf 17114718443) (lf 17114718443))) (node (node (lf 8191075032088930599054) (lf 918841536568459288) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 105016045559979) (lf 139649252048936) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288969) (lf 7674476113383164837896) (lf 6510288969) (lf 6510288969)) (node (lf 16712130791) (lf 1044949473497514064) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 1138821) (lf 136905708437736) (lf 9002812838871671652388) (lf 1138821)) (node (lf 1351717) (lf 878294296917508126) (lf 1351717) (lf 1351717)) (node (lf 12685099188) (lf 116559775957036) (lf 12685099188) (lf 12685099188)) (node (lf 680011) (lf 1098966279136378888) (lf 680011) (lf 680011))) (node (node (lf 92919001325701) (lf 3178773) (lf 9003083062545895768114) (lf 92919001325701)) (node (lf 58827026571307) (lf 86863432089616) (lf 58827026571307) (lf 58827026571307)) (node (lf 15503794375) (lf 139651667968076) (lf 15503794375) (lf 15503794375)) (node (lf 1990885) (lf 738667308461096972) (lf 1990885) (lf 1990885))) (node (node (lf 44531361898509) (lf 3350935) (lf 44531361898509) (lf 44531361898509)) (node (lf 16040452239) (lf 94568200896536) (lf 16040452239) (lf 16040452239)) (node (lf 121510062301325) (lf 122606285078542) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835915945) (lf 855787292823371790) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10330428896601853558792) (lf 3309933) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9002857884217955877012) (lf 1117009263874179100) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327135043605) (lf 1071979318270083114) (lf 64327135043605) (lf 64327135043605)) (node (lf 1958097) (lf 765703206855852070) (lf 1958097) (lf 1958097)))) (node (node (node (lf 1409359877) (lf 1711434936395595868) (lf 846770199574429734) (lf 1409359877)) (node (lf 8412490009117514285188) (lf 13087653934) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11732696719070832476190) (lf 139649654702126) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 2056395) (lf 7674647250169005228040) (lf 2056395) (lf 2056395))) (node (node (lf 11476770955) (lf 3408159) (lf 1062953978281427006) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 1008898681950502928) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 99135754527523827993837576) (lf 9150539936938691559502) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7852597349) (lf 103363488710668) (lf 7852597349) (lf 7852597349))) (node (node (lf 7748434236364146507923) (lf 3375437) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30240126951443) (lf 116558433779736) (lf 30240126951443) (lf 30240126951443)) (node (lf 100948774286038799349235726) (lf 1062965520469164052) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8255266859) (lf 801728704534691860) (lf 8255266859) (lf 8255266859))) (node (node (lf 972865490711134344) (lf 3449251) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 135801968418983) (lf 98966650126366) (lf 135801968418983) (lf 135801968418983)) (node (lf 729159) (lf 114354779979832) (lf 729159) (lf 729159)) (node (lf 7852679253) (lf 1071950180540858410) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 11074183301) (lf 3162371) (lf 1071960076548161574) (lf 11074183301)) (node (lf 127005875364007) (lf 13691543628) (lf 127005875364007) (lf 127005875364007)) (node (lf 9371806279240076607646) (lf 139650057355316) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 15101305037) (lf 8560226073697495678984) (lf 15101305037) (lf 15101305037))) (node (node (lf 42333143932933) (lf 3326247) (lf 7674728344649111994430) (lf 42333143932933)) (node (lf 12684992677) (lf 14227767312) (lf 12684992677) (lf 12684992677)) (node (lf 8560226109437932765320) (lf 950373879711924232) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 8707718963693170966540) (lf 16443547845) (lf 16443547845))) (node (node (lf 117108257235091) (lf 3473749) (lf 117108257235091) (lf 117108257235091)) (node (lf 6863008549520194945170) (lf 927828389891653660) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412365) (lf 129757338665068) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906726093) (lf 801722101290909716) (lf 15906726093) (lf 15906726093))) (node (node (lf 10478164980977407000588) (lf 13086457872) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 66524279119897) (lf 7600842277067709333544) (lf 66524279119897) (lf 66524279119897)) (node (lf 1827015) (lf 1062965523690389572) (lf 1827015) (lf 1827015)) (node (lf 1117027414004498612) (lf 107764757299268) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 11208417415) (lf 3326217) (lf 1071960076816597034) (lf 11208417415)) (node (lf 57727112224777) (lf 17047249022) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 113262180548666) (lf 112713432342661) (lf 112713432342661)) (node (lf 1013431976714764496) (lf 7674512144379207122956) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 43433863536647) (lf 3277107) (lf 43433863536647) (lf 43433863536647)) (node (lf 61026049810447) (lf 1144050653250650128) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388921869) (lf 116007872430092) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040911015) (lf 1098966279539032078) (lf 16040911015) (lf 16040911015))) (node (node (lf 3691175943) (lf 3440993) (lf 3691175943) (lf 3691175943)) (node (lf 11363716797751741530132) (lf 1116992771199516700) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 15101206735) (lf 1004407181648838694) (lf 15101206735) (lf 15101206735)) (node (lf 16040911055) (lf 9002866873271107174420) (lf 16040911055) (lf 16040911055))) (node (node (lf 8191210140077751713934) (lf 107212987154460) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916399648923) (lf 9150485872852442087464) (lf 103916399648923) (lf 103916399648923)) (node (lf 8120901657) (lf 720657313366704136) (lf 8120901657) (lf 8120901657)) (node (lf 17114783975) (lf 1099005863165591656) (lf 17114783975) (lf 17114783975))))) (node (node (node (node (lf 1138823) (lf 136905574121688) (lf 1062939679261130788) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 878304192522305566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564735) (lf 9150503889449974857772) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 8560027915313891016712) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 900803497552822404) (lf 3408153) (lf 127555966140472) (lf 900803497552822404)) (node (lf 90068884532267570048622626) (lf 112155286536208) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8486430125394151096454) (lf 139651802185806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990887) (lf 747674507715854348) (lf 1990887) (lf 1990887))) (node (node (lf 10035389073414974177288) (lf 3227973) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 105015105904783) (lf 7379508360984463310872) (lf 105015105904783) (lf 105015105904783)) (node (lf 130305886822541) (lf 103363623149582) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835899593) (lf 1062952875682791438) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10330573028832560988168) (lf 3244399) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772796967) (lf 6862945487022662680606) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974708232082422267924) (lf 116011094655026) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1908945) (lf 936839992696242214) (lf 1908945) (lf 1908945)))) (node (node (node (lf 2483134469) (lf 115457101795695841518534718) (lf 9002812839971183280166) (lf 2483134469)) (node (lf 30239724216359) (lf 954870335466537012) (lf 30239724216359) (lf 30239724216359)) (node (lf 105015911243935) (lf 9372062977818008420398) (lf 105015911243935) (lf 105015911243935)) (node (lf 1810525) (lf 1044909887320424456) (lf 1810525) (lf 1810525))) (node (node (lf 13624270987) (lf 3522847) (lf 1062957276816310340) (lf 13624270987)) (node (lf 59926403964941) (lf 11677319184) (lf 59926403964941) (lf 59926403964941)) (node (lf 110514274869385) (lf 1004379691844468744) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 1044912086343680012) (lf 7315693637) (lf 7315693637))) (node (node (lf 46731190509587) (lf 3490125) (lf 46731190509587) (lf 46731190509587)) (node (lf 63225610002451) (lf 7527172385566955733016) (lf 63225610002451) (lf 63225610002451)) (node (lf 114912858267791) (lf 90170691674148) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906726091) (lf 882793497827508244) (lf 15906726091) (lf 15906726091))) (node (node (lf 3959660571) (lf 3219847) (lf 3959660571) (lf 3959660571)) (node (lf 1107989974220161174) (lf 109961766567966) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778263) (lf 122608298721342) (lf 778263) (lf 778263)) (node (lf 66528305913909) (lf 936846589766008882) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1006706695) (lf 3227907) (lf 846774597889441834) (lf 1006706695)) (node (lf 8486285992611741450374) (lf 14227767331) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 9150593965840568942644) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 6051171644292049518604) (lf 778319) (lf 778319))) (node (node (lf 112711552835723) (lf 3244331) (lf 112711552835723) (lf 112711552835723)) (node (lf 15906349229) (lf 918844280247222288) (lf 15906349229) (lf 15906349229)) (node (lf 1663051) (lf 639588118470705164) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 9002947933666353479692) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 3424599) (lf 117110136316053) (lf 117110136316053)) (node (lf 8929061901273685835922) (lf 918826688060915740) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53331750412305) (lf 90165523972132) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906480301) (lf 103364025581588) (lf 15906480301) (lf 15906480301))) (node (node (lf 10551960982613777399830) (lf 1597456) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94300641405253634983526424) (lf 9150404808059149271080) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1630359) (lf 1062977070374420584) (lf 1630359) (lf 1630359)) (node (lf 1117027413064843444) (lf 130854501482606) (lf 1117027413064843444) (lf 1117027413064843444)))) (node (node (node (lf 22541666230281) (lf 3293453) (lf 936846584397103154) (lf 22541666230281)) (node (lf 92919941079177) (lf 954875284275494988) (lf 92919941079177) (lf 92919941079177)) (node (lf 117111747289221) (lf 139650460008506) (lf 117111747289221) (lf 117111747289221)) (node (lf 1013431976446263456) (lf 801728703997820940) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 81605370723237347941498886) (lf 3408183) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 61027123585039) (lf 1116976278524887064) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535388872717) (lf 122608164110348) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 8781397854696597929998) (lf 1908841) (lf 1908841))) (node (node (lf 12282175639) (lf 3539297) (lf 12282175639) (lf 12282175639)) (node (lf 134702859460787) (lf 13690830876) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101206729) (lf 950357389318963242) (lf 15101206729) (lf 15101206729)) (node (lf 16040714415) (lf 747687708834709540) (lf 16040714415) (lf 16040714415))) (node (node (lf 123156108132504) (lf 107214597963804) (lf 123156108132504) (lf 123156108132504)) (node (lf 138001528610987) (lf 9150512894450206359592) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 7674512142180183867400) (lf 14564368537) (lf 14564368537)) (node (lf 2039929) (lf 846768000416923684) (lf 2039929) (lf 2039929)))))) (node (node (node (node (node (lf 90117) (lf 66528305946681) (lf 765702100364902436) (lf 90117)) (node (lf 319523) (lf 112163272884252) (lf 319523) (lf 319523)) (node (lf 9224227824150620029082) (lf 98967589650476) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564270233) (lf 87970057486344) (lf 14564270233) (lf 14564270233))) (node (node (lf 79791760533807327459983364) (lf 3326223) (lf 1062952878098710578) (lf 79791760533807327459983364)) (node (lf 15637749925) (lf 783709901133381648) (lf 15637749925) (lf 15637749925)) (node (lf 8412670170696942895236) (lf 123158724870216) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 936836692819181580) (lf 876647) (lf 876647))) (node (node (lf 113811198828687) (lf 3277113) (lf 113811198828687) (lf 113811198828687)) (node (lf 11745452175) (lf 92369177608216) (lf 11745452175) (lf 11745452175)) (node (lf 100344827885064449117683724) (lf 950373879980359692) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 108807751456828358694338600) (lf 7674647253467540111374) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 12282159239) (lf 3178857) (lf 12282159239) (lf 12282159239)) (node (lf 134702859460773) (lf 17046683676) (lf 134702859460773) (lf 134702859460773)) (node (lf 679955) (lf 950367284923760682) (lf 679955) (lf 679955)) (node (lf 140203773255855) (lf 855774099891798052) (lf 140203773255855) (lf 140203773255855)))) (node (node (node (lf 1335435) (lf 17114816755) (lf 1044938478649671716) (lf 1335435)) (node (lf 99517145063557) (lf 1144021518340046878) (lf 99517145063557) (lf 99517145063557)) (node (lf 69823216705583) (lf 9371783754641110941742) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810587) (lf 8707610875103090622472) (lf 1810587) (lf 1810587))) (node (node (lf 1138699) (lf 3375389) (lf 1098986069003108408) (lf 1138699)) (node (lf 129205167038635) (lf 10603446288) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729796874309) (lf 139653010145376) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 765688906225369100) (lf 1925283) (lf 1925283))) (node (node (lf 1204243) (lf 3375433) (lf 1204243) (lf 1204243)) (node (lf 8781505959233624260750) (lf 100065759117336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 950350790772703252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835670185) (lf 8707718964792682594318) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 88520954912905) (lf 3482023) (lf 88520954912905) (lf 88520954912905)) (node (lf 93694038668630720082395158) (lf 8264898036627138740254) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 1099000916571226162) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332147) (lf 93469226237994) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 9463472261) (lf 1148555359906676926) (lf 1062940778772758566) (lf 9463472261)) (node (lf 88859811084653856798556166) (lf 12483584058) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 140200551833759) (lf 102266661453876) (lf 140200551833759) (lf 140200551833759)) (node (lf 6241820749) (lf 1044938476770623496) (lf 6241820749) (lf 6241820749))) (node (node (lf 15944059559947) (lf 3309861) (lf 1071971073140834384) (lf 15944059559947)) (node (lf 12684992683) (lf 1116991671687872528) (lf 12684992683) (lf 12684992683)) (node (lf 119310502109321) (lf 116007603994632) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906709733) (lf 882808890453426188) (lf 15906709733) (lf 15906709733))) (node (node (lf 46732801155093) (lf 3457359) (lf 46732801155093) (lf 46732801155093)) (node (lf 102816619602099) (lf 9150503878454858579992) (lf 102816619602099) (lf 102816619602099)) (node (lf 8781650092566125297862) (lf 14966587448) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250155) (lf 6567779561946705330196) (lf 16846250155) (lf 16846250155))) (node (node (lf 12550660251) (lf 3506557) (lf 12550660251) (lf 12550660251)) (node (lf 31339772813337) (lf 136350046027806) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827033) (lf 130856850522222) (lf 1827033) (lf 1827033)) (node (lf 136905641320629) (lf 104464342564920) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 9597689991) (lf 3326211) (lf 1062942977796014122) (lf 9597689991)) (node (lf 22542605918217) (lf 15033720928) (lf 22542605918217) (lf 22542605918217)) (node (lf 55530505183301) (lf 116560447045686) (lf 55530505183301) (lf 55530505183301)) (node (lf 2089183) (lf 7674485122781442850828) (lf 2089183) (lf 2089183))) (node (node (lf 112161729912970) (lf 3506477) (lf 112161729912970) (lf 112161729912970)) (node (lf 8707709974640019669132) (lf 927853678659469328) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 122606285062156) (lf 13758980235) (lf 13758980235)) (node (lf 6912794663) (lf 738678309348737038) (lf 6912794663) (lf 6912794663))) (node (node (lf 7822230218758660702340) (lf 3391835) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 29140480991253) (lf 12080021532) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396644407632502292552) (lf 1004407181514620964) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 13503584176538450182222) (lf 855787293226024980) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 88521357582479) (lf 878304192119652376) (lf 88521357582479) (lf 88521357582479)) (node (lf 11585104751532957909018) (lf 116559507521576) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 5973385289) (lf 630578718380752904) (lf 5973385289) (lf 5973385289)) (node (lf 8523800631) (lf 1044942876427747396) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 155659) (lf 136905775554793) (lf 801730897383931940) (lf 155659)) (node (lf 1368227) (lf 123158389325852) (lf 1368227) (lf 1368227)) (node (lf 103916399665325) (lf 109962706092076) (lf 103916399665325) (lf 103916399665325)) (node (lf 761931) (lf 1044923083607834632) (lf 761931) (lf 761931))) (node (node (lf 79791760605869320014209028) (lf 3457297) (lf 9002947954557074407474) (lf 79791760605869320014209028)) (node (lf 1400875) (lf 1008889885857349648) (lf 1400875) (lf 1400875)) (node (lf 4899528711) (lf 116561923440716) (lf 4899528711) (lf 4899528711)) (node (lf 106994141370981130044981282) (lf 1098966279404814348) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 927837191354310794) (lf 3506491) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 16040452263) (lf 8264898033328603856920) (lf 16040452263) (lf 16040452263)) (node (lf 130305886871693) (lf 1071979316256817164) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257865) (lf 936826793187803150) (lf 15638257865) (lf 15638257865))) (node (node (lf 31337759301641) (lf 3342697) (lf 31337759301641) (lf 31337759301641)) (node (lf 1098981675319574692) (lf 1008918473160097820) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1728659) (lf 1062965521945559082) (lf 1728659) (lf 1728659)) (node (lf 1958125) (lf 1062939682751217700) (lf 1958125) (lf 1958125)))) (node (node (node (lf 7158066364012550996100) (lf 16846250171) (lf 8707718976887310499876) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 11544059948) (lf 125906229436549) (lf 125906229436549)) (node (lf 69823216672799) (lf 116559910174766) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728715) (lf 7674611221371986198536) (lf 1728715) (lf 1728715))) (node (node (lf 5033517067) (lf 3490077) (lf 882809993186279486) (lf 5033517067)) (node (lf 8633913991695816810658) (lf 918826688060915728) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 57729796874249) (lf 9150539935839179931724) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 846774595876175884) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403094675) (lf 3539273) (lf 10403094675) (lf 10403094675)) (node (lf 11678351528) (lf 109961363914776) (lf 11678351528) (lf 11678351528)) (node (lf 44535523139655) (lf 103364025901076) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 738678309751390228) (lf 7315742795) (lf 7315742795))) (node (node (lf 7969714099905612644488) (lf 3252619) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642841255) (lf 6862972508620426952734) (lf 105015642841255) (lf 105015642841255)) (node (lf 9002984002601856041108) (lf 104459175182392) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 936842191719497770) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 10000375941) (lf 1040481) (lf 936852087726800934) (lf 10000375941)) (node (lf 127005338443943) (lf 1144021520219095098) (lf 127005338443943) (lf 127005338443943)) (node (lf 1144019321196298398) (lf 116560312827956) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 6241755165) (lf 7674701293364533772296) (lf 6241755165) (lf 6241755165))) (node (node (lf 24740957921293) (lf 3227943) (lf 1099005865044639848) (lf 24740957921293)) (node (lf 130303739125925) (lf 13422362640) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 122608164077576) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443613413) (lf 1071960074803331084) (lf 16443613413) (lf 16443613413))) (node (node (lf 83418980840616371454885892) (lf 3375445) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 133603213615283) (lf 10603446300) (lf 133603213615283) (lf 133603213615283)) (node (lf 8781650092016033906830) (lf 122609506451536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315693645) (lf 747678905762365460) (lf 7315693645) (lf 7315693645))) (node (node (lf 10478164980977407000588) (lf 3473791) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 66524279136281) (lf 94569274638376) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728711) (lf 1044957721847988286) (lf 1728711) (lf 1728711)) (node (lf 136905641074869) (lf 129753110380600) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 10134610055) (lf 3211529) (lf 936852087995236394) (lf 10134610055)) (node (lf 57727112241161) (lf 17046683683) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 7527172402059630149686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 123709890961569) (lf 720657313635139596) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 25840603766799) (lf 3162419) (lf 25840603766799) (lf 25840603766799)) (node (lf 61026049810471) (lf 1144027563506122768) (lf 61026049810471) (lf 61026049810471)) (node (lf 8634004080183119200394) (lf 950357387305697292) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257831) (lf 103364831592462) (lf 15638257831) (lf 15638257831))) (node (node (lf 2080579607) (lf 3318163) (lf 2080579607) (lf 2080579607)) (node (lf 64325255864357) (lf 918834384642424860) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027448525) (lf 1004396186532397094) (lf 14027448525) (lf 14027448525)) (node (lf 16040943823) (lf 1062952876085444628) (lf 16040943823) (lf 16040943823))) (node (node (lf 8191210140627843104918) (lf 954870333587488792) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559963) (lf 7527172394363048755240) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288921) (lf 720654014831771656) (lf 6510288921) (lf 6510288921)) (node (lf 16712130743) (lf 1062963872007028816) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 1204357) (lf 136905708437720) (lf 103365099323428) (lf 1204357)) (node (lf 24741763391493) (lf 878297595452440606) (lf 24741763391493) (lf 24741763391493)) (node (lf 12685099180) (lf 123156845821996) (lf 12685099180) (lf 12685099180)) (node (lf 679963) (lf 738665109437841416) (lf 679963) (lf 679963))) (node (node (lf 110511187370117) (lf 3277077) (lf 104466221613112) (lf 110511187370117)) (node (lf 32438747488267) (lf 95660598853648) (lf 32438747488267) (lf 32438747488267)) (node (lf 13490512007) (lf 116562057658446) (lf 13490512007) (lf 13490512007)) (node (lf 1876163) (lf 846766899294666764) (lf 1876163) (lf 1876163))) (node (node (lf 44531361898505) (lf 3547567) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015105904807) (lf 95667712540696) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306155323533) (lf 950352989393338382) (lf 130306155323533) (lf 130306155323533)) (node (lf 16712016101) (lf 882808890587643918) (lf 16712016101) (lf 16712016101))) (node (node (lf 10330573011789929414664) (lf 3342701) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1098981675319459988) (lf 6420223629252828135454) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 102762974726248130400632900) (lf 1098994318964588586) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906709713) (lf 801732003874881574) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 2483101701) (lf 2089087) (lf 7010528451209908797478) (lf 2483101701)) (node (lf 8412526037914533249156) (lf 1144021519413788718) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105015911309487) (lf 8265069182209072152622) (lf 105015911309487) (lf 105015911309487)) (node (lf 1663131) (lf 9002812823478508863496) (lf 1663131) (lf 1663131))) (node (node (lf 13624254603) (lf 3440927) (lf 1071961177536184382) (lf 13624254603)) (node (lf 1417261) (lf 1116985074618007568) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877768) (lf 9372063005305799114848) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258181) (lf 855760899175546892) (lf 7047258181) (lf 7047258181))) (node (node (lf 1220629) (lf 3391821) (lf 1220629) (lf 1220629)) (node (lf 63225610018867) (lf 123155503644696) (lf 63225610018867) (lf 63225610018867)) (node (lf 100949364644900102929465358) (lf 1062972117538930708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7181262891) (lf 87970862792724) (lf 7181262891) (lf 7181262891))) (node (node (lf 972865490711117960) (lf 3473785) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 135802505322663) (lf 100066161770526) (lf 135802505322663) (lf 135802505322663)) (node (lf 729111) (lf 127557509644344) (lf 729111) (lf 729111)) (node (lf 8121131109) (lf 1098971778305130538) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 8707718977986822127654) (lf 13221666949)) (node (lf 127005875298439) (lf 13691805772) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 9150485879449511854132) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 8707800026287440527368) (lf 14832804045) (lf 14832804045))) (node (node (lf 42334217805837) (lf 3457321) (lf 42334217805837) (lf 42334217805837)) (node (lf 11611185293) (lf 15033171984) (lf 11611185293) (lf 11611185293)) (node (lf 8560262138234951729288) (lf 1004417075240370184) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 7674728317161321299980) (lf 16443547813) (lf 16443547813))) (node (node (lf 117110136283283) (lf 3539285) (lf 117110136283283) (lf 117110136283283)) (node (lf 8929061901273753084066) (lf 954849988058529820) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 44535523155985) (lf 950352990869733412) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906726061) (lf 846774596413046804) (lf 15906726061) (lf 15906726061))) (node (node (lf 1279072873654419468) (lf 286736) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 66524279021593) (lf 98967321215016) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023647) (lf 1062972120760156228) (lf 2023647) (lf 2023647)) (node (lf 1117027414004367540) (lf 114361827065936) (lf 1117027414004367540) (lf 1117027414004367540)))) (node (node (node (lf 13356032135) (lf 3178765) (lf 1098981674580869162) (lf 13356032135)) (node (lf 57728185999369) (lf 954873085252239432) (lf 57728185999369) (lf 57728185999369)) (node (lf 125908377215173) (lf 116560715481146) (lf 125908377215173) (lf 125908377215173)) (node (lf 8302034753247350751392) (lf 738678309214519308) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 43433863667727) (lf 3326259) (lf 43433863667727) (lf 43433863667727)) (node (lf 34637770711055) (lf 819738698689249304) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551710789) (lf 122604942196748) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577781927) (lf 846766899428884494) (lf 16577781927) (lf 16577781927))) (node (node (lf 10268893331) (lf 3473761) (lf 10268893331) (lf 10268893331)) (node (lf 11363716797751741415444) (lf 12482723868) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 123709085556937) (lf 950373881725190182) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040911023) (lf 7674728321559367811092) (lf 16040911023) (lf 16040911023))) (node (node (lf 123705863954585) (lf 92369915805724) (lf 123705863954585) (lf 123705863954585)) (node (lf 138001394393267) (lf 9371846801737359360040) (lf 138001394393267) (lf 138001394393267)) (node (lf 15101272277) (lf 666607515399782408) (lf 15101272277) (lf 15101272277)) (node (lf 17114783927) (lf 1099008062188847212) (lf 17114783927) (lf 17114783927))))) (node (node (node (node (lf 1204359) (lf 2056315) (lf 1098968476816965668) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 10940039198) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638576148527) (lf 98967723868206) (lf 34638576148527) (lf 34638576148527)) (node (lf 1827037) (lf 747672308692598792) (lf 1827037) (lf 1827037))) (node (node (lf 900812293645844612) (lf 3424537) (lf 129754989428792) (lf 900812293645844612)) (node (lf 90068884478223274941366282) (lf 113254932381712) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1646665) (lf 123159530176596) (lf 1646665) (lf 1646665)) (node (lf 1892547) (lf 846767998806310924) (lf 1892547) (lf 1892547))) (node (node (lf 10035389073414974177288) (lf 3260741) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 131403384971407) (lf 7527082313574408159256) (lf 131403384971407) (lf 131403384971407)) (node (lf 130306960629901) (lf 116011094360078) (lf 130306960629901) (lf 130306960629901)) (node (lf 136904835899561) (lf 1071960074937548814) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10330573028832560971784) (lf 3260783) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 31339772796951) (lf 92369580261406) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771141) (lf 950367285460631602) (lf 134704738771141) (lf 134704738771141)) (node (lf 130857723298000) (lf 1044926383753330726) (lf 130857723298000) (lf 130857723298000)))) (node (node (node (lf 4630618117) (lf 140204578824383) (lf 103365233541158) (lf 4630618117)) (node (lf 30239724199943) (lf 1144021519816441908) (lf 30239724199943) (lf 30239724199943)) (node (lf 140200551866543) (lf 100067638165556) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510321749) (lf 1062924286098341896) (lf 6510321749) (lf 6510321749))) (node (node (lf 11476885643) (lf 3178789) (lf 1071964476071067716) (lf 11476885643)) (node (lf 59926403915789) (lf 900815587817930768) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912455614601) (lf 950340894362599432) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315693605) (lf 1062926485121597452) (lf 7315693605) (lf 7315693605))) (node (node (lf 46732801122323) (lf 3539277) (lf 46732801122323) (lf 46732801122323)) (node (lf 92484965266054652776169490) (lf 7822320290746845429784) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 131405666967695) (lf 122606553661476) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726059) (lf 936836693356052500) (lf 15906726059) (lf 15906726059))) (node (node (lf 3959676955) (lf 3375485) (lf 3959676955) (lf 3959676955)) (node (lf 1107986125593821334) (lf 112160789856286) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 581655) (lf 116011631607876) (lf 581655) (lf 581655)) (node (lf 7852564565) (lf 1044932980823097394) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1543577607) (lf 3252619) (lf 9002812842170206535722) (lf 1543577607)) (node (lf 8486322021408760414342) (lf 14228414548) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630403) (lf 102266795671606) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 6567680478356856487948) (lf 1040479) (lf 1040479))) (node (node (lf 112711552835717) (lf 3260715) (lf 112711552835717) (lf 112711552835717)) (node (lf 15906218125) (lf 954873077803057168) (lf 15906218125) (lf 15906218125)) (node (lf 5302231115) (lf 1004380791624548364) (lf 5302231115) (lf 5302231115)) (node (lf 7449944167) (lf 9003056020057410568204) (lf 7449944167) (lf 7449944167))) (node (node (lf 117110136283269) (lf 3473751) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 11543085084) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 116009483042852) (lf 53331750395977) (lf 53331750395977)) (node (lf 1067481769849749676) (lf 882786895388934164) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10551960982613777399822) (lf 107212584484888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11511308765289750265880) (lf 102265856147496) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 2023575) (lf 1071986468652433516) (lf 2023575) (lf 2023575)) (node (lf 2023543) (lf 134153036365940) (lf 2023543) (lf 2023543)))) (node (node (node (lf 40133852274697) (lf 3162383) (lf 1062947375842525234) (lf 40133852274697)) (node (lf 11342766217) (lf 1144026468625399884) (lf 11342766217) (lf 11342766217)) (node (lf 125907840311429) (lf 7822338323837052616762) (lf 125907840311429) (lf 125907840311429)) (node (lf 843877) (lf 87970325921804) (lf 843877) (lf 843877))) (node (node (lf 96217938911371) (lf 3424567) (lf 96217938911371) (lf 96217938911371)) (node (lf 11142112669538808283150) (lf 6198817661073102192664) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928820162573) (lf 950363984375562252) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500509225) (lf 765690005736996878) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10671546515) (lf 3162467) (lf 10671546515) (lf 10671546515)) (node (lf 99517816152213) (lf 13825064988) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229322191048) (lf 116009885696042) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203773485263) (lf 765702107344224292) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 15033704606) (lf 1335324) (lf 15033704606) (lf 15033704606)) (node (lf 102816351084699) (lf 9371873823335123632168) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272265) (lf 738678308946083848) (lf 15101272265) (lf 15101272265)) (node (lf 66528440393785) (lf 7010510435711887654948) (lf 66528440393785) (lf 66528440393785)))))) (node (node (node (node (node (lf 155653) (lf 8121032761) (lf 846770199440212004) (lf 155653)) (node (lf 352291) (lf 113260637044764) (lf 352291) (lf 352291)) (node (lf 9224227824150619963546) (lf 7527082324569524437036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16711884953) (lf 103364831543304) (lf 16711884953) (lf 16711884953))) (node (node (lf 79791760605864921497911300) (lf 3375377) (lf 1071960077353467954) (lf 79791760605864921497911300)) (node (lf 128104447385737) (lf 10200743952) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412670172895966150788) (lf 136352864600136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942183) (lf 1044923083876270092) (lf 942183) (lf 942183))) (node (node (lf 783713206178758790) (lf 3359035) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 16040452267) (lf 7379454317788934766616) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114947084) (lf 1044957718492545036) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282196222757367775272) (lf 8781451897892126474254) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 6715326495144419672198) (lf 3211625) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 134702859460757) (lf 918844280247222300) (lf 134702859460757) (lf 134702859460757)) (node (lf 1745107) (lf 950373881993625642) (lf 1745107) (lf 1745107)) (node (lf 9372022478413690945710) (lf 882795697656070180) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1597579) (lf 17114816747) (lf 1062952877159186468) (lf 1597579)) (node (lf 125906229469349) (lf 11275624488) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216705567) (lf 109962840309806) (lf 69823216705567) (lf 69823216705567)) (node (lf 1827019) (lf 9002758780282980319240) (lf 1827019) (lf 1827019))) (node (node (lf 1006739467) (lf 3391773) (lf 1062977062656868408) (lf 1006739467)) (node (lf 102816082649227) (lf 783718697226534928) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535120437257) (lf 139654620758136) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 846770197829599244) (lf 1990851) (lf 1990851))) (node (node (lf 3422724115) (lf 3408201) (lf 3422724115) (lf 3422724115)) (node (lf 1433773) (lf 7379517368183718068248) (lf 1433773) (lf 1433773)) (node (lf 8707854107422429315212) (lf 950352989795991572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9150634525732254580904) (lf 9002866869972572291086) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 119307280490633) (lf 3178869) (lf 119307280490633) (lf 119307280490633)) (node (lf 93696104730989123407855654) (lf 9150341752166807830558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834406084) (lf 12617146424) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 103365502828586) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 10000343173) (lf 1148553160883421374) (lf 1098969576328593446) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 13087752250) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 140200551768223) (lf 109963242962996) (lf 140200551768223) (lf 140200551768223)) (node (lf 761941) (lf 1062952875280138248) (lf 761941) (lf 761941))) (node (node (lf 42332338626571) (lf 3326245) (lf 1098992670905106512) (lf 42332338626571)) (node (lf 11611234445) (lf 12214255632) (lf 11611234445) (lf 11611234445)) (node (lf 128106595131529) (lf 103363220496392) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 936852085981970444) (lf 16443580645) (lf 16443580645))) (node (node (lf 46731190509573) (lf 3539279) (lf 46731190509573) (lf 46731190509573)) (node (lf 100617462112403) (lf 9150539907251877609496) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191291231262545068174) (lf 12617777235) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 738671706507608084) (lf 15772246187) (lf 15772246187))) (node (node (lf 12550627475) (lf 3539325) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136309) (lf 139648580960286) (lf 66524279136309) (lf 66524279136309)) (node (lf 1777863) (lf 134153036005459) (lf 1777863) (lf 1777863)) (node (lf 134706483601589) (lf 107762877497400) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 10134560903) (lf 3350935) (lf 1098971775351849002) (lf 10134560903)) (node (lf 57727112241189) (lf 15033983072) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943860034904130) (lf 123157516910646) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1826975) (lf 8559928838321111941132) (lf 1826975) (lf 1826975))) (node (node (lf 918828891447050372) (lf 3408175) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 1008918473160097808) (lf 1433647) (lf 1433647)) (node (lf 15772278987) (lf 1004393985764278284) (lf 15772278987) (lf 15772278987)) (node (lf 16040927463) (lf 747685508603494414) (lf 16040927463) (lf 16040927463))) (node (node (lf 954862087049461892) (lf 3440987) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 64324987412517) (lf 1116991671687872540) (lf 64324987412517) (lf 64324987412517)) (node (lf 12396576851988690042896) (lf 1098994318561935396) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 13503584176538450182190) (lf 882808890990297108) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 105014166282391) (lf 10939990040) (lf 105014166282391) (lf 105014166282391)) (node (lf 11585104751532957843482) (lf 123156577386536) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8120901717) (lf 846753704886501384) (lf 8120901717) (lf 8120901717)) (node (lf 16712130803) (lf 1062957274937262148) (lf 16712130803) (lf 16712130803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905641238745) (lf 846774597486788644) (lf 77978150488493595035746308)) (node (lf 1400995) (lf 139651063988252) (lf 1400995) (lf 1400995)) (node (lf 103916332548268) (lf 112161729380396) (lf 103916332548268) (lf 103916332548268)) (node (lf 761883) (lf 1062937482117349384) (lf 761883) (lf 761883))) (node (node (lf 92919001325703) (lf 3522833) (lf 9003056040948131495986) (lf 92919001325703)) (node (lf 32438747504683) (lf 1116976278524854288) (lf 32438747504683) (lf 32438747504683)) (node (lf 98531217785703672605851654) (lf 123158993305676) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892581) (lf 6125057699778824273932) (lf 1892581) (lf 1892581))) (node (node (lf 927837191354310790) (lf 3162431) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12819226767) (lf 9150341748868272947224) (lf 12819226767) (lf 12819226767)) (node (lf 130306155323589) (lf 1098994316951322636) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638257833) (lf 1062927584633225230) (lf 15638257833) (lf 15638257833))) (node (node (lf 31337759285257) (lf 3178861) (lf 31337759285257) (lf 31337759285257)) (node (lf 1098981675319574676) (lf 1117004865827602460) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1744981) (lf 1062972119015325738) (lf 1744981) (lf 1744981)) (node (lf 16040927441) (lf 1071946882005975076) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 1089541) (lf 1144052310303654074) (lf 8560226089090658467876) (lf 1089541)) (node (lf 6641602578041397330052) (lf 13087637548) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823216607263) (lf 123156980039726) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056403) (lf 801715504221143048) (lf 2056403) (lf 2056403))) (node (node (lf 9597722763) (lf 3522845) (lf 936853188714823742) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 927833887449874448) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485877828) (lf 9371900864724097204300) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876069) (lf 7010564465713276665868) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3162443) (lf 12013707411) (lf 12013707411)) (node (lf 1466419) (lf 112160387203096) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 950367283447365652) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742763) (lf 747685509006147604) (lf 7315742763) (lf 7315742763))) (node (node (lf 972865490711134356) (lf 3375481) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015642841239) (lf 95668115193886) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002017000365523092) (lf 122608297689144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 1044928582776586282) (lf 2007157) (lf 2007157)))) (node (node (node (lf 11074117765) (lf 8523817057) (lf 1044938478783889446) (lf 11074117765)) (node (lf 127005875314855) (lf 13423108168) (lf 127005875314855) (lf 127005875314855)) (node (lf 1144019321196232862) (lf 123157382692916) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 761885) (lf 7674728314962298044424) (lf 761885) (lf 761885))) (node (node (lf 42333143965709) (lf 3260711) (lf 1071986466303623276) (lf 42333143965709)) (node (lf 130304812884139) (lf 13690830864) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443769540) (lf 855758701561626632) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 1098981672567603212) (lf 15906676933) (lf 15906676933))) (node (node (lf 83418980840616371656237060) (lf 3391829) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 102816619585683) (lf 900806791724777500) (lf 102816619585683) (lf 102816619585683)) (node (lf 1712209) (lf 127558315409512) (lf 1712209) (lf 1712209)) (node (lf 7315497005) (lf 765693304271880212) (lf 7315497005) (lf 7315497005))) (node (node (lf 1279072873654468628) (lf 3506559) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 31339638497305) (lf 95668786282536) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023635) (lf 1071979319612260414) (lf 2023635) (lf 2023635)) (node (lf 134705544077493) (lf 134151156957240) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11208351879) (lf 3260681) (lf 1044938479052324906) (lf 11208351879)) (node (lf 31338833158153) (lf 17046986878) (lf 31338833158153) (lf 31338833158153)) (node (lf 117111747322053) (lf 109963645616186) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890896033) (lf 666609714423037964) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 43432789811215) (lf 3195187) (lf 43432789811215) (lf 43432789811215)) (node (lf 34637770743823) (lf 1117015860944044048) (lf 34637770743823) (lf 34637770743823)) (node (lf 1679437) (lf 1004400582834143244) (lf 1679437) (lf 1679437)) (node (lf 16577847527) (lf 936836692953399310) (lf 16577847527) (lf 16577847527))) (node (node (lf 3691192343) (lf 3375457) (lf 3691192343) (lf 3691192343)) (node (lf 64325255864341) (lf 927841584031383580) (lf 64325255864341) (lf 64325255864341)) (node (lf 123709085573321) (lf 116011094556710) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040943791) (lf 1071960075340202004) (lf 16040943791) (lf 16040943791))) (node (node (lf 8191210140627843104910) (lf 1144021517937393688) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138001528627387) (lf 7822320299542938452008) (lf 138001528627387) (lf 138001528627387)) (node (lf 8120901705) (lf 846754804398145544) (lf 8120901705) (lf 8120901705)) (node (lf 17114783987) (lf 1098992669026058320) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1335429) (lf 1121531563521933528) (lf 936838887815708708) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 819744752982736926) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 103916332548268) (lf 136350985551916) (lf 103916332548268) (lf 103916332548268)) (node (lf 614427) (lf 846766899026231304) (lf 614427) (lf 614427))) (node (node (lf 110512261243017) (lf 3293461) (lf 107764756545592) (lf 110512261243017)) (node (lf 58827831894059) (lf 102258473926672) (lf 58827831894059) (lf 58827831894059)) (node (lf 15503843527) (lf 123159127523406) (lf 15503843527) (lf 15503843527)) (node (lf 1876131) (lf 7010501415318493364236) (lf 1876131) (lf 1876131))) (node (node (lf 44531361882121) (lf 3178821) (lf 44531361882121) (lf 44531361882121)) (node (lf 96218744414351) (lf 7379481339386699038744) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 1004396184921784334) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638241481) (lf 936852086116188174) (lf 15638241481) (lf 15638241481))) (node (node (lf 10330573028832560988180) (lf 3162479) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1499191) (lf 6641584558137745408030) (lf 1499191) (lf 1499191)) (node (lf 102762089264516544363790356) (lf 116010422566962) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1941737) (lf 91270202982438) (lf 1941737) (lf 1941737)))) (node (node (node (lf 4630585349) (lf 8523800687) (lf 801731996895559718) (lf 4630585349)) (node (lf 8412526040113556504708) (lf 12080930868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911309471) (lf 9150593962542034059310) (lf 105015911309471) (lf 105015911309471)) (node (lf 2056347) (lf 103363220275208) (lf 2056347) (lf 2056347))) (node (node (lf 10403045515) (lf 3473695) (lf 936856487249707076) (lf 10403045515)) (node (lf 24741897609229) (lf 1144006672784883728) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135754527527676485861384) (lf 116009886015530) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258149) (lf 882782497342423052) (lf 7047258149) (lf 7047258149))) (node (node (lf 15944596496403) (lf 3440973) (lf 15944596496403) (lf 15944596496403)) (node (lf 32439284424723) (lf 136349643374616) (lf 32439284424723) (lf 32439284424723)) (node (lf 100949364644900102929432590) (lf 90170691575844) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960235) (lf 103364831641620) (lf 16040960235) (lf 16040960235))) (node (node (lf 2080612379) (lf 3539321) (lf 2080612379) (lf 2080612379)) (node (lf 855784546461073558) (lf 102265185058846) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680007) (lf 129756532932664) (lf 680007) (lf 680007)) (node (lf 8121131093) (lf 97867272749106) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 13221798021) (lf 3195139) (lf 8560226090190170095654) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 13825761358) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 581699) (lf 9150503893848021368884) (lf 581699) (lf 581699)) (node (lf 123160135106764) (lf 8781587002582412951560) (lf 123160135106764) (lf 123160135106764))) (node (node (lf 81000833945388945089052676) (lf 3162411) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15906218149) (lf 16643981328) (lf 15906218149) (lf 15906218149)) (node (lf 8560262142083443769480) (lf 1044957718224109576) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 8560226075896518934540) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190661) (lf 3359063) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 1116979577059786780) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750412361) (lf 950357388916310052) (lf 53331750412361) (lf 53331750412361)) (node (lf 15906676941) (lf 8707664924895688933396) (lf 15906676941) (lf 15906676941))) (node (node (lf 1302559) (lf 1335312) (lf 1302559) (lf 1302559)) (node (lf 11511025036863824265240) (lf 100066832859176) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1826967) (lf 1062965524495695952) (lf 1826967) (lf 1826967)) (node (lf 9150688575524852891828) (lf 127555966599272) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 7305658333200028598407) (lf 3195149) (lf 8707718980185845383210) (lf 7305658333200028598407)) (node (lf 10920940896786378440712) (lf 1144024269602144328) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 125907571875973) (lf 123157785346106) (lf 125907571875973) (lf 125907571875973)) (node (lf 1013431976714764448) (lf 747685508469276684) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 81604190059559036492267526) (lf 3424565) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 61027123585063) (lf 10200776728) (lf 61027123585063) (lf 61027123585063)) (node (lf 59928551710733) (lf 103363488931852) (lf 59928551710733) (lf 59928551710733)) (node (lf 15503777959) (lf 7674584203072756809742) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671562903) (lf 3490145) (lf 10671562903) (lf 10671562903)) (node (lf 103915996995749) (lf 918836583665713180) (lf 103915996995749) (lf 103915996995749)) (node (lf 14027432137) (lf 1062965521677123622) (lf 14027432137) (lf 14027432137)) (node (lf 17114718415) (lf 9002947938064399990804) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805821592) (lf 94568939094044) (lf 10805821592) (lf 10805821592)) (node (lf 105015911276715) (lf 7822338313941447966760) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 846758102933078024) (lf 14564368585) (lf 14564368585)) (node (lf 16577781943) (lf 1099009161700474990) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 1335431) (lf 1040507) (lf 855787294299766820) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 13087522846) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638576148511) (lf 100067235512366) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810643) (lf 846767998537875464) (lf 1810643) (lf 1810643))) (node (node (lf 7379454317793297612932) (lf 3473689) (lf 130854501072952) (lf 7379454317793297612932)) (node (lf 90068884532266470469812234) (lf 123151744991248) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 57729259987013) (lf 136353669906516) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892515) (lf 7010510422517748121612) (lf 1892515) (lf 1892515))) (node (node (lf 1225023080250851340) (lf 3293509) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 131404458746023) (lf 7822230218754297856024) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132676) (lf 122608164126734) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712016073) (lf 1098981672701820942) (lf 16712016073) (lf 16712016073))) (node (node (lf 88520954929301) (lf 3285391) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638441930791) (lf 7379454321087469649950) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771093) (lf 1044951123972915250) (lf 134704738771093) (lf 134704738771093)) (node (lf 1990771) (lf 1062940782262845478) (lf 1990771) (lf 1990771)))) (node (node (node (lf 2483200005) (lf 140204310388927) (lf 855775192826708006) (lf 2483200005)) (node (lf 56628540203047) (lf 12215148598) (lf 56628540203047) (lf 56628540203047)) (node (lf 140200551866527) (lf 7379517383576880857140) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321741) (lf 855787292420718600) (lf 6510321741) (lf 6510321741))) (node (node (lf 13624500363) (lf 3195173) (lf 1098986073835339844) (lf 13624500363)) (node (lf 1351104630041640972) (lf 1008901980485435408) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 128106595147913) (lf 122606285029384) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564549) (lf 1071933684510556172) (lf 7852564549) (lf 7852564549))) (node (node (lf 15944596496389) (lf 3359055) (lf 15944596496389) (lf 15944596496389)) (node (lf 92487031319406406334308386) (lf 8265042148516679974936) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 113813078204559) (lf 116009886548010) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846282987) (lf 1044923084413141012) (lf 16846282987) (lf 16846282987))) (node (node (lf 3959644179) (lf 3391869) (lf 3959644179) (lf 3959644179)) (node (lf 1107989974220062870) (lf 113260301500446) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 974871) (lf 127557510332520) (lf 974871) (lf 974871)) (node (lf 7852433461) (lf 1062947379332612146) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 103365501976618) (lf 2617319431)) (node (lf 8486322024707295297670) (lf 14227767363) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 109963377180726) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 639588116658765836) (lf 778271) (lf 778271))) (node (node (lf 94567463469188) (lf 3309867) (lf 94567463469188) (lf 94567463469188)) (node (lf 103915460010125) (lf 1008916274136809488) (lf 103915460010125) (lf 103915460010125)) (node (lf 99740291179273090748661770) (lf 950340894631034892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274535) (lf 720657313769357326) (lf 7047274535) (lf 7047274535))) (node (node (lf 810731505810817156) (lf 3490135) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638579237) (lf 819750793317302300) (lf 31339638579237) (lf 31339638579237)) (node (lf 44535388905489) (lf 103365099544612) (lf 44535388905489) (lf 44535388905489)) (node (lf 1957999) (lf 936830091722686484) (lf 1957999) (lf 1957999))) (node (node (lf 10551960982613777367054) (lf 878288798956634136) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11511308765289616048152) (lf 109962437656616) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9076798002143725928598) (lf 1099008065611399276) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8121147447) (lf 1062953976402378814) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 40134926016521) (lf 3211535) (lf 1098976173398360114) (lf 40134926016521)) (node (lf 15637749927) (lf 1144030866671910996) (lf 15637749927) (lf 15637749927)) (node (lf 8412670172896167502018) (lf 112163608428616) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876645) (lf 103364831576076) (lf 876645) (lf 876645))) (node (node (lf 113810124955787) (lf 3506487) (lf 113810124955787) (lf 113810124955787)) (node (lf 11142328850567594819598) (lf 86871619387416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928551661581) (lf 1004407179904008204) (lf 59928551661581) (lf 59928551661581)) (node (lf 13282196222757368004680) (lf 846770197963816974) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12282159251) (lf 3195235) (lf 12282159251) (lf 12282159251)) (node (lf 134702322573477) (lf 14227767324) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 116011094589482) (lf 1728595) (lf 1728595)) (node (lf 140203773485231) (lf 801730904363253796) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 123156108132504) (lf 1597468) (lf 123156108132504) (lf 123156108132504)) (node (lf 138001260109995) (lf 9150539916047970631720) (lf 138001260109995) (lf 138001260109995)) (node (lf 16711950553) (lf 747685508200841224) (lf 16711950553) (lf 16711950553)) (node (lf 8121131113) (lf 7674593222366639472676) (lf 8121131113) (lf 8121131113)))))) (node (node (node (node (node (lf 90119) (lf 8120901689) (lf 7010528450110397169700) (lf 90119)) (node (lf 417827) (lf 116559171977244) (lf 417827) (lf 417827)) (node (lf 9224218816401005428890) (lf 100067101294636) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 778333) (lf 882793497022201864) (lf 778333) (lf 778333))) (node (node (lf 79791760605869319544422404) (lf 3408145) (lf 1098981675117740082) (lf 79791760605869319544422404)) (node (lf 15637749897) (lf 918817891967762448) (lf 15637749897) (lf 15637749897)) (node (lf 1630279) (lf 139651399532616) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 1062937482385784844) (lf 942187) (lf 942187))) (node (node (lf 927828394254614662) (lf 3391803) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 12819226791) (lf 7527028270378879615000) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939109294114897932) (lf 1062965519932293132) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13282196222757233557544) (lf 9002812826777043746830) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1253401) (lf 3260777) (lf 1253401) (lf 1253401)) (node (lf 134702322458773) (lf 927851479636181020) (lf 134702322458773) (lf 134702322458773)) (node (lf 1728707) (lf 1004417077522071594) (lf 1728707) (lf 1728707)) (node (lf 16040960233) (lf 936838893184614436) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 1335443) (lf 17114816699) (lf 1071960076413943844) (lf 1335443)) (node (lf 99517413499013) (lf 13087604776) (lf 99517413499013) (lf 99517413499013)) (node (lf 34638307647519) (lf 112161863598126) (lf 34638307647519) (lf 34638307647519)) (node (lf 2056415) (lf 765686707202113544) (lf 2056415) (lf 2056415))) (node (node (lf 2885787659) (lf 3440925) (lf 1071986461069115448) (lf 2885787659)) (node (lf 129205167055019) (lf 11274616848) (lf 129205167055019) (lf 129205167055019)) (node (lf 57730333745221) (lf 9150503904843137646664) (lf 57730333745221) (lf 57730333745221)) (node (lf 1990819) (lf 7010528436916257636364) (lf 1990819) (lf 1990819))) (node (node (lf 82814444134824463330082835) (lf 3424585) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1433769) (lf 7527091320773662916632) (lf 1433769) (lf 1433769)) (node (lf 8707854109071898083468) (lf 116008409301012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1925227) (lf 8707800029585975410702) (lf 1925227) (lf 1925227))) (node (node (lf 119307817394313) (lf 3277173) (lf 119307817394313) (lf 119307817394313)) (node (lf 93696104730989123407855638) (lf 9371702681051725103134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8117540287063797563540) (lf 14161510456) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 855777398426681386) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 11074084997) (lf 9408965512754617893054) (lf 855787294433984550) (lf 11074084997)) (node (lf 88859811120685952352403462) (lf 900827140340645946) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 860289795624386718) (lf 112162266251316) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241820701) (lf 1071960074534895624) (lf 6241820701) (lf 6241820701))) (node (node (lf 42333143932939) (lf 3162407) (lf 1062977068025610344) (lf 42333143932939)) (node (lf 15906218155) (lf 12482723856) (lf 15906218155) (lf 15906218155)) (node (lf 119311039013001) (lf 116011094310920) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241477) (lf 1044938477039058956) (lf 15638241477) (lf 15638241477))) (node (node (lf 46732801187861) (lf 3211601) (lf 46732801187861) (lf 46732801187861)) (node (lf 133602945179827) (lf 756691601501437980) (lf 133602945179827) (lf 133602945179827)) (node (lf 8781650092566125297806) (lf 14161510560) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 846766899831537684) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12550627467) (lf 3359103) (lf 12550627467) (lf 12550627467)) (node (lf 31339772715033) (lf 7822338308443889827870) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023641) (lf 134154580099188) (lf 2023641) (lf 2023641)) (node (lf 136905641205973) (lf 114359947362360) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 11208302727) (lf 3547567) (lf 855787294702420010) (lf 11208302727)) (node (lf 31338833174537) (lf 16644333688) (lf 31338833174537) (lf 31338833174537)) (node (lf 97926681079912863791333380) (lf 136351656640566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 8707502790911056789516) (lf 1843297) (lf 1843297))) (node (node (lf 112161729912964) (lf 3440943) (lf 112161729912964) (lf 112161729912964)) (node (lf 34637770743847) (lf 1117004865827602448) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893197963) (lf 950352989259120652) (lf 13893197963) (lf 13893197963)) (node (lf 16577798375) (lf 765699907113009166) (lf 16577798375) (lf 16577798375))) (node (node (lf 954862087250813060) (lf 3490139) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 64324987412501) (lf 12214255644) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912858317001) (lf 1099000915631702052) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503516619794991923246) (lf 936852086518841364) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 105014166282383) (lf 13087473688) (lf 105014166282383) (lf 105014166282383)) (node (lf 105016045559987) (lf 136350717116456) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973385241) (lf 7231754255613330292744) (lf 5973385241) (lf 5973385241)) (node (lf 17114800375) (lf 1098986071956291652) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 1106053) (lf 1121531563521933528) (lf 8707664933691781955620) (lf 1106053)) (node (lf 1466531) (lf 756694358199435294) (lf 1466531) (lf 1466531)) (node (lf 103916332548268) (lf 113261241024556) (lf 103916332548268) (lf 103916332548268)) (node (lf 778267) (lf 1071944681372106760) (lf 778267) (lf 778267))) (node (node (lf 110511187370119) (lf 3358995) (lf 9003074055346641010738) (lf 110511187370119)) (node (lf 25841543503883) (lf 1143997876691730448) (lf 25841543503883) (lf 25841543503883)) (node (lf 13893181639) (lf 136353133035596) (lf 13893181639) (lf 13893181639)) (node (lf 1925349) (lf 6567779557548658819084) (lf 1925349) (lf 1925349))) (node (node (lf 9346855575561) (lf 3277119) (lf 9346855575561) (lf 9346855575561)) (node (lf 16040583343) (lf 9371702677753190219800) (lf 16040583343) (lf 16040583343)) (node (lf 114912724033677) (lf 1099000914021089292) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915977) (lf 1071934784022183950) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 48932092846101) (lf 3244397) (lf 48932092846101) (lf 48932092846101)) (node (lf 1098977826827436180) (lf 1144026463994478620) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972254741) (lf 1071972721200316458) (lf 48933972254741) (lf 48933972254741)) (node (lf 1958121) (lf 1098968479770247204) (lf 1958121) (lf 1958121)))) (node (node (node (lf 872488965) (lf 958573) (lf 765703199876530214) (lf 872488965)) (node (lf 8412526040113757855906) (lf 11678277678) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11732696719070832541726) (lf 136351119769646) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 1728667) (lf 846774595607740424) (lf 1728667) (lf 1728667))) (node (node (lf 10403029131) (lf 3359007) (lf 1044939579771912254) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 954855485616750608) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135164195684672269221896) (lf 9372062994310682837068) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 9002812825677532119052) (lf 7315726437) (lf 7315726437))) (node (node (lf 12013756563) (lf 3342667) (lf 12013756563) (lf 12013756563)) (node (lf 32439284441139) (lf 113259898847256) (lf 32439284441139) (lf 32439284441139)) (node (lf 100949364644900102929465414) (lf 1044951121959649300) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960491) (lf 765699907515662356) (lf 7449960491) (lf 7449960491))) (node (node (lf 972861642219094152) (lf 3408249) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 100617327796375) (lf 9371729702649489375262) (lf 100617327796375) (lf 100617327796375)) (node (lf 778329) (lf 116011630624824) (lf 778329) (lf 778329)) (node (lf 66528306159669) (lf 1062942981286101034) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 13221601413) (lf 991329) (lf 1062952877293404198) (lf 13221601413)) (node (lf 100617059360903) (lf 13423370312) (lf 100617059360903) (lf 100617059360903)) (node (lf 1144019320927797406) (lf 136351522422836) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101305045) (lf 8560172030501967134728) (lf 15101305045) (lf 15101305045))) (node (node (lf 42334217707533) (lf 3309863) (lf 1099008064067895404) (lf 42334217707533)) (node (lf 130303739125901) (lf 13825064976) (lf 130303739125901) (lf 130303739125901)) (node (lf 7969930299079227113608) (lf 1004407179635572744) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 7674701295563557027852) (lf 15906676901) (lf 15906676901))) (node (node (lf 99516071190675) (lf 3424597) (lf 99516071190675) (lf 99516071190675)) (node (lf 133603213631667) (lf 918821190502694940) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523156041) (lf 129756533358700) (lf 44535523156041) (lf 44535523156041)) (node (lf 13429720636300764741676) (lf 846770198366470164) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1279072873654468620) (lf 10938974224) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 66524279119913) (lf 7379481348182792060968) (lf 66524279119913) (lf 66524279119913)) (node (lf 1728663) (lf 950373883738456132) (lf 1728663) (lf 1728663)) (node (lf 1117027414004498644) (lf 104466222415934) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 13355835527) (lf 3293449) (lf 1062952877561839658) (lf 13355835527)) (node (lf 57728185999397) (lf 17046683715) (lf 57728185999397) (lf 57728185999397)) (node (lf 125907840344261) (lf 112162668904506) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709622460577) (lf 846758103201513484) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 43433863553039) (lf 3227955) (lf 43433863553039) (lf 43433863553039)) (node (lf 61027123585067) (lf 1144037459110920208) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388921925) (lf 76971384438796) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911047) (lf 1071944681774759950) (lf 16040911047) (lf 16040911047))) (node (node (lf 3691241495) (lf 3408225) (lf 3691241495) (lf 3691241495)) (node (lf 64324987297813) (lf 954863182198259740) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448521) (lf 122608164323366) (lf 14027448521) (lf 14027448521)) (node (lf 17114718439) (lf 1098981673104474132) (lf 17114718439) (lf 17114718439))) (node (node (lf 8191210140627843072142) (lf 89620801110044) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 103916399648939) (lf 8265042157312772997160) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973286937) (lf 7674485120582419595272) (lf 5973286937) (lf 5973286937)) (node (lf 16577880247) (lf 1062977066146562152) (lf 16577880247) (lf 16577880247))))) (node (node (node (node (lf 1597573) (lf 136905708339416) (lf 1044925280483213348) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 878301993499017246) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12685050028) (lf 139649520484396) (lf 12685050028) (lf 12685050028)) (node (lf 1007643) (lf 7674584199774221926408) (lf 1007643) (lf 1007643))) (node (node (lf 756688309476966532) (lf 3375385) (lf 114361826410552) (lf 756688309476966532)) (node (lf 90067113590792198824411146) (lf 229392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893165191) (lf 136353267253326) (lf 13893165191) (lf 13893165191)) (node (lf 1925351) (lf 9002749775282748817420) (lf 1925351) (lf 1925351))) (node (node (lf 1224988445433233416) (lf 3195205) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 131403384971431) (lf 98966247473176) (lf 131403384971431) (lf 131403384971431)) (node (lf 121509793800333) (lf 78070896066574) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638241449) (lf 1044938477173276686) (lf 15638241449) (lf 15638241449))) (node (node (lf 84628054252196339615170568) (lf 3211631) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 34638441930803) (lf 6715371534432717832222) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762974726248130400632852) (lf 103366039068722) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1941713) (lf 103365234393126) (lf 1941713) (lf 1941713)))) (node (node (node (lf 1409392645) (lf 8523735103) (lf 846774597621006374) (lf 1409392645)) (node (lf 1368103) (lf 13087703092) (lf 1368103) (lf 1368103)) (node (lf 140200551866551) (lf 9371954891426951331886) (lf 140200551866551) (lf 140200551866551)) (node (lf 9224371956932425629850) (lf 936823494652919816) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 11476787339) (lf 3490079) (lf 1044942878306795588) (lf 11476787339)) (node (lf 59926403964965) (lf 11543085072) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455614661) (lf 630578720192692232) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852630117) (lf 936825693676175372) (lf 7852630117) (lf 7852630117))) (node (node (lf 46730922074131) (lf 3457357) (lf 46730922074131) (lf 46730922074131)) (node (lf 63225878470707) (lf 139648178307096) (lf 63225878470707) (lf 63225878470707)) (node (lf 100949364644899552838074382) (lf 116009483894820) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846266603) (lf 855771900063236116) (lf 16846266603) (lf 16846266603))) (node (node (lf 1946378259) (lf 3187075) (lf 1946378259) (lf 1946378259)) (node (lf 1107989974220161190) (lf 9371783745845017919518) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 679959) (lf 134154579509304) (lf 679959) (lf 679959)) (node (lf 8121131061) (lf 103366039699506) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1105927) (lf 3219847) (lf 801734195918815274) (lf 1105927)) (node (lf 8486322024707362447522) (lf 13826023502) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 614467) (lf 9150539922645040398388) (lf 614467) (lf 614467)) (node (lf 794719) (lf 9002947931467330224136) (lf 794719) (lf 794719))) (node (node (lf 81000834017446539126980612) (lf 3195179) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12684992653) (lf 17046683664) (lf 12684992653) (lf 12684992653)) (node (lf 8560262142083443753096) (lf 1062972116733624328) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9003074085041038983332) (lf 8781587004781436207116) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 117108257235077) (lf 3408215) (lf 117108257235077) (lf 117108257235077)) (node (lf 8929061900174174208146) (lf 11274616860) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 44535523123217) (lf 1004400584444756004) (lf 44535523123217) (lf 44535523123217)) (node (lf 15906676909) (lf 9002812830075578630164) (lf 15906676909) (lf 15906676909))) (node (node (lf 10551960965571011592206) (lf 548880) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11511308765289750364200) (lf 7600878305864728363048) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 2023623) (lf 1062977069569114216) (lf 2023623) (lf 2023623)) (node (lf 1103514964915290292) (lf 129754989854828) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 1122313) (lf 3244301) (lf 103366038847538) (lf 1122313)) (node (lf 11342766245) (lf 954875282128011340) (lf 11342766245) (lf 11342766245)) (node (lf 125908377247941) (lf 136351925076026) (lf 125908377247941) (lf 125908377247941)) (node (lf 1013431976714698912) (lf 765699906978791436) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 81605370651179753903570950) (lf 3359031) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 61026049777679) (lf 918817891967795224) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 116011094343692) (lf 59928820162629) (lf 59928820162629)) (node (lf 9076870068535266164902) (lf 846767998940528654) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10268893319) (lf 3514795) (lf 10268893319) (lf 10268893319)) (node (lf 103915996995733) (lf 13422362652) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101206733) (lf 1062972118746890278) (lf 15101206733) (lf 15101206733)) (node (lf 17114718383) (lf 9003074038853966594068) (lf 17114718383) (lf 17114718383))) (node (node (lf 123156108132504) (lf 100066497314844) (lf 123156108132504) (lf 123156108132504)) (node (lf 105015911211163) (lf 9150503887250951602216) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 7231790284410349322248) (lf 16711885013) (lf 16711885013)) (node (lf 9372063017957968363702) (lf 747687701855387684) (lf 9372063017957968363702) (lf 9372063017957968363702))))) (node (node (node (node (lf 1597575) (lf 1007675) (lf 882808892064038948) (lf 1597575)) (node (lf 99517413531813) (lf 900827138461597726) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216705591) (lf 7822239238048180518958) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810635) (lf 7674593206973476683784) (lf 1810635) (lf 1810635))) (node (node (lf 900812294652502150) (lf 3490073) (lf 134153036005432) (lf 900812294652502150)) (node (lf 90068884532267569981440010) (lf 136347495137296) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 40136939708425) (lf 139652204838996) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990891) (lf 7674593209172499939340) (lf 1990891) (lf 1990891))) (node (node (lf 1225023080250851336) (lf 3342661) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 131403384938639) (lf 8264952076524132401176) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 1004407180038225934) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16712016041) (lf 7231979438893234110478) (lf 16712016041) (lf 16712016041))) (node (node (lf 84122774184073) (lf 3309935) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638307680295) (lf 7600815249972386922526) (lf 34638307680295) (lf 34638307680295)) (node (lf 121510330671253) (lf 1062965522482430002) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852679219) (lf 1098969579281874982) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 4630683653) (lf 1148555360443678942) (lf 936839987327336486) (lf 4630683653)) (node (lf 88858040197222780681601030) (lf 13087719478) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105015642808479) (lf 7527091336166825705524) (lf 105015642808479) (lf 105015642808479)) (node (lf 794717) (lf 882808890184990728) (lf 794717) (lf 794717))) (node (node (lf 7453250302387237781643) (lf 3227941) (lf 1044949475376562256) (lf 7453250302387237781643)) (node (lf 1351139264859291660) (lf 1144009971319816208) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 128107132035269) (lf 950352988990685192) (lf 128107132035269) (lf 128107132035269)) (node (lf 7852564517) (lf 1098955282677432332) (lf 7852564517) (lf 7852564517))) (node (node (lf 29139004497941) (lf 3408207) (lf 29139004497941) (lf 29139004497941)) (node (lf 92487031301390908245950482) (lf 9150485864056349065240) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532717199) (lf 122606956314666) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 1062937482922655764) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671579283) (lf 3416479) (lf 10671579283) (lf 10671579283)) (node (lf 9076653868811560468630) (lf 116558836432926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038938879508502) (lf 129756533588076) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 112434528969722038816768052) (lf 1098976176351641650) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 4764803079) (lf 3293443) (lf 882798990016839722) (lf 4764803079)) (node (lf 1384489) (lf 14228676692) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 112162400469046) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 846754804666581004) (lf 1843423) (lf 1843423))) (node (node (lf 112159649513604) (lf 3326251) (lf 112159649513604) (lf 112159649513604)) (node (lf 130303739076749) (lf 1117002666804314128) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893214411) (lf 1004384090159480844) (lf 13893214411) (lf 13893214411)) (node (lf 7449927719) (lf 846758103335731214) (lf 7449927719) (lf 7449927719))) (node (node (lf 954846693886673028) (lf 3539287) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339638579221) (lf 11677319196) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395921) (lf 116011094540324) (lf 53331750395921) (lf 53331750395921)) (node (lf 61029808201775) (lf 1062930883168108564) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 86441664369572064459407374) (lf 878300893584719896) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1531963) (lf 112161460944936) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 1099008066416705644) (lf 1777753) (lf 1777753)) (node (lf 8523800691) (lf 1098982773421408318) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 40134926082057) (lf 3244303) (lf 855787295239290930) (lf 40134926082057)) (node (lf 128104447402121) (lf 1144037463741677664) (lf 128104447402121) (lf 128104447402121)) (node (lf 7822338331541218279556) (lf 113263120072776) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942181) (lf 855771899526365196) (lf 942181) (lf 942181))) (node (node (lf 96217938911367) (lf 3178809) (lf 96217938911367) (lf 96217938911367)) (node (lf 11745452199) (lf 6420223625954293252120) (lf 11745452199) (lf 11745452199)) (node (lf 100344827939109294114947140) (lf 950367282910494732) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282196222757368004648) (lf 7674611224670521081870) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 10671546503) (lf 3309923) (lf 10671546503) (lf 10671546503)) (node (lf 134702322573461) (lf 15033171996) (lf 134702322573461) (lf 134702322573461)) (node (lf 696403) (lf 122608164356138) (lf 696403) (lf 696403)) (node (lf 140203773452495) (lf 90170691354660) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 15033704600) (lf 109962102112284) (lf 15033704600) (lf 15033704600)) (node (lf 7010609527555859234970) (lf 6641611587432091074604) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272217) (lf 765699906710355976) (lf 15101272217) (lf 15101272217)) (node (lf 8121131065) (lf 8560036937906308562980) (lf 8121131065) (lf 8121131065)))))))
set_option maxRecDepth 524288 in
private def p43814 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45064dc88d6934b30146fc915b1c6e08248a08277229a3934115918722ca392c18389a50462003c12c82550dd60e541d58e511c621acc0928e410706395c2c888010f3e460419f5165a282461c13b822b22fe45924d2cc051bf21b4c72b915b228209dc8a686c909a245bc71b8e5110021ab4346915f1c56461c1158e4d007e114c104825704b2015c0368def0152460c8b58e4b075638c4092879f001a1efc4d28850a3070e546028df90da6395c8ad914104ee453436484d122de38dc72888010d5a461c11591651c960eac8c1515f84ee082417f918504621a34347915ea30f09dc115915b041208141038e2b1c620bfc8c282310d1a1a3c12b834322e54616007801104b21a5c156517f84ee08ac8ad820907be45ac71582ff22e60aa43478011046145ae1f0916aa2e70bfc155422ba2b645347268209045e08ac1165165980a37e48ad914104ee453472691651cae164435e8e37041245cc02682310d923944400917f1c820dd48c1ce310f3e45f48c0c7bf11d626964db89a4a2ff45fc71b51739c6e45cc8bfc39722d745ac71851739bd230148ad914104ee4534726916522d645ca8bac7951ca145ce6fc8e570b221af401f84531c6e38c4092879f22fa23ac4298891122a26940a5814908d61efc06983d3179545968a0827722b60824369822f070639028a0cc051bf2456c71b82091c3e080c8b28e570da645cc725839d1c820e0c117823504be0a0c0088013009a39446f486dd22ea44e412088c910ae235c476917b1c5645f48a08e30a2fb049419d517b814e0a7c8bcc72f0e5a39548bbc78b1ca544e617391391c5545d61ef91511c620f847158327055144e617282f505e644e28b9d1651cae1b4c70f8203180a37e48ad8e37041239041c1822f046a103c12f8283001e00441ef83e907ce39447158e310dba04941cc833b11da215c4648241226238241728def03ce041247fc8eb136e23fa89ac20906ea44d28b8c45900aa1b54240516f8b1a1644726916d88b2015436a8482a2cb387c8ad91651c6239041ba8416912b17dc2d5486190c222528b5c3751c8145a64db88d4a2cb080c6028df922b638dc092879f07320cfc4758853134a45948a68e4d0d7a16448b3c7ff0f7d459671b839904061e7c6028df9024a0cfc47588531306097c1418e510d62200460cc6dd0dfd30168ad820900a2301472986cf183208d28b1c8c9137223b2602cc19180930fe10382690732458a602cc051bd201448ad8e37041208d411686ad0d921b4c13b8e511c3e30fc7158e571002097c06e86dd015a37bc8b0d1312277231c4298c5593061bfa61fc051180a33f46f44c058e9201448ad8209018230147158c19046a08b489e86910d921b5436982771c9a148472084fd2276395c71b8e511002315470f8e310732458461f516389ae002419f51618fd60eec2e48814a2bf09648aec0190559301615c8c0518330e047204c0581821d24028915b1c6e082411a822d0d221b2436a86d304ee39447268e5709fa20047208521180a30641b08e31025a435c1ab87eb07ce2054293c5c907791486293861f0a41456e1688e40a2b3079c0fa5157932221e64b58878a2ab21dc8a9c9ab123145463d28356a29f0c04154422b80a237e40268de9005a004c008845304121a3c34886ad0d921b3c369822b1ca2394c72b84fd0b2211ac48a8853118e23544bd914f1c56081439680a705720a741ef84151c81453e15682e5060a0c0c17f8e551bde387c39486db00c2080c34582470f3e0e541aa8e30a29b082402a86d50461452e4028e36a293263c8a3c9ab117d451609691418f4a0fbc1ab513da27a37e48a08e36a2870fbc720514186be0db47208e311cae0fbc89fc6d30f4a0d5c0098234a27b014411a86910da638dc72b83611c8238c489dc3ef025a0d5a89ccdef1caa02dc3a082aca26f1d3c46a89b7131944d61f3835106a6004c3488234a267193c2f98672a263081403082e9048544be0768c96a25b2214895c9c9115d04362df88b313622562085c10b003204323eac7a506fa1f52894c3c907a62c8a893c05d0dba090a892c0bd0c6d448e3d286c50f9d448632f866f107e18c42a14929934624a288fc01f001e1b44241511d8cbe16142f985dca237197c2fe8674a233197c2b484df0a89445e33090f499fb02c416280dc99f733ec67e85dca22b1d0c1565113880e444641588290d55443e87181f1038200aa26bc6dd0489134626b85c509a1443622c85a30da2121239fc6b10ffa1c0a39ec73f0e7a18da885c603035d442630181b08e0f26fc4a647058e0e19ec3825107838202fa882c6470b2a440e0e59101929e26c445350ff914a26fc4b750fd89b6140287dc20904160a2287cc5fb0cbe15b4879861f0ce143de330848f09be159c2a250f5891e1522879c48f0cbe15b42a250f1904e210a2b9c65f0ae6194433850ef89be1472876c8270f520d5a875c741056143a645789c9112d439e30281b0939b22dc4bb89cc928f06e41f141b38e8a18da0d4c1b30b9206a2200c9171372251a1ffc4010c6a0ffa872c6db0e5e1d9a871c17b037e07c2870c31f04b9437e0e181ea874f0cbc1d346078bae171c04a84d286e30cbc1b845af8afe16bc3038596a1bb2cd463383c3189d436e0b781d8a1b302bc0598636a1af04b41aa50d584020862869c04b01bd) (q (ReplayFast.packedGroup 6 0x450e8a191f0a2bb1bc43a0915d04b945ce39d9172a3e30f542098e408cff08ac70b820106f20ddc72b8df90d7e00f410d43d79c6e08ac8fb8e1687ab38dc1158e1704020acc1eb81871c820b0c16c82d71c56394c6f486bb0e5a00e4053867f1ca209bc10c88bb117a26dc4dc88d512020a6c14e83df23e2392c20d83d523ef0da41b58df923d6395a8f8ce41058638ac16b8de9014e0acc1158e1704020b64729872d00721aec71b867f1ca209bc10c88bb136e235414e83df05360b941eb91f11c9a47dc1d6882f1cae1e9436891eb0fae166c0d751f79c820b647298379105e395a8f8c22b1c2e00e435d82011c6e09bc10c88bf1356263c27e874e8cff39041618e2b05ae37a41158e1700720b6472986bb056638dc100867f237e387c1308219117626dc8ac878f1ca946fe10783ab0dd609f418382568cff39041618e2b041e392c8ff867f1c3e0bb48df43ad82ea0eb422351eb841e47e28dfd1511bdd46a636887d0a2b31cbc8d4513f8e5e0bc4054829a87af39041eb91eb1c560b5c8df80a71bd10f5e8ac8e1f240601b4184913f07ae39028a8c3090dd609f48c2513f9c6e083c1158e1704be09bc89f825887af47ac71582d71bd2029c1158e1700720b64729872d0d76456470f920306120acc71b820f0402086445d88bd136e26e446a8901053a0f7c9028e4b08360bbc72a86f1230a09f472891f707ae454472b836b23e10f5e71b835b06f20f5c4008e56a3ef38dc1158e17025a37e41b491f6a40b47ac71582d91ca61cb4159822b1c2e080416b8de9014e235414e83df132a456470f9203061201b410783ab04ba112434c86d90de220cc1ac8e5500421d8c2948108a407456470f91eb1c5637bc90182ed05e2392c72a86f1065247ca901d1eb1c5602a472091bfa2b2387c8f58e2b056638dc1158e1704020b6416b867f1ca637a418383ab0d761cb401c829b11b226ac45f821d04320f0460e5159a3d638ac1598e370456385c13091ff22b237bc05482e900c248041ad836906d637e472b8e410f4a46fa900c06105d2080490082430cf61a0c10b91e323e9480610088c7119226dc4dc88bb11ae085c33e91f4a3ff392c1738e410cff0acc1158e1704020b6416b8e530cfe37a28acd1591c1144862e285c7224147f6096820f06a247ee1bb8e40a3f304b41bf9150a3ef080435a8805042e0f5c45e89b9120147d605482e9053546a617586df235147ce10783070756095a8f8c80107ad47be0f38446a3db193c2d451eb858639028f4c20104c20bd412051dd816e47728f3c683048d479622984fd08d546768ce8104a3c745a445d51e1801e04128efc96b123944f61158e17056a44f28eec3030559476e8c088baa3b3142c28d8636a3af124426a51d584ca387a33fc72d014e19fc8b4829aa3a720dc3b251d18dba1c0a8e7c6e70d55216e2c8885aa39b0b1415751cb892600aa8e4c4530b2211a28e3c20f0d2e1a7c12e801b06b1470600c802104ba1a641ac51bf825a083c1158e170402435c1ab839507be0fbc11f8e2b1192450414b51978456385c0168041007a39346fc85a3025a05928c9c6cb0456385c0168041007a00e47268df91bd211642d1919290b73934027919690af23544638299052e1a0c00382428cff029c1158e17040219fc14d872d1ca60b64720467f91b2216c477867f1c3e235c42b88c9117608ac70b80391c9608ac70b8201237e435433d8241073a38da8dfc22b1c2e46f61308e36a36717d42ee467f917608ac70b80391c9646cc728867f1c6246f48df91c11c9a44dc3ca8e52a3830d6c1158e172382395c71b83691bf2471609691c380a6168c0b251c18456385c1b58e36a37f0d6c1158e170d5a1afc3608e571c9a1e943eb85a31c6e0da46fc51bd8dd6082c1158e170402087435686bb0d7e1b047298e571c9a1e9422c91b78ea61aaa33fc8bb0456385c01c820107c246dc10e867f23770cf48dcc3971c6d46de1158e17236b0d7471b51b3917608ac70b80390d6a43541378e36a36301cc12d51af80a644328d6c7a521ad204640885c7103146ae0e381c5005546a610288c711aa090c003829a90eb26e443a51a791b245ac89851a58e5e3952428c8510019468e18a806d055a1a5c12e51a184060e6419e519f90aa00328cec1e71c11466e3a18636a33326ac4c751978b1a1644726919588b2464e28c8484a323114c35e859108d514561048051070208d2284c5150a1218da475c9b711d522860cc886790ce22828c7c6310a45463622c8484a31701cc2ee5187923621764ce89a690a704943cf8207122a246c429885d11d6224c4d39187067d46261e587bea30f1efc1e5814885bb082402682dd045944de3968205014e13f489b518580da09628c1c25504ae006434b82b0a27f1bac7285137a26e0a6a4c9c209227d21964328992a30326dc463517f814e13f489b829ca2df082402a86d5046545ae42d88ca93031a2c43289808b3b16742d185dd09a2456e22d806f0a821bbc24c513da28638aa39cc72d05311cde39b87390c6d3016355802b04a61aac01587f503060ef24d2c2090da61e9411a801306a908ae104915b1c6e30146fc89a506b60d7c89e836d045638c47158e411cae097c13b82830f4a08143698e1f1ca208d436e8013009a45441aa8de907be0f9c1ca8e4b227209048bd91659192) (ReplayFast.packedGroup 6 0x1fcc1dc49a7839a266645789c91145265e0ba90de923b197c89948f18fce23b63e588db8bee204a46bc5eb0cd123560e081ea8433010410c48cb8ca611b42d348c7810a231c4db8868917f1bd437985dc913f209c42dc7f31081215635887fd0dfd1a2610586f523611a1e351869700ce096226bc04b01c90ec64bb889e873f176426743218da2168c3ec42cd8642392c17280e71c6208ac70b8201059a395c1b286bf0f3e0ec41f08e2b06060bfc1828def1c3e3954030839f0dbe091c46388c9136e26e445d88ed067e00148de821a8763039c71882cd1cae1e7c1158e1706ca0c8472582e50402135c71583b11c3e0c2442d8def01520a7c46c89ab11de46ea1d8c4d71c56039c71882cd1cae1e7c1158e1706ca0c8472582e504020e7c19e88f1133a233446d86871bde0c4472a872f0dbe0ec2343c0a900c2479c14f44d781ce38c41668e570f3e08ac70b83650642392c172820106060bfc1828def1c3e39541cf80610dbe0cf48b18246859b08ac70b82cd09ae1aec35a91751ca50b3634182cd1caa22fc8bb42cd81ce38c41908e4b10b6387c1cf86830d121c9c172822b1c2e080439787291c56394c1068303058e464c6f78061048e23244dc88550d0e0f7c1578e41014600340928df9070a0b32343c2e50456385c100885b1c3e1a0c0738e310642392c1cf872f1c560c0c6f78061048e23244dc88ed0e52394c1638687067a0d6c20b8e4090b70bfc18591a51c55135e1908e4b01ce38c426b91b90642392c17280e71c6208ac70b820110b63954182830b062238ac70f8def07c20184054829f11b226ac46591bd047d216e34283211c960b940738e310456385c10086df1c3e0bfc1848e2b1bde0f84054829f11b226ac47791b50679135e26b8e53117e216c72a48bf8642392c17280e71c6208ac70b8201060a0c2c1888e2b1c3e37bc39c839f00c223648b5824690b7135c72983211c960b940738e310456385c100885b1372235c39c8e2b06060bfc6f78e1f00c20e7c20782468e7308041f082b70e71216e1908e4b05ca22fa26bc3211c960b940738e310456385c10087951ca2135c71583e110b6387c18583091caa37bc054829f11ae26e445fc99723a5216e1908e4b01ce38c43ca8e512326390416c84d71c560f84172822b1c2e08041cf82650482231c46489b7137222ec46b821b22f60a7c1b18de9014637e442bc04b01b9135e1908e4b05ca039c718822b1c2e080418182ff060a37bc70f8e5500c20e7c13284d7081f232c41b89ab13321d921d8c247000e0a7a190c3210456385c18391bd1c3d0c8619083071c3d0c8672083011c560b941158e1704020c841ef830d061e37bc72a80a90e5e1b7c8d3829e8643039c718822b1c2e0f5c8da83011c5608ac70b83b1240222ec6f789b70642456472a43d78566104a166c2cd081d0ec61158e170402085410b802d008200f401c86bb0d7e39346fc8de91ca6395c28c910c875f0e7436f91e885331b2c3ad40e781ce0a641d783d6853308ac70b83b11bd200e414c80e7040247c41ef83f5227a38ac10a80a7117626dc46a9179053919fe40286fe881b02ec31b43d586021cec15543b18532039c1ea820f0456385c1d883d710ae38ac42d82b71c82394c20683790cfe0ddc72b88c31bf225ac01e891d01c613b428c91911c99216e10783d501ce0ec442b8e2b07ae0a641158e1710b60c1c1868e1f240237ba42dc20f07aa039c1d888571c560f5c14c822b1c2e216c72a88bf015a37bc9008e1f0756167242dc3d50456216c195878f0511216e073820f07620f5c14c822b1c2e08041d591bf0de2394412e86b52296006c10b91fd06b223046fc86910f3a1e944ce8e57134e1efc417885b1ca522fe10783d501ce0ec442b8e2b1c820f5c14c822b1c2e080471b8def227e0bc446c8bff135622fc33f4e3787aa38dc00780dc9c6f467407348578162453a2cec20f23810ec607383af87ce390214cc0e71c6e08ac70b826104de387c8df8e5081cf47c414c913d1bd20f541158e1719a2334c72083ef07e60fc471582b71ca64764071c0e30022039a14cc3d5075e0ec48fd822b1c2e0f5414c83af0b3a395c35f83b106b647c41ef82011bf20e4c01e83ef043a38ac45d89b711aa215c5e551398c0a06ba42bce37041e08ac70b820104c209bc70f8e510dd6454412b8def05ca02a414b459d87620de472043b19c6e083c1158e170b3a300a1d7d1f107aa0d0c60191f106860a6472583d51c6e083c1158e1719a60da41b58df91cae39048a283f31c562f2c130826f1c3e39441d89151108237bc60b82ed106e30041858e54853347c41ef8e4b07aa38dc107822b1c2e08046688cd304be450c71582991c3e0e7489c8857136e22ec6038343075e0da41b58df91cae39048cb83f307e2086436086bb1c9a394c029850922190ebe1158e170402085c10a86bf232e395a14cc25f228638ac8f883df1c6e083c1158e17040209f472886b5075e0b94124830b1caa1cbc14c88d9135622fc10b835b0b3b0da41b58df9235a395a1d7c22b1c2e394435a91431c5647c472583d51c6e08046688cd323ee0e541a68343075e0ec46018c0106d20dac17682ef1bf2395c6f78e55232e167410c88bd1372240440283db030e05828fbce4b041e47dc12e86f11caa0bbc60051f79c9601b46f782ed1801))) (q (ReplayFast.packedGroup 6 0x4b6c96b8bcb16220f4c3318c0b00fe1bec75b8c110c9e19c42bb8ab7013e038c9648c0c9d6f17c43da893d2496202249ec5f10c9a4942491cc15124617fc96c4923a5b64b5c3318c150c9a2f2c49e86210c9e19446088c0d0afe3adc2098c090372207c491867903e62adc07180cd1d8a4b8c2a990f5181d248e2b88579156e303c605865909b64a0430c89231392258275bcc1525b62f2c96b893d0c9e30443da8651181a187c331889f180e0f2496f866d156e038c06692e3236a303c2a98eb6a5c730346088a2d18161bec230855d1daa3b4c363847ca5c3193495352df981a30445e586790af22adc0718c0b00fa03342308de11d163a04024911f01354b760ba9228a5b7305496cc84f18254b5e60a8849182d4b569018190a5a707cc0d652d183e645d2967c65f03e6265a49ec65f0cea19c40f98ba9127a2ada966c65d02d60762965c64702824812959c55525654876104921c922726c449348ad922622b2964c0cd1bc54b063bc92c0a4ff111493f48ef935623ba963c3cd18054b16453889b03214abe3f58816a5334a6455b48a596222f2c91e8c0b00fe0f4c2f88ab7013e229495785710aee248c6078c0d01c6272432584db019a258465b8618914b197c33885f3182215fc32381410322225c44c89c9137e2584452894d0c32072c2ca84d90182033422f851f18194ad603e92b4a1eb198c3ba856f107e210c87a87f3061a111a42dc6650886216a961d28b12454b06332810321e94afe2bf8594a57b03340e752bb8876210295cc65f03ea19d295bc1411cad4ad6940811f124e26c444452b3891212ca474c9a311d20bf2958d28b1109496e325925a927b153432e923d0ae215dc9578c0b181e303449180ed0912136c4e4893ca55f48f42b88c0b2502303a729c6471ca54ab63028812a55708241c552a9902e1ba42ee52a7828e394a952c7e710254a8e0a381cca52f0e2c94b838ca54322cc47d83a890bf00344b5885ea4eb10dc93a529f82d6065294ec0790331436e32e842b21b54a6e331889ea533303407180cd0abe3a0a919c54d0ab2157c607923318194a5e0288230a52b197421390daa36b123c8da52939bde221a948c929113949f6325927c911b244c446528f91362222946c06f021124f649e8530a517272449e5193808603720cdc20d232506460cd85b3032149b6214926ca487197c0f99242a513203c9078e2aa4ff198c93f52878ab2190432b84db2506221444589c9134624f44b985310b6219a2942c57f0bca051c3dc86470b2d16962c285a4a50703342a9811c9197161446552818df617b403e84890aae12ca93fc777108549f606681d2a4f717242ed8812a4f31fa4384880ea4ef1774407871d093135ce6b985dca4eb0d0c5ff52738cc61f9c42052718fd60ef291ac5e7246949be82784fb1d3549b611c83a8a4d715bc88b52699396268c4745267828207322d4c5850b514996326813f2442498e8ff8194a4a315fc0a09250a4c319940c081c303e1497e0dc9220a4bb17642eb83b8a4b703340e5525989be18da92bc8a3039d0ede0a386470f72394a1dac3b50bb60eda92ac647028205ac72b52538c42188c20152518f6a165a8bac66522e9493e32685f10f6a479a8d6c65f2485186e311861b2359493621b9176a4971c1c4d748f98c0606b21f1c3e311f2241e4df8906a49315fc2308592a48f118487e52458086038247bc9c911ed490e2ff86748efb1df491f5241891225564e489550b7d48fe3f687f10d5548f632f85790bf619c291dc9cb1287268c4a1523980f6066291bc0cd00f6378a91ac141032948ce3ba848f09be150a1d3c7dd078a0e9a918c16d079648be323922d82821ed472b522b865e251a914c665087a437a2d4c1590b51489e2c48636a44b1fac40952238ca215dc3385221827e073290fc07b03254876364822ea43717a42b08668a3db16148f648b9922622e247dc9b111f548664b8889b9362226a90bc7e90fca1aaa90ac5bf112e27244aa51b58eea150a8d8c657037619a44b689c902d610848d848afa36a22ba909c82510461aaa908c04b02ba0084072520f8b12208c3d548958b0a2252906c663104e10f4423520b8b0a194c2d452098b0a16a22d2c46d0b49481e2c285a492eb25dc4ba520583720732901c1cd23ff37bc44c51fd836a05ac4d381d8a1d343a40ca51fb904e10f442051f98cc611143bb8844814305fc24985dc813f027c00780a09c571c4c71551f78df2205a3c0c77d0f021aaa8f8c443077147a63e187c90d55479e0a08e538afe394a8ecc6630bfa19e43f386750c421e4441f51c186860ffa8dfc343080546f63b491bb8ede1aaa8dcc605035946d64e4896ca36322bc0ec51ad830207aa8d2c6051c3d456632f91589caf179c2bf8e56a33b1fac8cbc6010e3a205a8c9c73b0559271e4e489c6a2f7043c0e551798fd606048bbc343077145d621a818121bd458e3e58416a2b317dc3278674913f10dc44f514f8376207c32e816f065e10741f18907137e22c40ec514b891e13524dec9bf13794516066807b1bc1450e2bc8678a27b2534899c9bf124944364d8894e9caf165c0ca8e55929a26fc44c4e538b2e38de4a789b1114e0732718c6e5107d38ae3f386630e121aac4128769107d387e0bc81ac9bf316143e3873d0d5522de4bb88b69bdf26fc4524bff82f2) (q (ReplayFast.packedGroup 6 0x155c95a51278cba47f2887c64723cd214e1b08852a20b199488750e18afe44124e4c7e324d926fe2f591b09373193491049b78db6474a4d8c2b9226d26ae2b791b49347195c90d42198d820862050c665014126861059172933b08348c14995841a468a1eac20d07a9262e10691cc92ff080c8fa497d8d7247924bdc20d22b9081e103917c92ef09ac893496b83e62d2a0edc65d03b508fe101823e92d3082c870433f840e0cfa19ec20706790d0610383408677081c19d42438406090a123c203048d090610182408537081414d4297840a0a5a14ec20505390a7e102829e88cf114c233446988a611a2232c45308c911ae229846a8b3315fc2cc42178402085a10ec201043914c632c85308b2f15fc2cb45938afe164a0efc65d03bd075e32e81d683bb19740ee48398cb620e229bc6590a6d14d632c85348a5f196429745338cb214ca10dc20104350856100821492b725dc4ad492192ee2482455c977115521664d5885892bf26e44af49599372467a48bc9b9122d22f64dc88bc926f268c49b488b9346222a469c9a311a524b64d8892c91eb26c447a4957937e255a499c9bf126524464e48958824f2724093490593922412431c91110c5259e48889a092cb24444c5491f9222247a246c96b091922064b5888090df25ac437490f933a243a481c99d1205224e4ce88928d1726dc34544dd936e1372428c9b710a1258e4db8994921b26dc486487b936e21ea345c97b0d1525864bf868a92bf25f4345461992d218624aec9650c31256e4b3861892b3258430c495792c618622dfc95b0b7d24be4af85be925b25642df492192ba16fa447c9570b7d137649684dc90c724bc26e448d92421232093c88f024d0036431800c90b3216400652f58dba09161018244a5e705bc0ecc65d03b14bc62f586698cae19a2977c3f505561a7c154802106ad16962fa86530b494bb60ba81ea9c63198c71852eb8c0a4aba960c56f2581235633288d4932f19944cb5191807e464289fc205227d477610691dca30b082c8c247d58da61f524c9c37d132526961be89a4a22b083488a50f18cc643c2876c20f21d943ae10690ea846b082411a4233841208ca23ec45908f9120e22c84828f5716243d541318b1604c2117c209045d08c61048230845b0824116425b8416096a12ec20b04b90aa610682a88cef197c33b46758cbe19d2339c65f0ce519c632f867084b3082c12c42578416095a12ac20b04a916b62c285ac8b4f16142d345ab8b0a16aa275c45d09d511fe22c847e8903116424045458cc2151233cc65f0cf1126622d84988563083415842ab841a0aaa157c20d055d0ab610682ac8a8f19842a345438cc2150a2a4c6610a91152e330854a908f198c423483f8cc620fa421c6631085385e1158e1686af083c1ab4359841e0d621aac20f06a90d46107835086a7083c1a950d7841e435a974c17921cd07be33281ee83d319940f450df8cca437a0f5c66503d507b633281ec9083198c42048458cc62112930c43524c1483e3f6920ea2a3082c8a8515f8582457a2b9c5fb0ae5438e33290e2a5cf2094411876f1c564b968f48810a5c7060421f81f18cca07c2919c6632465124624885dca5bf075c30a8530a5b705b446bc5eb0cae066490c88d6a5b3137c29152d78086025a964c2391c354aee221861a9c631fc471852a78dce1c92916c4b1240b193c91e51fb8cc2123c2ee51f79096305a516c36d06de404a515c5f7145628b44258c170fce204c40b91998f8238aa8a1c26b1ff1332648388b098071f9c8fc4819897a17722cac43503020ee2258c8a509621654242c601145a1c7491185791032205c2eb84cd09aa1b440248484929b197c3009142924f1f9c40b4595914a30442588595182524663a791991231165630085e1145628b44258c170cc61f9c600892318064b840da81b9175247ec60444b1982222945e58c0b096217042e386050bfa2c442ca8c12913f1934902459580fe05042f1864d145628b44258c17113e30240dc92d523ce0f341e387ad1022300c60387090e2638ac90983470f5512c66088c0b114a2f2c66489271622050432684b108c2488c60644b180fe178c2bf8595129a26fc49288990322064c1e385bb180e12c43f591f6929f1ef4970493992ee24e2493cbcb181622946088cc90c9a48b40f98ba9156e06d403e9223181a11842ae80cd124e26c492549278bc615fc493894f096a164c37c92518f5a2042925c64d114e073a911c65f244548b632f85e3223619e4328854d0ae2303455b8c0f08c201f40669133891243f425790f5a26624ca664cc13181633244524eb782f206ba664c64d145628b44258c170fce248c6008c030bc6227c95381b9181130063f38813102e1f0c715489f8cc6195c413889f257620fc4208c0718021dd421e8c0f1752155407981b502de19a445781d692471eb440948a5979630544918b11114a332460885f325b133266648c0b0bf64b62664c3d300fe1bec75b48a5a5b6248c58892d70cc6305487a889f181206e4452923d0c9e493c60848a5a5ae198c96d90f5113e302440f81b908262f2c60a892316220f4c605807f0df63adc608864f013e33244524eb78be2050449e8eb7129a16f44df8899032d43d696d8bcb182a248c58883d30c9a301c0b690f5247a193c9168c10a1eb305460387dd1246) (ReplayFast.packedGroup 6 0x4dbc2c944859826229455b8b5b27b6303406681f3175206d42ff923d245a15e404a87210c9e134426a8c11090a117c9c98c1502661794870477b8efe1dec35553e18d9a12029efc5db10814f76230814721c14f6e4528c1327b317fc91153c7907e21043ae8419278e14d29ebc1b521b54f560da81d8a7a712642ee53d181da4cca9e7c593264a141a9e6c64321fa4c942c953cb88c23a029e4c81f12214f1e4a288b903b54f163de81471edd4f0e451912b2516302660481d6a7831a643e853bf8da211f29dec721277715e426a53b98f461f429dbc17701354ed605680dca767209c42353b18bae13529d7c17903614eb62478542a75706d40e653a989b624429d3c04f08fd4e96302939f2747176c0d651cd8c66148a60bc6d10905304e60988a5109e212c60a8c170fce4e7c8e653a189124bf29cfc605273b1c7c40b539b89061b3429140ff83e203ee07d80ff005525a60368968a73320047e550ef8ad643ba9cbc8af0cd14e563f3883e8f570d3c3d553938b8a17640d7486390c600329c8c71b0d554e3e36a918ca71b0254885538b8712448c1c953638bb606c2984c1750361491e9238596a4db4afc923c70719df25bc3344c098b7614c2603c41d03764bca515c61503ad22965158cef114a3044588c5f324d922965ad864d16222adc67781412716302c03d88a5182a24f4984895302da05ac4568c071752227c60448a596b62c440a08a2b156e33bc452871f22364c5c328854d0ae24d8c6068c0f126a0334923538b945633bc9c4c5fb0af219e2980cdef0395486690c92fa9457304c5159300a3ef175c2a54a2b982647dc5158c10a70f01dc08b538582da0f2c91a5377888607aa8fbcb5b1622050460986410bd647dc97d896f0e0e4ddc2cb538388be14029c0c42525994dfe0278480a3ef47dc55b4c09a2ea30229bec16b01da064c9bdc89b26754de605680e0a66f15bc99b5377914a4dbe3d687b5182a4d7638f8810a42b1224076921526754c1e9838596a42b244c25951a38c8a050c3de859699df2c449b78c0b0bde2adc03d91a30a9a2d6c0fa81ff0c9a19b433785770ae230340718c0f019a1964244913308be118460885a7240e4d743e5837f182a212460b8cef180e47c60c087f323e133be0b683cb0fba4cd46779214a6bb2c4455b8c0b00f6105c9ae8de4a6eb117c09985a6a6e716ec0cc53718c6214929b7d1a326db15e40ff536b809202629b4c50526cf24dc454536590221c8c38d8480a6c72c442f3910d24a2165a9b0c06301314d7e21e9358a6bb47d49adc099003605729acc82710814d5e420883f08321d740ee853326ab250c45a535381d204629a8c049008614829a7c51d009e120a9a6c6150a01395672a8190a60b10fc982534b8fde0d1c3d55349854a10129a3d0d901c148862df89290965468e0ff8ab716222d6c0fa9221181a038c0669303182205049a38485182a21248d18c16a68f30446068ab71622302c03d855d08c237a47388ed3008a11fa8d1c64d0bf648f48d186211822216c0a087b5180e05b41e58e56a68b1aac9a1c4e50ed6150a910cb5b156e2c44328932d182a2124338923d182e17cc6058c1100f6050449e930912a605b44568c07113e4882447c57f09aa1344243845f111e1c1c2c95341838607c299fc02102b944f634c87ce896b12d41a2d13d0b2505f60be8344a67b4a2c29a533b916625048be53398086038400c80988a7f1cf429f84eaa66f123c2a2523382da0f0c0cc51f78ac2302c91991f6a66b05b41e58198a6671224298533192be2612997c04908fd467e27086368307060c8cf532d8bfa19c2995c16b036a075a994c99903ad14be91d852ea64f13fc992c93712a143d625690f509fd4c8e0bd802aa6433f442548fd4a63f07a40e18448868b0d14098531d842e4c6e46289650dfd4c6636884808fb3137c2a147d38fb21a443e953178bfa19e298ac6150a614c4e35a90d4a62344f4257530f90be2582986c5fb0ce14c2e3638480a61317c40a0893d260f39540c9530584920ef2981c64f0be619c2980c84f18294bfe02a86d504694bf626d852ea5f7190497852f986860ed297bd2072412056c24052dfa58e481a96dc5d7102d4b1e0298480a533180439184d30bae2052910d29b181146d6328867097971b1c23e48a596b6229425885f7156e48845e5854d123a304c2b092990ab2302c2368c0f0e3a46c624784cc979748845e58b11156e01e45ad864d096222948da92c71816027c8d88c0d01c603346f051b18bde194c2bb856b1826303c978848912e2244c44d84af08be46c2963cab700f215e42ba8c13181a4bc40668979111a04828dad22117962c4455b807916b6193425888a5123a3824609809f25e24a6490c91b4a4432d6c25888a50bee07fc910854d234548865ad84b103fe193c5e58b11156e01e432688a50bee4b1c9168c0b0bde15dc2b88c0d181e0334899845f236248842d352c796b612c445292b58bee468a936c64f0ce9488644c81331bde074a90dc3c725b546c62fb92072362169a8fec3cd032147d602280490b4d479e0c191e580d217728e9c477240d47366098b5b096228ac45251b58bee232c2d291b182661f2c9638190a347193c338519f82fa00aa8c1c4ff0a5e45fe94589309bf31f046fc517d8cb24b7a8b9c6b922fd45763028c00a26f)))) (q (q (ReplayFast.packedGroup 6 0x198c2ea86650b86342c67d830f089953761698ce2a9b71bc48c254d980720852a6bc605102d3dc61b49028874b051c7b843a3874a16f41d1409d8c02181404e54d5816e0c5415651558076119c8aa80d4a9a700cc86a54d180e601b42a254cf8e760b1c8ee54cd8d7629e4a65d1490e9d29e601c90d494ef29e453b802aa9931e941aa547f808651faa63c771092a150aa62c65309be15ac3aa84770a39530e26286c70092120a7ffc60502b2482c7ff85aa96b7154c5ad53df8b2e440492d537d8bc64df28d0cc7519462f04914843d27bd04ae09580b500554106036947890131f7437d8808a02f1e7c8d04fff8fd605e440a81af1c73012436384c509010396164804d01c9388618282ac9c33388480b8fff04ce3862710ce3904c209b47104e399c72098c82054c1802a008c06e54bf816247868f080dea97b408415a8ec4a9770e4c0968358a94352eca508ea5056e3a4aa50c2b9294152ee7649025056a41baa5cc2b9218152de008802102bd52d6007801b02bd52ce0f080b5020952c6858906705723b02a57c1a3012d52b600e801f247d52ae3678230a48f178492354a9900a3ac2a53c88d12f1529618b8256a94703340904b758ad219c2564c6d3045d2a5654a80d301962b2254aca95019e2dd2a50c2bb2009527e026822ca83f507c458549d862e5252a4dd0d910ad526687f81ce99df37bc6775497860a52563a082aaa9270adc79f5263850208b283ec16d0bd6498a7abc02102c93d4686c945d01b93d0e7a88f5720220db47a14f5786d60da47ab4f51a0fa3d441b7900a876f17941db54918d9e08baa47c04b02c925a600a8017247d074632580d303a1074e37889688393072430681d2a91b14cca45c60b0cd1522676687fd1d8d521e42188450fe2484aa42c721284d1846308892ca907040407e802aa903013ca3fc0ad01bd51f64c48700a8f7014402a85a6a8f309743f886f1108d51de45a8943116619740768489125a51d63088530a6034c0445854718be6193c9039471241151ce3e886d10b4d51c6029815ca8df18843118404a8db1ddc42288430b8e1fc431085a724121b44909546b801e037aa34c8bf04b9519e066855d023151962ec817f0a8a518e273802aa8c315242a385d90c6607c2465c5f51195517e2fa84d4a8bb012c02785a68a5f1d8424484db0a5e20e2a2dd23f108951660568108a433486491a477d90821df442145af8ac216baa2bc70128ab259446253e9a7d21c02a29c6310a3951460e181eca89f17242ec84d2a89b1b44269544b9f6e3cd41b18f80837f06fc0bd81eaa89312c42334e57827e395a006c0c90019511e3808085288b21bc4c45263827e1904931925ea88702c4a20c04301bd22de26d8532874f0e9c45b8c06a1d3050c87453bd8bf64ef2a1fc6311085395e3238e56a64705fc991543d819a39aa5dbc1410bce06d45db543b82da05ac5a454398cb24902a15c6512855488632c84892441502e49485bea56f191c0b692b6a81306d496653eb8be201ec99a43a782de0e9a47ec143281122de45b88fca79f03cca0581de9ee31ef47b8537d8c8611849e743a7883a0e9a4adc95b138543a63228e56976f05bc87492f2975712249be4877a28e21da0c2c129030926d602889af8da608d22ccc4a1083e10ac5d544a1884e106c2148bb6832f15fc2cc894b12a61c1c4aa8867135e065c2508808935b05ac87492cc91af014c8c645af80f6235a2ccc57f0b5e16644d68197112e219c4aa89b527d526b624f84a912aa26b4404537d80f64df2374c6430b2d1b9e37486e70bb950de31d8596a86b190c28293250b2d1146332866308a150ce23092be983f10ac2168c1ea8131914a04543188c24f32a17c5710ced0b3e167819aa85b0a8c355542b8aee19daa14c1b90c9a073aa13c48f0ade1352a12d3f50999508e1e19264a8431ddc4225405827e5012a0fcdef039d059e455890a82c3059c0098160a83b180438e84cca81305b43de9408a5cf1f9c42092e71089506e7158810a8330d3c1a187d6a82f17f4912517b82d606d42f381410c8e4c1c2cb894b12a644ac456917b03ad50566f781cc801b03340618467123e0032a09c04d01b9504605b802a932b02dc4ca540f8206152a998d3310e0550363cb8670a8174d5429a54098786395aa03c61f0ce150161e18194a53b0f4c94e540381620ab2a00c8f7112d4ffe3bc93fd8ad6151a9fdc06725ad4fe63ca8810a7ef46f441f53f5809246329f9c45d0c6d4fc636987cea7df03cc0eb53ed8eee43c29f5c49d10114fa64b2800ca7cf117c28f53e58fce465a9f1c63b0cd14f6e3ba8542a70344ac4b689a2a6df1b94909522d8bb607c260ac841108a4a9440b882510461b9436286aa9827109c07581dc9823484c41f4c0f8842076a606c04d046925864b091df08cd302e4138402945703b4515853297530a9c2024b5b81da046255bc0ed03ad22960dd93808eff01e490d44b1923e2312242c8a5182617fc24286750cf2193c328854d16b630442588c0d0af215c455b8c0b181e03342f1846126de4f32242c8a5182617fc0f98ab717522d6c0da93db181a192c0668485181615743bf864f260615c460784db091203b4298893f1bde24cc0e5937521f91dfe4528c1316b612c40f98ba9036a4f6c6068ab7019a30442428c0b0bc61184325924b221a) (q (ReplayFast.packedGroup 6 0x526631d949927c554761419296aa370a0ca7255198372443aa8bc5f70b4d5456302858708b61faca89c1790bb954460ba91b8a4bf4bec87f925eaa1f06041de550d85062042a85ca5308c2297aa84c2b705764174758898b8162262a8d8c56f2361541e32785a6aa0b168c241418588764d62094c1850252003c0ae53918e224e42887c5e7221d30562fe87e71829540e007801901c1465602786cd23291dce3b9876d0d5554065f387b517c553fe4b793e2a9fb1bac13b86c90462003c12c54fb8e824772a7ccca50ec2325a167c0b1059d53de3a386aa9b9b1b6c6e64977840625daa7ac343089d53ce0338096a9570134a5554ed81620aa2a72c6c929bb013411851bf861a042a872c6eb04ad377e3cf83409bb706ec9664dd98d920a146e9c047046118a613f86289b9b1bfca2a821a9b97230c43780809b93021443788c289430c942504db98992026a6d6c6270c4a53926d4c84b19412ede1e38bb69b2329c46c6c84b14c9361e375825a9aff06e49274d63977e11845dc4d4d81da344266dccdb1789333e5d98c69186f109462d49b18d7226c2314c6eb00ce096a2eac72d05351286250825f0ba6198c2ea86650c52102c2268d4d1afe36b41688c371ac6333c1de4d7f8cca35fc2168423176935fe3318665178a108463c4ccf84de09b46e58d1f199d35de01c821c986f097c6d68d6304c209bc1368c369ae31bc412b417d829e05f26b5c06d04a935868c684cc9aa310b463c4baf95ae212c56946298c521994330810b29d234425c9cc2901da2ae2314cbaf0c5236e239cc7290e9d18a65d787390cca2e4c211842d08522ed43148bb29727198c3328bc50cc2198c0798c988e732ebc33186650e7218a45c94cd58856307261cc52d21c930de66a8d70986b30d461b884f187130d6425884918693536331865f197918a63148627237d352e6188849185d32f6616884b18612ebe6d48baf058232f26a4c045013532f625086650cc6113c226834329d217542e983bb04be3584137826d197a347c6a64d3380ce096266ac25704aa1bac0338cd49a43019c12a4d1f80ce347637582589a2b37244178dc09a1f043c02c80809a17273441c495b81de03ac5cf47318e621ccc4ad88309a13476c5e84d05a9d23522250d4e909423522680cbc510962f0267dc42517d133b6215841f17691ce6331866518422eb42128c3089431284a76821f0cc6197c2a8cbe910962f92250cced05861ce41ad82b309425364461886f10f200e4330865f0cca0b6467d80a703f6344402c810f010a035c24d84ed0af60ca42a88d4a99f70acc330865f1b1a34540528059021e035c04284ed09f6126c2bd8d8699db0b0c39c835b05661284a6c88bb22d24604330866505b233b467d8d6b02160b941888ce91b2133ee15986610cca029c08582e506220a6c396872f1bb533b633086650612042a674c05d29e1336e20e8c788e730d6c250840b0e72336c16194e91a7d336e15994d9117645a433186650e5a029c14d829d05ca113466d842108462f1266dc2e5199e32e468f920105e235c46e6827b00ce335e378825899731984332810a8e730b64a748d50867b0f841cb833c8b870e7412044a186b65374250840b0e720b5c65c82b30cc219941618cd705b233a445d8d0922d21cb42e18ce319b63414031829b0146041a671c2ed01520a6a2e1c2b30ba2174c33185d50cca170c67147398942102ca6e82b306b617442e986630baa19942e18033042a22ec8b48d01058633a439c8ce399f6342c226913f061a336a39ccd0109420b6468482c319d25374159873905da341466d473986b600cc10a88bb22d201dc32f85d50cca170c39c8ced06ee06bc0fc8ce29a0b198433282e50215340616b84a099f301741224cf389561c02672d1db042d128625082c519f12f4603082f729e1128619284a11b722ebe331866517a2113a250c6290c4e1064250840508060a841a18663175e3394679842d18d133ce6728665176533963318665184710a42138bc4975f198c3328b93983a2eb42158c30894353741ad8b93058a335c45d918109422ebc17282ff0606339466d8061047d2ebe3318baf18f2308c5d7842d1841308e5d7866517692ebe3318665175e308c66fc4231759308e3318baf0cca2f125d7c4250b33108461844a18cc619942508cdf0b322ebc20e8c2299bf0b1417f8ce5073a33ca5c9d4dd05660d6c330866517260c9466b88bb22d235fc89f8d1c99af08041598219042a085c019803d0d6a1afc35d8d0519ae0b6c6808cb919be34846874cd799ae34cc6ef8dd31a43168ca614b93a9ba0d6c6e18d7f05663484074920105da2e4c1858d7705b633926bbd4f30e5a35da5c9c32917253486330866529ea1e2c6908311021534166ec82db1a0953d615987490e5a53d4172830b062253caa7ac6610cca34760858d1ca9e734740549201053635dc46c86bb228e085a5c9cb93154953c636f824297a32f4422654dda9ba53b632f866529d953be0568106a9db07ec69d54eb816e43aa0e5c1b50c82072aa6ed4dd29d3197c33281fa97a318a43138bd0a9cf205c409870923d13ffe3e58ffea7c717849f154e58eda1d1a5e8c343080d2e4e3308665172603b45e84ab1956a212c55854e38e0253864b288d0a9bf018c08345518cc2197c5588aad0aa22aaa685c5d10ba6) (ReplayFast.packedGroup 6 0x4d8a9a4d1ab269200aab30c173029e06aa2cbc1410b2d597e00a802702b9597690485ad0bea45c2a9ed53d1081596e366918cacb3596458183cf162d59661e883d317a5595e5f2884d17d1595615b8fa4aca700cc35d821aaca304b4b27c05102c9593635d8216aa0b014ca82564b8b8a1512b24c96711a1591e2d39319241155560a79554ac8b22f410d5643841e082c1df5641841e08341ff563f8e422d5ab1ec4890a9e12bab1dc43b21e158e61528322ac6f1b343659206a54305bc213929504724a82b1ac04b02bd58ce420883f0eee111a9c1c4db270558c60b781deac5f156c640562d99920f92b15c063005558a6066846121c1589e178829eac4b00cc10d5555838a55529cdd39b0a3d588e32580d3039d44b689681daa2af035c8ab874eac430fd47e744778f9a11dc2d6561f8d6a0872b0ec0cb039d586e0368104ab7f1184adf93a0ac33517406f5121a2421dd42b8861f0c42150c2eb883ea743153c9d0424984921fcc22083bcac2f136c9b38500ac2b23ac10356138b9618dab08c5ff0ce557463bb95d0a353169c8d49208abb3117caec53c381da136c9e181ceac1f22b44a2560d819a4da495e4c37885630daadfd5bf2c09582e2309604ac1322344a9560798ba0f245ee55ed89b657b2b02c5e50c86164aafbd5f70c6d30ce3ba87771865521604a9484ac071fd424855f981da136cafc544d8c06025410f93932a720e4c9c5944cac0347d40d755ff8d9a11f29c6c179271957f62b89302abf71de42a355f983ba4d54af655f7904e449420284eb8e8a13aaafac55321f957ce8888636abe316dc4ab55efa16a13f476255ed8aa614c29e8c55d09b64f42af5c5cd107d57a6162905ca7db10ec9f651ed8be647b2af3c5fb091e15b426751cb88b6472aaf2c55d0241578e1e883cb18755786442811eabbf121c9de55dd910a0472aedc45f2a0d57660999506abaf17cca2e860aa84b15b424785fb284a5592aeac6cd0d861332ae9c75d0a8557463f98441108d50be3f98441284144b6896811ca2431dd42b8942f224219c2ae5c65d2b95573e6439337193157363f9883eab97136c07685532ac6075c2da95c992ae22c2ae3c81d103e31e2ae2c4db1411570e4bb805d118d57061c986cb2a7153d620394f5080956fe4a18950ab7b136c94589110b6a4bf2addcc75084a328a9e0c68d278156e6809907706c63d62adbc8bf04b556d634d86a50fee556aad9c2812b2956c60bc83bcab5f018c0824a89961201f4544538f80aa4e3a3c4c789107d2576496895ca51f4a3c08f55ad80a208caac3c0512b0d52eea5d838aab5702b4082482d8d1e1a4441655a9825a0d5aad3c68d0fed569612a825700e222fa305c5f323da4c64a834507817a0ac2281c5030c16141a985c4bf2615568e36a8514ab43171c2e483b8ab3f1a3c34f87d0ab3b03b4298559ba51e0462accc063012d564eac98fcaab2f1a3c34f87ceab2b1b4c16994dcab273cfc0c68e0c849f093c1de5585858a5612ac8c6d1009e4632ac7c16b156d56363f98844ab171e94ab753c98cba4f22ac4c76101de22daac3c6cf0469561605880e0ab07154c9ab55818da608caabfd12b182555f636587ceaaf7198424791b2a8fb1b44266445588aa51f26edc4211bb555e63e98f608a4f171c293535380ee4d4aabbc74d019e1412aa2c56f2a8955d636688d6aae709ecab8c067013555be36987d0a24b198c4139125080955b61048388aad70a341f25569a3ea06aaab3c00f00220412ab2c5fb0ada452aab1c4db01da075c9aa8530a5f310cc97c55618e1a1c5c909555f8f6e1ed4625555da16241bc1f09082aab7116c2c385dcaab30c2c1838846aaaf0c0417f83bcaaab0d24098c1730261554e2e085cf03594e8e2e393a2aaa305dc03a554f841e082c1dd554d8b9a16241ab83baaa5f05e4a9781b08927124c03a554b89aa133caa4c6c72319551e0318043013528262bf864312ad0d165038a090055022e1a284ac81130224000808aaa8b1de49d653c983764f2250bc39307121e941ac4a15942a285c01554cd8872514286fc43921bd52be3f987ed06a950ce0c0843f03dd50163219432a7570aeca66480987922022874c7bd21d14af632592bca66b05b4a02529d8be24a7266ac42d19a9491e02294aea02f0d8480b463b8c76491a7b8c36d1ee1304e0b78c1289bb17c499a448d8c824eaa093c583024d115e22b84dc88ab115424655358cc654d2a82c6d12a094fee13d93faa94b1bc4a524b758ca22dd2710c7411c41039605880e4a4c7011c93155438bfa4a929bbc18126ed468e2f391a29357198c4d54219840208624d0c2c713410f5616383d492fb00ec4be497b862e25ea936c5e10c7649b2a83c5f32a0d26d61c389b4aa830d2c907553fa23a4c0c2bc915aa8c715242a3849728c554f63f887ed242646f442151b38b0a46caa9dc5b7122114fe31b80b90a7d49363f9924ca307136c8c1553987260e243d287ceaa6f213c53455358b0e116c30287e70bb954ce84d8eb109fa4252a98d09b219e0dac812552f8b8e0eeaa96c5f30c9e481aa95c7e729ad54a622c86a50d2617e42d3920702b21f427a4cf431ec20d747a45527802e1a4ca92c2810461548ea279108a97b52f483543f787ee18daa90c6630b0e116ca89c7f32a25547e22e845b27b5507622c845b2839))) (q (ReplayFast.packedGroup 6 0x19744a08945125a22e4b65528da33e1aaa46ac1f30bfe5c04b62453983e617fc0c0865f0fe6110c9bb92bb2d8a235431786730bba14e494651778fd645dabb2c07304b15d8e2fe8926aec338ac4119394ae035c040f5419582da0f2c0ca522da45a211abafc5cf0b8206ba877c56b21de4d0ca63975d8eaa1aaab23d1f52c8d5d6e32791f50c151b0e3618810aeb307fc0f5496188a625828d3d1a712fd53de3f3884495b70c543759184955f161c2c4862b0c5a53da544ca89155e01fc03c8ada95132a2459d57578d8e120abaac4f7094a119aba9c5ff0cf1461e2c891c9230e1efaba8cee31f060bb47bd574f9f9e0f847d2574d82f2180cb01429d8e5a0a728a4d14904395d2e11c8ee4ae9354dc5325725898a5c92ba3cc2d109e30ba684cd0904354c7e98f844eae8b0064008809aae875d0c7a3902906ce4032ba1d7431ea60d947b7574386de0d8c84357418a5a2b8a577c84f10922bbab9fc0190022025a2e9c5d30b9a1d1c30f84e1268d5cf60928148ae771e7c19f57398d7e0dbc01e821aae6f02a489f80f911022372b9ac6b504355cce1cc9702ae63098410d572f8486001c14d572da90251fc267572b83025b3cb94c63503e15c9e3ba923f18215c963638724a47317bc91c57238c06472c015808f099d5c8631e855f25e15c7e0319458ae3b03b493c95dc9cab39542ce571b828639548d1566da51644ac0da966cae33192c8f6952d0266117cb0b81c8a76f06b49db81a8acff0524b3f846a80bf017c04357178046005407057158da24dfab89c37f21ad5c46362880b0fa15c3e272854aae1b006c0108108ae1713f49d557098eba22dab83c0b70561529ea53811cae0b10f40e1935921e2176ca7d81f0ae0746044758cf90d0a0cfa7e1cfc31f460f847da5701836206b4031804502555bfe02386c904655bf605b82a8adf7162c2c28164adf30c248c255698bf2055cab456f78f4a0d4ab7ac1bb02de10740ef4cef8c9203346779428ab5b0e1cad656f380b200bc087808499e71abc36e8cf2ade31acc4bb96ef88ce245c46456ed92a65bae45681c8add3018c04c95f780220422a3cc43d0386209c33195f68a7f14fc916504180fa1574115417fa8f241040bf81f08b5317e42d456e78e860abab72d08720520d7484f56e3a4ea07d2a46c645291951ce2fc865328e6482ab70c5430a8e125c08256df8fae545c3e856dd814a035a7a2cf4506ce406ab6dcf8f1e5616447c253d3917e4f4ab6cc74305555b5e09f9126a507136c2a980ef0a664ac494156d58b0a16243eb56d383e605d498f96c4ada3157c9cb8c12ad9f1fcc42356cda5361fcc1588743107d5b2e30981dead9307740ed85bb0b7a185430b8537247620e2b63c5592d5e474c306c96d0c195b160ba81f303dd2566413883e818b114c46488cf122e25644378467018a0212b61c02f0d5e13f4b60c4a908cd0a5e0548296a5c306e497056bf8fce4e7a3a2c74505594fc69f8838cad27019c13d8258ace71e3c41f548d8282449aa3bca3d0e3305e43f5954e8e1f1c643879212a86f212c64f54059096321a306c1dd03b616cc3065279a51644acb3951d3916a52344a185b10a6928ae076912b25165a4c20c88450eba28aa8e3c7c70bee474a404c5ed101107162f094368263071409847ab8fde1eaa2cec5e328090c4e1d5831307ea16748e382b0a4ef49e493b41978bde065a398c72d0e614f7e32393de9ea316147a854658aae51da297c54f0a5d05ee0bd9464a84705b4a1144b58bc612d29eec5e327b94c1e2f39306a267153c8995173840a45ca8fbd1f71089522e2f4856101da522ab5ec4e10e8d5aee39184d2ad730df4b5bc7a50fad4b6e2e292daad6b209c9ca48e9847223a445a56138eea584aa45c48929155ace3898814ad63530c02484830da22052b57c5592d255ab63ac85750a455aae0a1863aa2fb156407685e9134612244b6948b251645f29d9c43b27652fb63bb9394955f2abc03d8becad530f9c1de56a78d961f5ab52cab300f62fc2b51c58b0b120d52b50c84b194927261e389c8ad3301e4b4c569f8bee482ab4ec71d09a15a6e03f921aad330f1c0cc5697803e009422d81050a895a563898810ad274a2c89580ed262b07740ed85bb2629584e33084df0ad6584c3ec55e3abc62c5c1e28b22ad231bb43fb568f82d206bab44c7152d11513e301944f035d5a362e483bead17108462d56898e161aaab43c74d0a09141e3ac85230a42138428382e3065245ba9f9c58727e55a163ba93fcad071d6429153f1a7e20e22098c34d0261479e8f3809aaadb083cab6568189be151ab3fc893123559f62ac8c60acf7137c2b58522acf301dc0d754c58e4213329fec4df27f94ffe2c2866109be15aca6394c4a4b3198492c447988f2169a913c66109be15aca6390ef0eaa1d44913451389be4ffa285c5130a16150ab3bc70108ce59d648b8984ace703b4515ca2b0b7614d2607c1bb181d59c626f8567275959be03b8eb6a91722d4895894312da522c29855f38cc2531c91354c5a98a57ca913c6ab2222489a306c60d0cd159b626d8c0981da3022a46c8b52256250c4b6948ca7b7137c2b593daacd715d426a4c0f81d6303a82ac4df135540b6728902d04c64152b34c4412ab20ef2b33c4950bb9599621381b525e527364e681deacc7483c8de53638b8e) (q (ReplayFast.packedGroup 6 0x634574981b16823eca574d38f1f523ebc5a286b907065e14564825f04ee2e2a573c6dd073212a45a14a87971e2e223eac2b30faa1e5436789d1271e01dc5738a871fa23f9c7f185151e7206a47e2818d10022ba2573c2b30f2a2b945738a9e95cb1b3c5724a8785661f543ca86cf13a22a1c028981d0a2a561c1188fdb1faa0dec12f82770d7a12a47db8fc11f2e0e6436e8b4399f22bdea708702950f2a1c7a08f330ffe2a7a574cb43019e2a32543c077302a06a47e68a81831a2a1c06780d315012a1e54380cb15ed1f564e8938f00ee608c3ea8ae9070206a45a282b91fe6564c7f28f3f1683164456880cf16812d1603b81a91f5e3cbc7d98fa31f52063427e859116812ba64e887d505665e145a286ad0daa2e345744b8f819e2b425c6c2b32f0a00bc028981d045a097c13b8b8b05723fbc7f28a9d1f3a1b7402e8703130a262448b886f08ce033c0424b8b9f5e3eb47d48f912d8612a436e977a95d301dc0d48ae8968b0accbc2982300ee145411a81a900aa2ba657482b91e5e3ecc7d68fa3031a20041b68b2095d306a49cc8ff32b263f9479f859116891f56c118077056626d43ea838330225e1402a81a917162ba415c95931f963cfc7de835f16412ba603b81a91f5e3cbc7d18fa91f42063427e835f1635274615989d1152a2a7c574982307065e145c5cb8b05723eb44028fa297173fbc4028fca95d31b4c1598ae915cb0e0c5724ae98f2a2b9e7ea88051f812a5636982b30f9617dc11a822f2f0a003c008947b0c42188c20b98230eb60c9c3cb8927102e176c2eb87eb268626940848407263e2a54ba78fb695cb567c3ad49d185665f8c4e8982315ca2a7e54f80cb019e2e32572c5f715ca16ac8a6805526c92b9636780512a1a08c24e8d7e317162b944e88a9e953b3fbc2548fe493a3034c10482b30bee568c32789d1153a5e444934ae585662b9c2fb95a30c9e2b9442592a515d12e2e15980cb019e329cad1864f17162e3442592a5171d568eb2e95a3240d329e2fa85f90bee2d0c03d8ca6afc760748f697e30196033c4278b8ab03b0acc028981d3042608c367823105063f047ea88011fb5608628a86c90d9e4e62c0ec2b3057260847d985150d926072bf1d65d0c425f8a9cccff327323fbac11cfd730430ae47d257e3a3da1fe41598aef303e1b247188283229a5f8c392581fb03e3f344028ff0b03f1ffc3fe8fc8b03b3e8c4008fac953f2b9c0698a9eb0371b3c1c18ac90eb6097c34f959f0fae1fe438f858d1f5a1acc2548469303359d438258178d3e1d6ac0ac59115a2032c0678b88b0270acc0715811870626bac07c0fb2209603624791b12af64d0c2399216b01705648f658098612586ac03c5fb0ada501c9d65315927e22c498a44b18d8211a42588218b00b4ddc31a885ab00707fc0fd81752681600603d855702315ffe067874d0a055ff624485570a695fee26d9576a5131f9c94457f990963142bfbc439259d5fd60a092beafe71f9c9ac57f18c9e17cc3e5952d2f824bda2cbc6470b2d5fbe3e59208a87f04fc962d2c5039147dea1f91f696b70334b36888516b55fb63e5969eafd710e49a057e980860264bf3c01901bd5f9639197bcafc717d42d557e18aae4ccabefc76110715f7632580cd2be95f6e3f3935eafb303bc08f57d7893611842ae8e83274e3f82a18c5ed0f6a50c2048c091035d5f5607597d0afa71f2c2d457d1885a076abe7c07722714f0e0da80cd0aa64f0abe6d66d11455f2e607899928515f26607855f272d5f1e0658120af8b03a408b4cc999925d9abe1c4db2792252abe0c6c7101d5efe0b991b8af7b180426a48d582ea2352ad6c6d32b595cbe107820b07695b0635996c08017070c413843d0809001e005800707320cfc342824492ff1b7c39782eb2e5d1a0e8c0916922621a0c4bf57bba0da41341748f169ffb5eec7fe826b20595eee1088271205944ee89d824295e3194c236851c95db5d843cd48ff86c223fa550caf110962bb254eca9d10962a82bdcc0cf152d184645a89431166197424480f30c2214dabdbc7eb0c0a4bac40986c52d6d5ed604a9108af6754d453857b186ba423abd7c01d00460422bd6c20f041a1022bd5c58906ad5ea605c8108af4f1a7c1ac57a58c9255dabd1c91f10e2020abd0c4a922a9544e3319512af3f05dc8f2555faabe32743de8c4eac4b1afcb12579d98422eb420e8c1cacdf04ccb37579b8eea4e528bcc43522f15e663f588ec8c134cd409f8897113225546f786130c120732bcbd2bd23fe4faa974c8ad125d479e9748179237201143f585ff0cbe446c9cf894d0c3a479abcad29b2db2525441f579393324a8abc8c78f2ec15e3e0098358af1b3e5c1338e04af072014bc1578b84da099c7fc5789a09609848104a2d9eb228b484f5787af0e0d841b5900caf0f404c1b29076af0b0a0c90e57838ffe432a25ac55d08c212d2bc0c76b27594a8e32392a2aeff07ccba951bf83ce46fa47fc3d911fe5ceabbec0310d6212a42c884692ef759d438151db806633e48ed90d4aef30b44931577787de0d5abbac6bb057629e2bb9c4890be24884497880510ce48e2bb8c7eb07715dbe8d292e9008a0592bb6c68d0dd61f5c40a576b84fa34729e7c489279d5da60b281aeaad706e4ab55767903e55aa4a3c81f128d5c0645888b512ae250c2da8536ad97) (ReplayFast.packedGroup 6 0x3742718019004600944d48fad050e5d14b9f84c50996132425e8b89033e1774373851d23be188446197311f2218a412c934b0616174cb4449a98e921cdc42e82b7075a3cbc1c28ae706ee3e843cf82bb1cee159c6ff8043056603741ad8211153a1aec1378801043622ec462918111d6259461f8f9104f61c1424d9744875b21741ad8211153a0adc2b38dff057639dc35d87490e6e0acc0998b1f117623148c089651b9a1efc13783ad093626a438043ad80863ce41d68f8b81323b9e00c80dc875b09ec7c886dd0086037405780ad1dce018497a8243072a0e641ce82e51f423e9c1f383ad03d2111a79cc0431bbf5d1406e4dcd8d760adc15d8e770ace37fc1088a9d10ba0d6c58f88c323be010c1438b890136551c0338ee71f220984684878f1f612e2615b85671bfe1aec1088749093613142648b891f5613dc2334d4f80860acc04f973f093613140708b89194f13b42334b1f8086086cb98825f04de3e447d6862900ce4fec0bc809b099606b24d4c6d90dba1b6c7c88fb100ce09ec185825890bb1d2439b86738566105a2b3c2b7057639dc35d874904220acc03b80330ce62e2454e826d10ba159c797804b13523eacbaa91df1186038c06e821b0042138c1b581650a3a16847d949a98096038c06e84ed0a2200840b2815d0b1a17e423581b1240e477c0bc88c32992086c1ae8fa090bb084454e826d0e9219cc5c48033056e0aec73b86bb06b6594c46191df2eaa3eac42e96c10f323eb242ec2b30b3519ce3a482b7194e19cc42e89a9031a3e8a58dc1251bbd217615987490e6e0adc15d8e77194e19cc027803300ee1aec1088dcd043622ec460885d153a2c6c7d983851a9d2c6e475818716360ddc7d08b1f0b1a057c703c02101b92c7e3cf91669637061c0b0815d0b1a048c0968fa10f3e4624b9d4673856e0aec73b804f006601dc35d874905662c6c79786731b9a086c461886f163e02026e6c35b1a9e2b9c1b58fa29a9f013c2d1950502ca05840b9910896370adc15d8e770d762c6c1ad85669637013c01982b31636086a653c26d1f452c6e461886f163e0204339c04f01c64ed42878ee702263eaa2b3c211153a09b41b49653118621bc8ef813300ee06a40c6803d056e0aec73b87490566159c5738673152a013c58d8087163f01649da8ee696370adc15d8e770e920acc01e8369031a09b4b2988c323be2b9c3398a95009e2c04437813309362c6c2878fab09563eb413e97571f2247b402e8b1f0ac2020258dc74d163519ce8c8859b89da038a2b3ca9d031a0da4136813300ee06a45809653118621bc8ef803d056e0aec73b86bb0e92159c7d686c504fa3e4402e80870102166c5c497550f323eaa2cdc49b2e2a013c24185170a1e166c3398fab0ac22c7a2b3c13300ee06a4580803d05661be41448567093612a42558a951f56143cb8a456780ee021c58c805700b23b9c9da830928b2038c027856709a12e2654a8f84953b3dfc15b8fa290c30acc56489b50da626bc606825f005a01540238b8910c25e1413b8ca71f5e3cfc7f28a9d1fde564c7ce8205014e114c36e805d010e21a48c0885119f204941ca89a51f79329e15c8f2f1f523eb47d18f9109525b0c0c6805d171f247c43880869713097c1598e6b1d0e3a046f0978504ee1ae47428e751cf612a436e805d031a021c5a1c87112ca1c02574d8231cf92b9e7d982b71fe52b9669e82b71a9d2a567f282b71f5126a6a498f2e8f7f3eb415b8fee8e6f59547eb412b8dba44ea01bc0370566274420b80370e6e0ad415d8faf00720d6c3ca8fad0d6a3e8c3c5826f100a37347d8403782560acc01b982310c2011c6ec828124c61f54c08914d06b60e041ba86ad0f7e0ae47d98fa912fb3cbc7d08fa30b2200ec429897c8f7f3f947f98f3f1f7a3f2c9cc803b0f7d218670682b91bfd00de09582b30d9e1f547028e03006e0a0c43082b30d9e1f540958e0515ca2a545c448619c06382c4028ae6806f0acc28a8df1006e45341178e0706b60e0c1ba8e111c021af43ff87bf8b221e7c09288530f7e11ac4d480d310c2052a3eac0472a491cde09589d11bf63dec15c8f8b0e6e1e547c4473785723e2c39b87971f0d1cde37c82b305723e2c7bf88050e6e2b3427c8f850092596c56a916310211cde065859f819e2de2095c2b30faa2ba415c82b51f161e547c487971f0e3dfc25581151a7634dc017880504e61c144c28989122e21bc04280892de6015c02e818d1dc63de4795820b16863e1422c86cd00a655d43ad812b0b3e1cda5a1c02f09f25b02574c07715d23cbc5a18fa295d31f547bd82bb1f5e01dc57491af1f521e543cb8fad09a23eac2548b8d89f2045456c4ae99f661f547bd82bb1f5e3e8c3ff879515cf204454f49d19f4a0ad47c047d5856627449c787d50ff22ba4c118fd10d9e2e3402889b52b0e08c47ed837b04be09dc14186bd1f6e3f047cb8ae71fa92e3657480771e6a3f045a1c1a915012ba657487d513a24e3c1598b4116864fe45c4c6cf07061d6c34f87d696870ae43fc938f005e01dc1598fe516860e0cbc28ac92b263fbc54e825f04ee1acc7ce86dd00ba2d163819445010d2d0e15c8f3f271e3f94c0a8ff296830acc5a04ae993a24e3c1598fa515d22d064da851507021ab43678b8c95d33e8c7d289d1271e3ea43ea87f9005e01dc1598f2f0352))))) (q (q (q (ReplayFast.packedGroup 6 0x84c1598e7301c6084c15985a90df2016c1d682b91ce6017c7bc8d3b1a6e1ae422f84ed0ac60b94183830b1f063e342c7846708ca00b401a803f0b1a37ec795806727f6026c0cf860301ba56dc010816506ee49742ba84cc8b1f1cb426bc4d71229158e159805b0655135e4b189b6824f02b403683090212536c3cd856b01c5017e1d682b90e5a081410986dd00be135c6fd826b0c1e2174898828f05d6049a26bc213075a3dfc15c8e7300861b7415982690c1e44c422ad3b51dc5017e36e8213075a0ae473985a90d720acc016803f1e56038c06e93b509da00847718a9d04d2115202dc5a90d720eb415c82130566097c02d802d006a00fc3f086dd00be39cc7958a9d01c603749da84ed00423b8c22ad1311192234448b896508ca1c0c2c6880102ca0ce61c28f8e80bf1f8436e825f0d720ae415982813022380c19c8e112262200457b405b80b61b742d483ad0572084c15987e100be09dc7ca8e75009a60442b38f9e80bf084c1d682b90b52016c02f86dd0fc20164054825f0d7208141598e73153a11542cd846688ab114c48a891f10a221c40918087030e0634795804b02ba0e142b38f8e80bf1b6c36e825f0d721f8402f8e731dc63de47c6806d06125164294853b1f0e13dcbaa91df22a626244a48705109e158a02fc6dd056609dc73a81371dc9016e4d4845504be16a435c83ad05720acc02d8277152a39d47728703009a02b44c280e1122e329a02dc213135211543f0825f0d720eb415c872d040a39cc7718f7900da0c2454e945900b6119c8ef8989100a1c0a02dc5291ce63b8c0568d351a721ae422982b309da13dc26b8f870e023cac29d8983130a26240c68f8d12c61a2c48b886f0112017c3b18469010e04743ef858f00b6255444249a984be183c35c83ad0572084c15991311352261448b846709da2b9413b80e31ce52b960718e749353097c4d44a9584ee3e5473a8801009a60447cf47e18fc237f413b8dfa8fc309ec1408f788c1f1ae4a71445584be115442e83ad0572084c1598339050239cc771853380864ed222ac25f0d720eb415c872d040a084c159828f05d20bac09383390e02261448b846709da0a047398ee300864de219cc2b31bf637846f58137809a4ed2093c6b908a601744d48983130a26248c0868b10a2245c4378cf90b025d54b608469010e02140b683390fc213cc2f38137023a2214445928b024e14cc30784550b7d26a635c87008b531ae41d682130e920acc7c08ae9009a16a412f8281050609dc7e08e051faa3e5c01a84a900ba1b7442e82e91dd602b407084ed2d8224548ef891f230226244388cf90e060f2c043485d8dba12a435c94e312ed16a63a482131f0216a457446fd807e1ae435b918723be1a144c486fc8ba709a45fe45a9ab2a20bc7ed456790021ae401a827330321d3423343ad9f4616a47d486b9075a126c1098f7b0e920acc2b3885d1f663e942e9822d045e014402386c91e5e37fca918fad06da09cc0c68b0090bb0acc43086d30ba608c40268ae88acf3e9412f85a91f521ae41d6849b04263dec3a482b30ba62184bc2977904ee3ecc7d68dff1f22200436e8b8b0e065df473b89851e5e01342b346b7807e47222e9c5d3070200fc79745a984263dec15986d50b521f546ff45a99f46084c7bd805505661b5411a835b229a097c1d6849b0b523ecc4da837d1e5e3e84018818d024a09dc7c8805d152916a61098f7b056645342d482771f2116a635b82131ef60acc8a6825f075a126c02e85a91e5e00c40c6808710e225941418fad100247423dfc1252e6516a635b82131ef60acc8a6825f00aa1b5411a83ad09360dec7d0839905063eb440086dd15ee4bd21d6c2131ef61d2415983ad1bfe1efc12f828304ee3eb47c88fa310ba3ea436a85a90a2a3e922d4c05505661b5411a8ae51f66200424191710ca616a4797969f031a2cfc2558fab0a1e2ba41ba8fa1024a26a2572c35b00aa1b54241858d2a0a0df47978fa100620634092973d2e66224242ec2131ef61efc1418fad04ee3e4436e83ad0d5e097c3a4885d1f492a56043973310d121766ff84a9006a117c7d182b30ba621847d9885d100201445a087031cee26142b3c9170acd174e1c083831e5e3ecc2e991c88f7f0eb46ff82131ef61d24159914d1f521ae401a87bf1f5a1b24bc294e504622ba473b8051070613f47978fb30ba646423dfc2131ef60acc3df8051045a0e047d247bf875a37fc1098f7b056645347d484a9006a1ae43a48f2f0f7e2ba473b96c30ba62b2442e8fb292fb017436e826b048921767978dff1f4606a40c6836d1631174e1c18fb30b22174a3dfd14d1f521ae40269595045a3ecc2c891c91f4a174e1ba8fa110a63e8a2b3c035095211a4b60858d09da059401084d6875b084c7bd82b31bb23eb435780470e92498c3ea82810da61b547d98fa91bbe2ba473b8375070225f2109c2b7057639dc2b38dff008634fc3a48ae50e6e08441598a9d10ba0d6c1d68005008200f41098a951e5e0e141bb80e301ba2b9c7d0801900421e7c2e987bf10022c7c24d85a509861c140af8983030e067c04a918111d623fc61f83952b6e3e4258fc0192e8a026413d81871f2226a61cc88fe8ba70a1c2629744875b21741ad8211153a0adc15d8e770ace37fc0218d3f0d761d24572873705660eb4797838501c6) (q (ReplayFast.packedGroup 6 0x6340188086824f143c071405f8dba017a059c6db0e02260c8c082eb12ed017e38094e12261016e36f852d01f21d9c4b38882807f00fc02d821300be2a747c480b31e5606340b98f7922a23b8c0938059006a1ae4252975502265e8a0b9cf2b031a00d435c805d04ce1e647c384a5171e5d52093c7991f0d02ce02d821300be3e241d6803f05660ae4739804b276a3b8c70380e301ba02cc3cc8059006a1ae422f87491f0e147425281132eaa194c48f815f10e2061c041405f807e00d403b805b0b521ae41d682b90566049c7428fc9009a60447f8805f0a2a0e0434882dd04be09dc7cd81731f760d841cc841502c248440ae858d09da048c2359703122910567cd8fc91f760e647f8836100ee117ca91952f187a12947f480e301ba1444010824702c905ce09690d72b5205741f393632b61017e159804d30223fc47e4803500ee117c79e81a9031a0db42c8805f1f760dd4c0f856280bf164435c805e824f00fc01a85a90d720eb415c82b30d9214540938e7b1cd65e140c6835b07060dd47458e790b22017a093c2b32a35017e092874d2cfd00fe02d85a9075a0ae4159803f00be3784a8d8e0a80bf0acc6ec80471d0a3f24c0897791fe20e041ba8f3d00be3eea01fc2b304260eb415c8e731bf6010c9da821300b63e2415983ad0e5a1ae42d482b91ce6049c2648f8709ee126c1438043153a34d469c845f08a6081477180a9082a05a40328097030e067c0bc81731e5618a401f8f7908ce01841748915123645a44288893053e04941ef8f7d06a20de41ac835b1f1e5b6c3ce814d230e2584a1487fb10061b8c974441580b6084c7c482b3075a1cb435c85a9057239cc09384cb1a6e12f469d85dd0dce3b8c2648f87050e010c3a4878f1f1a14b417884151e564e8c47c803f1ef2353c36f891512c61d9a20ac74901c6037401080b315e205941c2882f1f1d049e1438f3880b716a435c845f08a60eb415c872d04260acc02d849b0952128c093820508aa39cc6fd8f870096038c06e93b50a22006401080a32e8a3b8c04c825f0fc20ba403081a50dba090c464914112be0a7c1ef84a7070a1052253cf8f240e1e7c0b283771ef911561c089b500a25de46f08e0901c60374288802102ca0574123c5f9240d049e02d84a9093616a41d682b90426049c7958df11e6639ac14080472ef256cc04f809b276e0dd47a093a300ce05dc3028f3110023cb41dd826907322f62093c05b0952126c2d4845f08a60eb415c8213056600fc0938e731bf62a740218247094e3df41bc8f8f2db6163c4008455013e026c9db80670c0a174c7bc4455857239cc6fd80430566097c3f084550dba1ae48b044a7856604946fd8043040a03749da80a32e8a3b8c12f87e100c21b7442f88cf22611276475918104be1f8436e839904820a34103424784260eb415c81271ce6016c2548dfb00862a7401f849b0df21ae422f82b3048e129c24e835f1efa1e942b387d301c616346fd84ed28e611ac04f8099122a097c3f0806323021b748988ee2893b0acc15c8e73095237ec24d86f9093a16343e985678086037400c80992746535a253c8051539127673984a91bf6010c251849d094e126c2cd8567013e18149db459b894612a422f8c571586541c0908c59111625cc31f89a28acf39cc22f82b30b36159ca8b459b8fc21b7412f8e731bf634d469c86f90d720acc5688121111a166ca6b93390dfe13b44c2891708d5166e3ed93a30fd624bc58e816d1881091e73986f91f1e5b6c2cd412780b612a42d4845f075a0ae43a482b3024e21841238591048e1be4bbc8de11c06166e400836d0b1e204462b458f8b5a159e32980e28ac72c8444a8b1c848f5de4708412780b612a424d85a9075a0ae41598383024e38441238e8a824f016c254849b075a0ae415981271c0639ec123c281008e377a093c5910b520dd401f805b0952126c35c83ad0572049c73c88530e9a11aa093c8010b22013402f8e010502026c04f93b700ce05dc8dc85f90ba63e4a02fc591007e1ae415988530b3611aa02dc05b0b520eb439682050566017c23282e50ac6013416e959504620d6c1c083750d1a049c299858f015223e43b186dd00c2159c7df8fcd073209a430782468acf1ae42298567007e1adc37e8915100221440928fb48acf3cc4799879f1002159a47cc06727f6096c04d885d82f223e22b3c6dd04d24cc2093c05f0b52016c2b182dd07020d6caca81271c06159c708412780be16a402d856305ba0e041ad959508ca0b9409387df0ec5049e02d805f0ac656542d482dd06b60e041ba885d08ca0c1c09389491fbe3efc1cb8fcc9293016c02f85632b2a16a416e835b07020dd442e86b90ace1adc7e18fb5122a23ac58d485d9e82159c799412780b6017c2b195950b520b741ad838105661d2437c81270b1e01641d680a908ca0c2c183803506ea1ae4229820510ba3efc7e68ff5024a09cc36d93e890bb017c2d4805b0ac60b741ba838106b61ae42b386b71f863ed4b0a89148ac70eb42d4805b00be119417286b905721cb43a482b30ac6218411697791d1601446f08e6b0d6e24548c0896312ee39d4183830b1cfe26dc74447df84d621722b1c35b07020e0c7358e8b0ac639ea2b3c8010dfa159c6f847639f2a3cb42b18f9e8b1f3bc476e8ee90ac7200437e446585660caa02fc3ad0572) (ReplayFast.packedGroup 6 0x29064258a4099c30da47da4a0b909628324f4c63f0c9a282a452ca57114a276400b802513d228740ba81f313fa5ecc0dc882124223384529521193d228748e4c1f3242127a632f9515147e03b4b7a88b5128622c40dd881f236e294c26d85530c924722452c8a50bfa28744f3907d125e27f451f8a5f13b2179c0b681410372116444f910f114e1eb444d8e0b03265a6452780772532289a452ca57114a27a292dc54f24b5229632c81bb09b6279c92e88b1114a4b346ed8a71083228c43f39420a4bb207c5048a77925e297a501c16b2b9527a652b91b713b206ec00b8029004a007c4f4816b156e24bc50188b114ee19340a09414a4b719242bf84610bc64f2490fc931129613fc90ac82f0b25484632891ac99c3196427684db0c964af406680df1146338448851ff82ea54d28e8c5792839252622c8017005217dc3298949240d472632c89570b6a56728dbc5fd244546260779800a30f443c3d69542925f116400b80292a0e24bca965167836a480c94f51638f9654b28b0c5f70f9616aa89dc7cb1f1944262fc85a6a1c319940e193f2a1bf193ca94501b819639f27c6c5f91f193d267a18f4906be0d8c80d4285850a5bfa39bc7371f0141f63f586650302556a81ac5e3129d3fd631686270bb93fce2f492b29fe31ed46794fef9d223a8c15b8eba9fd3529c3344fe79cba20147324fe380f604fc1e892d499673f8cb508cb29fcb17c41e885a89fc7213c6514fdb85a22d027e5cebf100a3b6a7e3c0cf0c924f8ca4c896f0c2a24ccabb4fc58eae46da7e1c96711bd016e394805a9f7b01441c0822c9f770dacb124fb98d6212a435b4fb38da65ae218cc1e7063256ba7d8c2c10fa93bc632c84db12223bc27d7c5690ced3eb6056946b28b13eae3d095a70f9d3ea60b28fa7801e57da7d1c0632e8a04227d0c48908c2136cb1e92c30a61140649b8500979f1224a05963c962b06e42f78461019a05048704aff962a2bfc03d8bce962b01e403e8b149c2338344178e109f3f4aac94b4f9da8ca301a7cdc4d509a211c48e54f998206144a7c8c7eb1e793e360ac85aa9f0b1fccb3496929ef70564bf64f3d8bfa4e72797c7cb23d93cb6074926096b7154c5ad4ef192621412774c17521bd37fe03d85ed02d648544028dfe9dc7191c2f793112fe93a2e6f4932f1da53a263f184290a5d3a162ae8d349cff06043f593049cf751944968613156d39e63e58c5998b2204273bc1b52f9a496a69fc5fd247a15e438e91970c9e20442eb8d3e9ce715c498b4e6b8fd64e72705c5ef243d381e221958c9c0722a444594a29c0325544a5960a9bff03b42ab848902d64dec91c408b8c92022a6fdc1bb2b925bd24d7d47b135d377e32392669b9b1064a464d4f83ce042a69fc4cd2f7a1b449fa4d398bae1f949a24d37a3164f4a045c5e308c2153c244808a9a6b050403d859d2c12528a68fc0cd2f9533ce0da910e994f00a400b815d0c15316698191ed2a5a014c2bb930a891b0c0cb7e41d9836a12344cc81d898af1fac2ee41b38366102262ac27f1a3d31068228ff706ca40d261fcff706c640d261ec7a52e253036310874697173e6c1378f788c1b03b4a4596af0c192e263f48709102d2d061c18ac8963f08e4214876101de0bf258ed1ff032527260b689c896370f0c83e4af7aa3a0e2a573c04526b52b9605690d2958701fc71a4a9d8c7a5b4254ac641036a4e5c94a49a9a59647fc91a4961806a5b024afc7690e8d25262d3892f8f96057248dc5f7102d14d603d848901de155c08f92b10a691c3e3f386010e1e205a47cd78b1c3923be0eb896d112b16cc33448918fce53dc9b7884091071f9cbb094d690c31184899431d863a35c2429c05308fd200e38e94268ff717ac99a47e182da5a623edc65327fd0f8e32696d687470f8c1d1479f8ade4eb23cec1b5129d1dfe36287cf0d321c923b1c55f0efd12d632184b48dfb01e496a460f8aee4c0a2e9c4fb275516b632593c28b5306d40b592648b37171c911458f83ea2c422b3c6590aae01ecbb945638c424e52265c7612505129e02c84a9010a1276a228704875b0d84b9d42dd85d2018489880f51102233a109d6e1021500fe159821305ba3e0401f8416867b143c985433987be104a01fc213075a0ae416e8e73007e3e140278a9d1f0234ec69b872d05664ed407180dd0a2e028c86c841306b60f7c1f983ed1efa3e0cba88397053e2364477833d040e1e7c19c8f2a88ab1b741349160882b0c2c66b42dd807e0eb415c82b305ba1054740804d302220bc7f3441585ba0eb4109805505661b5411a8375229a097cc08851505721f541418277082a12740938de11cf63a147458e6b1cf2115473a449d9fd23f1c7dc8fed1c2e3cec7cc8455873220040c6812511fd1056159914d04ee0a0c36a87d500aa08d41ba835b04be604428a84151e7a3fc47dd8e0b1f923e6c0c68031024a1efc1cc889111fe1ed40a444158566453413b86d50faa015411a837506b6604428a8415105e3e7a20ac6af04be1b7420a8e031be238447008801093a315220ac6dd09560174679898313124604475886f12ee0914146841507323ccc58d8fcc882b3ed40b98f3085bb00fc3a482b315d23f447e086d5229a1f54606825f050609dc7028fd51f2e1b7402e81271fa612ac679898313124604437824507323edc1bd8f3502e7))) (q (ReplayFast.packedGroup 6 0x1e84b88490188ba24026f3c2d32a3513ae16f94aa817b02f42754745817a1d12688c653238d342ea8f81f699c307dc93b4c05ae5e3012006c4530019332632c95bc9757154cab14ab78c925a1a53ec1c7224929ee2e7954c94eb1cb48b94901ad2e07da47fc64f2bad001640086b111fe0f640029645120111ae020846a94e748ecbfe4a5793324af2228c45104ba01c48c54a4b8fd21baca6b491b8d1a1a643f4871112361f5a524c6412421291e0dd8c0f08423322520c1b52c3928e612883bc946705bc0ec47ab90521eaa514c18d010d288e36094490431105603384149443013c8ca851928be4f8218fc31f29b521de51088772ee9288601c84fb0222035a23cc65308f1287e117822d0d1e00441574a199fd613f47f04a158d76534a509c5532ff528361b18ce086370c6ca754a019ef23e4c1ae8f94849348a42ed920c83ef07dc3fc953703ee09244fe8a0114ca07542c789e71fe2297a500ca6514ae09244fe85ff13b216b49118a5293d317942bf8659091238024f1c557175527862ff81f493bf0f2c92a4249a59a09245328a1d13be2784413885a93bf07dc50e89df13d2278a4f6c017003e026401280df13ce294c4fe89d9228a293a4f5c5db26bd27a60b489e7147e27f41e5922f14be193c87088271e91278e50e8025003e278421e9161268127867a481f693bf287433281f70ff205d496689df13c217fc96895b493c3092453249df943a4b34124843d259e29924eec7dd02da25522d3d207070e169a4edd80328a1092642781f78492287452b89d903ee29a48db8a530b5a27f24a4c1b503b524be21587e31a164f5a124ca6903ee116400b8025003e46dc8e880df13b2294c52789fd019a09240f989e7125e026403d950b1bcd09264ec8a53019a1164588950b1d0107de53281f714d2092452b89d913be25244f089dd1492286431e884b13b527763ae8a5713ba1f9c9ac84192d8e28724eec75d14ae277492e49e19096278450c96b51445278631f89db2d6a29ec2d68a0a93b715645248a4b0fce28ac4b697211346278c523871d29ad2526076894913b628624efca6904924a04522460d81e61d8421691d32d9107de4ec8a690c1a07da4eec8ef1415183633392c303f618324edc84b253e288a306c60d25564b32306c01f004a4b0c0838a57002e00a434d89491a22545412e8ee513b6176c518860d142a08e49cf8a108c1b295c9668a311292007c01281070d3609747728a3f0ab2304c8e9875d12b218324edca572586252400f8025020e1a6c688951504ba3b9435095350f0a3bbc306884b146518362ac876105ea288c30692cb14e925260768a12868b04ccb3c41f794d20d140fb92cd2fb6212c4f641f794ae15644a489eb27c625b489580170052057c4ed92cd0cce009400f810713ba07dc07696af036a3b7420c8ab7028e05a40b789df22ee27821a2ca6914424b3450f8667068a07fc8ba434594ae25249668a1f068a5f6c52043458bd6156433389e90cd225c444d896f0e0e25b432c80170052009400f816d14520d14500857f09125f6c4aa87e3141928a62f587fb1452050451c97db109629f2514c16d2d32382c5398a290b2e1c7c9284a21a59629a250fc66714ae27a44a492cb0bd61564334896d2256005c014815f0cce07dc00f8099143e05ac55b917d036a280250fca1f13e2288403d8df0a59b092452252cb8aea50726f8c1411be14b0e8ff925ea56703ccbe852aba4be4a7e3f38184a5035f6c92fc84b14e1486e0b581b527dd23be32081b50ab203b48e9927911dd45869f68108a1bf19049334a1381de284a7a2c6032a25394626d8e4f8c96583253fc4db0a9e192cb1180d326d128ee146906a87a71d249b442498492295c22c80170d361a4c00f8a6914fe289c4ec8f4521be293c04d87250aae1bec03e92811ca2393c495891310ce25c41e98a651476268a1e9c4590aee542c588950703e604cc4f383d30321437e7a28a7f04925d2422c801708b6007c2fd85792efe025c2674f49909229c27a2ca1d04925d244ec8a5713fa35342d68a5294ff29fc4ec4f43aa0e26d4a964ca788865caa53fc24914ae116422d8a7f14ca353465385fb0af25312653c9fd14a603342a98017004a037c5348459003e293ca188a5f21be541ca968ca713ce02641c2807b1bc9353622c801708ba009432892230ae615dc2f9939b0a3a1d6406e4a7f849254da51dc64113f92296221885b03025ca2124ca571a9a27644528a7f0ab2279c31f92f112f2223451d8249146203bc08f807b1e86180452742499a9a27644528a7f0c7e28ec4f38a570ab24bc44b6912b049228fc6038c0314393d0e22c845b00ee01ecb5d8a4e8493092473f8169143a06ec55b4a3b93ce295c2ac92f112f222345138079243628fcbec942f1461229652b89d914fe22946a6884b147529fe4528a64947727b453f8559141a190497d925f12de28ec6f7889f14fb1164099814122c229f2787cf491e860d841b28f449e0b271c2de88389df33c1478783991df14a66a508484a52f0a1c38e809aa4bb212c5114d8daf0e5b92191c25b0645353652b88a51a9a276492e8a1d02ea3634bd9525d94ca1564302845908b610743068a4f0e3a50742ba84d314a627f403b8b5a9a9b18144528a57004a007c4ec8a3f2a2a41f450e810703f63532908d39727a9) (q (ReplayFast.packedGroup 6 0xf40008d692492362cb2988c310de063c67382071a26016404380810226361416b827d024e36242548d82840f01dc10585870b16172c2e0806d015a00ac0278d8322a2362426984a91631063e003826d2492362c2e0814d0b9e01dc0d78d25031a2c0415d818b865212120a6c0070b0a162c0c48ce7007205940b0804500a6061c65f8d8304da1b0410d88c310de343c689814d1b061b040038ce7007209b410d88c323be00046b48d8b2d8645446c4414d85b2105a003c35b06d20dac1ae8d251b2635e40038d8904de0624673858b2386052c6c1814d197d062602596fa829b49246c580071b1212a415d9160800f1b14b6a4001846e0004003835b06ba4c4453d8d7d07ce35e2003c00104c2161433d88c310de001c36086bb0d7e1ad46c18d8b1b2636248ca94c319ce32fc01c805d26720214040849b031a541469240078002001c1cc8d790b120e542c5835907ce35f2003c00719ce19ec45d88eb230200041308d7d029a062465f8cf90dbe4c2a0c4c2d7050e0cac172830f04821b7c6c7414d8c5e18b42e685cf0c3a362436e92f519f2090402b800900c232fc1728d13015a4ba4084820f2a9e35e419d83df05ae1124b099716800f19ec8928d830082230c4608893117623ac8c0800104c20804003818a829716142c5804506fe0592003cd7d1a7a01dc22991df196a16242be858b037a349400383e7093e0d646c98395232216441d680cd09f205340a58189031e002412292f50dc61b842df892909661ada003c2370b9a173c1dd8d790732001c092820710be0cfc1ef80610d0a344c12081e705ca111a24fc5890b160f9c1bc8356875b16142c88ad0837b16142c580452599062e33d91251b060104461886f117623ac8c080010832098465a857d0b0a32fc02e93390aca02040428d25030e17bc0c5849f1afa05841c283771b2635e41cc83ad202e09140de86e11242242c40f83e4a59f18ac2c2861d26094496461886f259e339c9ad88c512ca09842c2912526c632fca6184c11b12305c36e88551b254d8e01c800104c216142c5805d267215940408d25030e057a99cc10f26714d6e00082610092014c65f8d25031a343c99ccd130e1a34f2892d2cf19ce00e41308d85224a01240298cbf1a4a017408a8564a24b361467388c512ca230c437862b0b0a18748928d890dba1c0424d9305a73611fa892c58529865d5c65f849b00ba4492967c8c512ca230c43782610b0a013c9678d8929865d5c65f849b006601740438a29030e4b2c69252cf8b0a013c36e87010dfe126c4008c171b2519ee967867a80030004967c6bb0d6a362c3ca8d888003000446488bd0b9a173c11b83bd262219eeb98802d006600f465f8d25259e34f2000c5cd0b9e08dc1de93111b020e741308585260a23ac45d800125ea09146c4867b2e6201040198d83298632fa000c2610b0a000402e97312e6a32fc3608d892986360a998c06105e608fa988c35b06ba5a8c6bc53059b020e74130931104820b9498253118dba36246c083af26171e3c6c753059afa36041ce85cd0b9e08dc1de82610b12162c120824519f2002465f93051af20d641aa837706f2102c6928d9306565ce414388c51b12259442a53059b020e742e685cf046e0ef4316833b0846210463452e98086161c2c580ad2c554b3e2c2858b259b068c0af467f918a259433f52cb8b0a162cb1a4dcb9a520634663456584c600cc1b4818d1b965cc2200c4670802159202dc11100b54b0e36f8bd1255759243b347bf8f7e21a2940c52d24ef2f44467888101f149768b895ad240d495636d803304e212aca2b90d4a4a30dacbd84dcf89fa373a924c6cb2da948be27d8dd0a37f08a41714025803e00940824cb38ff22124659470da37e1c340f3857103f5474e51683e71e1d47462f192489b5336a4652470d83ce07d438681e7061a46fc20c80e923a2113c975817923a607ec98185ff16ea48444248c91193e2b5c5c180cd0bca1ed40da93df03b604cc45a81af11164e1a908c8491789474e6528c2f15aa2f0c0fd8b810bfe06d45ba97d5191e22d4066888b225a045c2ae80772aca3212457c8af181d47460f391bf224207ea5c6c4a5171914f633085cb0a7a18da8e3c0b70209462e2ae8e4c8e1b46fc18681e722a21e543cc878f03ea07ec8909303300e17fc226844f0ce2187c2a196e10bae05e48c5956707760d0c3868165238d473e64e8f719092327a516ca2d1ee23d1c1b58f6ea38f5d149c947ab991e213c646470d92021c7c38687170fa61eac223844d2b9a18c4ab080232dc11eae48091c7020a5b8400e84e50f55471e01180b7017244443a387abae4e1aac3d5844ea317006c0108104a2fb111cae6844ca2e70da47a7516189fa288a1fcc72f05d633a48b2829a87ef0fe41fb5145805e449608a808480b7018402d441584f6105202dc2f7014a016a870cecb204e0aec8664feb8fde473a605c1c318153f8623e93bf2f813eee3da960a88d312a42344f9385e25cda7bcc0352de133be2af8cee944701045114d0f805e343a0cac5f10329284e3248a12863302dc18c49e38bde278a4afc82512bd1d8e31e8762896301042584eef8bce5fd2772c5f32eb53b763f997949d0303b4b634a7b8b1629ea53ac2b914e911ae360846a9c0309b47dd45978bce165a35ec4e52f011ade35e86b69be3) (ReplayFast.packedGroup 6 0x1adc5b18827082226b45bf89fd13f61f9c0c388230c6218843878b771586205c40885f70f5a05845be87d72d562abc368854d0ab614745bc4ac38d6e27f44fd8cac935b27f44fd87e7030e208c41285fd0e1e205c5bb939116ae027c1e68ac28d6f2d8c67381871046209c310841116fe2e045b985f107a234f45fd81332b521adc3f98d13169606ec6a989ad084250845af4d53883226b235bc6b716cd34f60c38161196a34960a18b7c9a27110c411862117ea2fea673c84f1701333e1e881430f723d8265fc6c70d8a481a5ebc6350c4217dc46d88170dca37e25e3cbd7178d32d63e984112abe3dba659c013013532c632089a288a322fc2284cad904638aa448c7e70bfa550c362881682531f9c41188250c5a188433181612cbe17dc5a288db0f8e1aac40b86e7112207940944cab8da6484a63dd1bb28b5314e183825897fb227c0b38946924324848264bfb8be646a25fad58d030218d40f887f32a7e05825ebc7f302f2590c3319515182a07ea5e4c1792b520ee25e3c823104e4694ad48bfe973f17e48d443219c6a427c19087d12ade1b1436590952026426484d84a904e254242584b458052005c22c815d2a2d07ae0ba81f303d52c86310867496331814715892696030ba41789050955f1b3c3658a2c94f70bdc1758f012e0e4162514c2eb07c924861388ff890bf162cbd547bf8ad2137c9a792d88dc7181491246e1886645da35bc32f20ed1ac621c80fe8acb15946e78dd48d0b1aec8a4874e8d03079c0fd467b862a5bf2314cbd717f610ac5cf45bf8b7e375a2eacd311bba16446e845bf9bba20046da4587881612122bed1e30ba9159627c922e8a2b09fc699449f84f234ca122c62d2bd508de1148484843f59d4380418f843e1212018c5850b16173c2e09768800300046a985650002354c0c78031168235f2018c49f197e00046a9818f136a3494018825f04ee0a0c6b48d7b1b12017436e82371b0612a45148869230209141ca8399134a35e211bc05d0002354c4da8d25006216148b692ff09360d6c1be8a290f7e35e20c7c49f0002354c2e685c11b2608dc0c7825f04ee0a0c6b48d7b1b12205435888010afa1b5428a8d7c8afb362436e8cbf00ba00046a985cb0b82360c269803509521c0c4c18989230221bc122808707860e64629837b1af1063e0008d5300a2364c65f85cb0b9a17048a682311b0635ec3648d89102a134c4008273031d08de6bd849f197e349401880011aa616142e785c1031a06bc11b825f04ee0a0c6b48d8900ba1b7435888012efa360c8b6849b168908de24f8cbf031a00046a982090b0a45346c185911612099c1398d691b121b243758236893f00046a982090c5616142e6861d0b820a046bd849f25d2339c2c38d250afa1f546ec914d0d9e1b4c6c488151b0614946c58d931002164427e8caa8b0f00046a9849f00c60a049238d3c893f00046a98281093e15f47de8d7c8afb00042b28d52893f00046a9849f0acb0b446be449f9a4a344c6bd80011aa60a04317862b0b0a172c2e685cf0b821f546ec914d0d1a1b4c6c48d831b2620542c8880117fa09a46b484151a66152c1838cb103e22b440768bc8875b1ad413286dd0e010dfe24d809e846f1e54103c78f155d06f63cc8670829b32cc6d4412589523de2003c61d0b825032000c0011af500163cc8816800335f40008d690c5e18b42e685cf029a049416b81bd06ee012c6bc93b5000a55641838d81077210240f88397199d001609281bd00960b5c2c2858b02be037400c8187029a0e146c986bf06ee35e400380011ad20cac12f827b04fa32fc6c48e0110020014462839512ca097436c86fe837b34f409280011ad218bc2e7861d0b8206f4103830703e207d40fd81af00ce010c13d923d0135081e0008d69024a0b5c07185cf0b820cac13d81af040d06f616b80e3041618ac2c485870b961874036830928b24ed402790ee824b053400385cf0b82339c01c81bd197e09b40928d892e6a2304461890310de08dc69281af031a343c6898d3d0e1a0dfc1bc8d9310020f721bfcd810b9a173c6bc83b9072e2c8a11bcd89197e17342e0838506ee364c40a8801046e344c69e8d790b9a173c3868d8107720e5c63342378b0a162cb798d0f0952061c6c1805302bd04960de8cbf04da339c01c814d000e00046b485850b9a173c375827d22a2344c02c80a5024a343c0c3818d1a4a0ddca5a8d8704b20c1c1dc4125840221a443588bd043658943408d9310a20de41c28d79024a34920dec14d000235a4105862f0c5a18ac2c385850b1617342e7806704f606f41378d890dd64544a61862904b202fc6c18f85060e00ac6c081f1077201141bc83431a4a364c2c887951b06339c31585850c3a362c29284fd18f632b42128bc6837b00046b4827b082a339c105862b0b0a187469e81bd1a4a08dc6c486eb29861e545578d830a4a362c36284fd06fe2fd211bc0011ad210546c78039000e1ad411b437f8b22364a103d22303fd063e2548bf0829b063c65f814d1a4a00f400380011ad210546c782071b121ad41378237ae6a1b6c33f4207882a082c2c286eb29861e546c18aaf0d8a364c2c88c4a831f05346928007000235a42e785c100ee09b40c681af1602063c13e8d930b9a17046c4881510022c820c7c0070b8205342e78077035e34940c6826d1602)))) (q (q (ReplayFast.packedGroup 6 0x381c0fc437194ca2d142f5894f14bd0796107820d147a597c7a78f351ea60f840fc84431ec500a61908827082208845fa81b9104620940f2813f1372229c88691a300520dc453b84950d560824b2f8f531eb20d747a344958bfa2e221b8c891064100a6107832d21da2ff40148a4683cb0c8431085fd0ce2209c208822117ea06e440d81e50c9a0584598857f028e40d49518d2b1656228c2b9856d12222cb426d8b2e83cb163c4f289e7064218840f2911a82530c84413841104422fd4411839506a604a4197877b229e0dc457e849502c22cc40a38f52892b188488d8a8513ca279c2fe87e71046209435b86ab092a2cbc5eb81e7088a3c040778b1297af27944f394f720fe1e0420d8b1286e306e409f83c31372229c47a83712a851dee5fa8129065e209c411839506a610440ff8fb686e31eb41b8412990460c843f3822117ea06e432688250c422c5c51b8a3502da04a4626877b1896248e2fb86b717121aaa0f2c823104a18842fb87e70d6e1aac316866317ae0794954477b8bd628d451b814121be229c6f7889b221a25bc0c992bf27c612943878c4482532c5c19087e704422fd40dc85fd0252312c491910e82530c842fe8621223628d451b87e71046209435b86ab158207d424a8c49025246dc62344958fce12543bd911d03cb0794a7b412984422fd40dc92bd115224dc06686210bfa1f9c35b86710a9a208cbee971908be04a4b6f4bfb828e04fc5984b9f80224cfa3fdc8bf077d0c861108bfb06421fec662813f1666213c59a47fb84422fd45fd8cad0ff617d419081b90c9a07346f7896f198a32d46508c8519622b523fdc32104422fd45fd8cad0372193441186350c4246a409981cd1146229c895889b198a32d46508b350ff6319ca178c2f1bb62e7c5e14cb5844219345fa81b9039a229c44d8635109e2ccc7f28195178231945cfc1ff26ed0c861108bf517f632b441188270c422e7c2fc95a9064132b6aaf8cc517924b842f085e519412f2664d8ac3909e3272190cbfb04422fd44138411064219340dc862110462e7c09981cd114644ac40d8635104a32d4a178c2f15864ddc5e18c0f15a92b0e3108823173e1fcc4138bc9088607ea190c64d037218844118b9f0266073466288a30b1a206c31a8827104a32d43db884f14c650bc6168cad0fa255bc65f8d1915860c848404d19a25618d49bb8bc1181e2b4a190cb9f0b1a068c561832106ba408a656d52102f21fcc41188270c5a18843319207195a22fc6c686d5242532d61a98d192a5232d268cd55f0fa6421c68c884f189a0cbc6324d19989e0cbc6334cb586a606e4326858d173e04cc0a88157039a228c4828cc51a8a0cbc9158fb70832106c0ce81a32e8e346453380ff196935166328d3d909e319a68cc7b7109e0c841e28c64998b313c4278c4c996b2f0c8a78c66995b05e46564bfb904e10441108bf503721934411881b0c4248f48908d1917f632d49118cc5159a2b545658acf150a17b432c84db07a226e4932953b114533161108bf50372193469e8cc5165e325c7f18c7e996b177c2f9894f1662058409f8cb49a7b31f46478fe31659331632c8827082208845fa81b90c9a208c40d8553019a4af426d88a31152332448889370eba351428281f5105e381c6e283531a792fee3268c4f162e3124622924f0cb2312c9818bfb0aee04cc5738c471582073426d807b114633144884d19a242193431085ff2486488c68c8c4718922b049e18bb09a3318842ff86710a9a488c9219121247a06e43268823104e206c68c8bb9177a2eec55190350cb2136c06692bd177e228c5cf9719122256a469ed56f1aba365c1ae8da49a3306e4326881b0cba453c69e8d53158a2b3ca1784db1572042c21080f31a32255c98a4d538c9a03349e197cb18c250bc6144d3d9046209c31686210cc631f462f90350fe605e46458d37195b2e7cad483ba97eb088432688270c4232b463b884f18ea44846388bf50bfe490c9118bb5158e4f0c6374bf5904e08846218cad18ee213c63a912118e21964310923d18da12242f6864d10462ca409f8fe507a22ed4563807b2e364b540c88c730c26225c5fd89dd18b6110c5fa4d13827e01ec9624cad904e29144118a431c561f9c1108c4308221c3ca6b8817102231b459485f70bfa1eb43eb813f18e6058463a86d11ed23d9425196aa955f17dc35b402588b607dc01287750a95291e20c8c148d6f32fc3e3880e82531884921911b182a110c094422196c62abc5c087b7104e1adc57a841110461884110835321da56a400d8021173e1f4c4278b7f285e46b4921810516be2a5c4b580eb1e39088641384110d6e2bd45b18b73155e344c4fe89fb1046209431686210cc632b41978b6702f2088452386e70d561b143648d8c9a272e042ff8ce6948f2d8c5c087b70822432c42787d32ade2dfc2c68b9f204646b40d1835d0641088635b8af516c6209c5b98621104a208c5578cad065e2d9c316951302f21fcc5c087b713fa27ec208866317fe0eec2208443117e01cc5af8b4b0d5609646898a97148e12141108d8d0fa616345618b9e9a2746b4673c84f16fd2b0e0d18ac2995b2d8c5c087b70822421c42787d30fa22dfc2c685f9173e32fc8d681a321022b0e4028320955f1adc57a89fd13f6208c58c49ad8fce208c413866306a65edc5eb88828d6f) (q (ReplayFast.packedGroup 6 0x50dc79a919714be320456881d3177e0604221954f25cd3cd659883df0cce05840148c4b10b604fc0fc84111e692c6e4778c8b1586318ca1b87e716622c6c6258a5f18562b4440f919922ca461c2425199921625d465891971901461e3ac8a5b083619044a3832d230e4646907941aa30f296c3f387c90f8638ac8de91970f3632042a683292d362f8a8b2c41b2ad523be4778b7ca2c31eb4956514980524e52477c8ef18e5421e9c097d491df23bc84351438ea25d72876c60517124e7c87650879586421c5df50cb886605e4865513daf6e0ee2892c6c90da62052477c8ef158543be52d8a5f22b943b612c8d33001e5da2377c7410dde1e12477d4372d6a1d743ba8c9311de2b422a5c54b03ed432ebb891772f6d421ebed9436a0ef040c0fb5075ae0a002a82cc0cb039127ae4f592288a7f209c29f4dff8aae37fa29fc1c30cca10f49af853f21e140ae0bc9556a03317f46004b0583e64aec9214a0f941e2c12803c5a7200d405e863902305763b1a05ec0bd07ed169e8b885a6a00f51ec92e95812cb93fbe2ff81f302ea06aa7f1c65124b114f603785cb0c6e14f4bd44fc9802a0074302860101313ea628793029f2b450c70a4d2584ca40ea5fdcbfb1a4a2bd27c4c81102993e1682e82e91e1138ee15c8e3a9ef310e43bc94609e972f541e18b02987f30fc7a54f6d966e212c5994f69a86e326a60acc1520c63fbc15a90189eaf59646274ed1acae2f9a753c623080d3a562c2945d268d3a0e0198df980ba1b74a2344a7806a129a6eac61f0c4602fa6e8c45b08ba150c0fb4dcf8a862da6a7d87790e8a1512045cb6b16d22db40458b6e9b8b190c8e84da98d8234226cbc8371ed91dce3bc81f70ee5364e32c95c49b1f0db47c74d8b8036003c0b24d8985525bf405d81e88afb029c2be97749b0f18143d692249b0b1b9c3924d838042004c06e4d81a32e027a6bec0111ead35561b08d549af705e4bb84d79837658b46034d69808e08b26a2c4610ab649b25d3c68d22792e8e150848497172e8c5c58f9497472e8c7e482611f112e8e13282691efd2e867e08e0504e63f525cec16b0bd629225ccc4bf2a092e5e4378d0e972b22fc699429785ce0a5c8b29330968f3f047c083691e692c2602895a90d2208ca583c62324852bee3f3802910812846346869728b5283e5838461161120ee318883b0a9523b652b93d6892b35145d18b99168e2e5c42788ed15f62e94302884b174e06e45088a0f2a562e749528b95092a46645d04b9d9422283c8ae48ed837218fc58d816d172a213c5d288ed10962e9a476c5eb0fce23b45d0814121be443c4538def0f5a226c886896f1026064c95f86690c0212945ce4d4597ca35146aec84f17cd35160ea8d449aa726ec4184d4597aa35145ab8be517b6212c0b7841d03b204cc5138a2517d21f9cb19915d0c422c0ca468be30bee5fba6a2cbd317aa453c5ed4d2b904e54f24e6c5430a8a1d7407489cd10713466b868fa892e706bc0d4889582ea07ea0ebc885111644ac4b9889503ad3316099968e838f0ab43a282ab038e18da65ac1b5076d21de15d8876995b5e74656841b084e2ed2656d68b176531ee63d8cad200e0ae474a4cad85760adc7534c7b9da240ac15a9074982b3fbc15c82bb200514fe2e6853e81ff060421f80fe981754b496391ec97ff07cca884bf5a2021672257c5ef1226226c9b984ae97af10f46054bc78d7200ec2334b45816e042258ccb0317aa0f2c5f34aaf80924b3a53dc78f0f22135253bc35b02c9291e35a827121a9286639782eb053526b613582eb134f00bcae145178a2e5202491c5f70bb9248632992d8915f286474148918f9a48223bdc823104a1e04a2d46fd945a56a46c644519c9220bc72243a39046209463d432fa76a003ca2c432187820cbc0f24221827e0f3437e41e5883608e41d141d3915e32c2094c1b9134e303a014c77b02520c8401487e704422fd40dc8823104a18840e9947703ca319451f849518c62abc35583718c0a2e220e9c129064200a430287e7104e10445fa8823104a18b43318395065e0d4c1b891ff02ea074c41d8445210a114481b8a7b145e220a0e9c175104e208c1ca8353065e18d4a7b907f03e2074c81b839d20ed0dc65fa812900520c848a788230fce286c50e83708ef704a419080290c0a08845fa81b910361884921877b112244849118921229e48ac5dd890b11564af2490d47703ca2ecc6a98c5e91232fd41908029025218849218419178e2244a3b8a3f1829224620c86212486453c50d8a1d18291dee3109243154627548a78ac503cb198ca8a81e48d6f248470e4129864204a401443719c56535a0f2c9ad110620ec5ff4129904628d451b8b18805304a40148c3b146a28dc58b83210fce08845fa81b90c4207942fe918718962abc4118621257246f470341e580522c5c4138411044207940b08c4b02820dc20f2c029146a28dc19087e710462094310892280530c841108bf50372208c412802903ca279c4f28b33092a1dec59886b70d551dee01481e516660c843f3822117ea06e43108495155e2cc224ac5e1129d079601483210fce209c20882210c4204fc0f28aaf02c20dc60ff8f3483cb08845fa81b91372229c88691a3104e10440948029027e079441188250c420c841b886ab092a1ade2fb8b88892b05846318f35237a) (ReplayFast.packedGroup 6 0x1342961c5d70fde4d123fdc52d05ee4b0a0d9c1b30fea1feaa30c94327e9517eb6593f4a8af00541d15449888a1dea3bec4450eee51b43be9224a88f14fc2c7544586ee0de48f65437ac1e0722a0ed2b1300104c60a88130a83706043f9844310b6381c31a953f03e1505619293b48a270c3428952078ec2481a578c575281a2bc28f1c76b0546478aa07c6610fea599aa06c4e3119611b42ba81512e450d1608b834503914fd626d93f48ee71a4c35287728efb056c0a980fa8a97116c22e854a8ef71dec3be540ba13a41741788f08a4131f9c9ff87cb0f82482296fc79925d548263f3802927ed2fb60148bec836744440d986aa8e8f1d1cb5e861f25be48229ffc5f70f8e5aca9fac54f26653dee3e58f7a88f3055c23c53f388325b5a7bdd27b1ef54eceaa086118c224eca9f7d1e926b90c5e18b8784a5ef1e644084cbf997e4bda9f4c5710206501cafd53e39d9620dc76053d3ae1a438a384c64f265a15c491e880b0e12126488e4cbf997e20429e3c1f316214ede78482f721394a360e1866525194cfe98881f70bee1fac0ba843507720d341de85850cca177493081c3262203fc9db8d3701264e4a7bdc7cb1ef54a363f5933e9ef73dec0ac913b227238e44084d118b0a3444329911125194f0e2b7980ca76f05440ab80faa33f1fa490b9111233d4eb62ad969aa75715140fb4f9d88e616aa0b3d56b02ce3e7271bc6471c6d4ea63ac8484a74b117c9cc4fa18bc6153c7d0423d8ca208f29cec65927514e6626c851ca72f180ca42539189b24e1e2b889cc90373e44bdb8605171205e43f583b9077610cc40d538187d20fbc1dc537ba42e539a23ed3bf2d2a11f29bbd31d07792fd60668bf48ee71dcc22e940f03ed4dce15d8e7ca6df34647f793a51f454da61928484801b1ae4006536581de4a1a044c705288a02229b1c55d00fa528a9adc1412dda165a5facbf503914d3e85f902104ca412a69fd1b71a7d4d2e38e860123614c1693d9304a68f45b4290533fa4c214f42ee5339a63a0eea3dfc6510f7d4cc62b487d88dc305e4370531d8bba22fcbb253118206276a07ac88101e938de71b859ca6171f8c32d93d702de043289ec7eb02f244f2982c1c308725d62974c77524d54b9e2f19628a59f07cc96e52cd8abe0334a4c52c7812a34da962c15501214afe01495d0827b4ac409e524d8302493295dc1ff30094a4e0318b44a4cb07fc4f5525d8fe6110ca87522f90862094b83522b907620fa914c43d21e1489642288430bb65ca281ed35f087a176c9a04fe5887a070c2044e2b80865d1406f4e0383f64eda52ec6630e3254548ae4a598f1e249a2b1c7930f0e158c9964a298652104a4c0c6d9263923ce19284128f031e043d9402588ba00923d9c8110e121c4c715921326951e0e00e8015013243ea3c0c20f002a009c104815f071d1d7e16c84848c231e0c0fb87808b77032406686848b6b00a442d458182665f3a29bc62303d10f96ad2903c867f12ac6fc433789b603cc9e385bb26ad0a4e22292430c4607aa11ec5772d0504f603d8557023d04d64c08c9d185628a45df81351ee22f24598816b036a17c4890929b1926318c90d87dd079622c49508def17c604f464583292c46121209ed121192615cc9118c810b8e18443ae8958826b30ac6398849193e2cc45df8ddb116623ec45889071bde10840da865d14ba29643268fe5109e207ca14889f128e0f9464d813d026a0a541499121192603cc11e8395244a22d44a188b1137a22e426d86190b6a16042988537067e13ec3af88f30f6620c211ecc73177e05ac6158a5d14b2297c52d844718c60e8c3ee83370d5a08f2514ca29179108f61e5841b075208ec11e930e9453473c4c08c2b2242324c514843d21e24d643ae85c715a2488c9418c8a973b03bc4ee4a2998e6473c8908c93130230ac64e8b310c9a207c56880ef1452318c703885b0eba188491e8c8100f6155c5ce4a29a242324c07781b902da1f741e5841b13ba32042b98c8b0aa64af445188f7120a332451483a893bb19642f893eb0aae122444b928b28ea2772501c55d1c0526065e48b31193a473c4c093ed18e62cc45df81b92242324c326881f15a2280c912c1f52856322a4c0d42f18c6111493f91f90c4218d42e385db247a07c4911867119022b440748c8b0a9a01ec9f580cd2b351ece3d98980a40f03bcbfe49db82ea5faa495c43d13b52286450892aa3c713943a351d182ee06c28ded47f1fdd46ee2a98f20a333003cbf3456d8ada19e28c3c55d059943be3188633080543b63f0940113913e760dc96229e6b05bc3ee8f9c973b5ff44a2888d023d2c6e07684890aae4f1a539c76101de29ca561c3c925410e8e1d1953c82430724949812091df5b649ca43218c0a20540d78c550779030619088ef018106fe0df80fb03dd23be58d9436903743b400d8258864323bc060881b18c606e4a1b8ac3180650dc56196bf14be296c6158be322ba207c1908c4a90370304477943710362c6e56186630e325454975878f1105206ea1b83df15861f9cb1990ef0051030658d88ef191606e432083df0cce2cc4a1b942f0eee318c56194f718064e5420c81f9177e188440d8631180e2e746bc88b10a9a0a2c6f781cf0182148c28f8759082612144e8832722992c6e58d8f3511dd459622183a310b53cd65618c2b0fd6))) (q (q (ReplayFast.packedGroup 6 0x42dc71f826b209120ee7d28f968d131a24b6b905105ce41c2344d06721660bac8234183ab1a082c12286630d1257343f981831076171498e46898d12095c3f8922aab1b0914331958d108a171cad2456faa8e15bcb8f56dfa09a3fe4137903aadb735ac7039808adaf0bd41779030ada34fb4b738842ad8f13e485c56c1a04e0bdc77956bb9d360aec7fc52999d960bdc72f42e385c64a62b5cd0c12d67408415d8ec4ad5f3a6c0888ef6abdf57bc27d84f71d855aae8a886eb1a663c6472280590a5a044c7c95699a09638740898ef69e373c6c828903105e23bdab4bd0c320d60bc41758f1522a2412a78dd69716020bac78d5697a0e20bdc77e5695a03e0adc8345693a0d60adc810568fa1860bdc78a568b9ff20adc81850078be6401ab43d597174e1e129bfc0a5021e4dfa0d3c1a703421772adfc4fd1d35236e3e088da957f55a4adf46ed8dca1bb440b42ab85660aaa55ec1fd2a79246e48d8810951f2afc4258abc95172a3c4258a8aad0718045c4567f90963262b3ccac1158a23f45425323a64607c2b3ac10b26be0c6ab38cad72cdb212456a56699de63c041b18ede87fb0ff43d48358862f1d043788316a9e7011ca7954e39aba2f92a2dc4fd16594cc636f94e2904b4cc42e28b748497209c412921328b609341258446accf00bc042444188825632608c5c50b8e1bdc6084315816e0c5229bc1f30a6d597ea028c82acbb32444258c8c99cf339c5c056559bca391427e8e3e95df2e044248b8295432bbc5505649902e171437b56458136027c302979eac5b17f440b54e596fe212c5c14bf38e521fea035c06b020d2cf677e8f1b29ca3bda587c1e703f92c2e5858b3d00f6212c5f94b0b9616212c5874d299b8e36ec2c88d28ac5745a44bf5629aa1e2c0ab12cad52c37213c56956198af20532b09d6131e310c6685883191fad119e402909c875b1b0402084672cea0eb2a6ac6db0dbe4132a65c6bb29962852511c4a91445466e33d94d5062a070c8cd4315862a586a955c6df255633a2b0ac2192171584e4178f1cac1f0c143a09402843f087c4b054f18d820104131805d094a5bbca78560d80b2044c07c5403858a500ab05c28700c60c0c5a2967101361e649a85609850e1bac17f8d3295b709fc56d55f780c6026aaf5c06704fe36e2aebc2db01c536e60218db896872d0cb7955d184ca0eb4a2a9774ab971b3c16a87d4ab8b029408895c4ab931a0c45d8218a2ab045427c9154ab8b128c27c86b322a94dfe35784fd2f412e16366937e96b32a645ac807d1709570e1ce92f4ab7b3194616823917c956d63838dc4ab4f328c2158c64ab4711143bb9224ab37164454440e18566038259ec079167948ae3ba922aab172dcc5c1841f16cd55e60778b7aaaef2dcc5af841b16cd15b62fd856c8a6f05d429b47438e865c1a5f7ca85165601f45814abb957601fc5524b9397de2e4c07580f3159d2fbe5518bbd01de2eb259ec07b17dd2a6e545807d16792a4e5b08a9b01e62a4a5b0c0eb01da2d825a7cb4f169a11845a9556f96e610945c1556b952e03b45bd556997021ed45be5563aa1e2a12aadcc91084a31baaacc383070259726b1cd631775526ea2985210a3a18aca4d53a58afe3bbc9d28618aa9b2cc43da8b34a5a717fc9694c098cba255c458893f18114b4e0ba92d2aa7f2a8c0668bbaaa7b00fc7eb553b9d62404c15a905ca6e73f5c9b98f80aa6b3ac4a97d0130576426a7c5c0431f1539fe2fe81811cfe4a324d7c691302d091e2fc92ff135e091aa95c6e3158954a62d68c92aa4b40941ae9082a91f04b4a475523988e118462255218196034c566551fa04e3b2c15a907095e311e4578537d8e9a4df2a8ecc9921ee321a86cc58521b1546e5ef85ad17c1545e2d68c96aa230fac1f883b8aa1f543c553807f1595543e03d807917b9186e56b807917d10a861508b448c1305b43f18acf0bde122430441bf887e05d430d9569037d543607793f4947303345ef47f58fea28e27d2cfd905d63e92a84c1ff1f2d53ae83690af05ce4132619c0eb01da30caa73c1c30d610d160658344a9cb1cbc02e86df05d6538e12196490ec95386a548ec69ea3038c3298f50972f2e5c46154db86520c7aa49c0112925534e3d688088477482c8b84171847605c41d454c5964a118459354ab8c8e192c64554a78b5a322a46ac43f2e5e2352a51d32f10a63fba83bc0ef2fc12356b62907711a9166e29f859b26bd52862bc84cca71b4e3469b549389c64e6aa45c2d7090951ce8a1851ca8bb155ca3945378a6e490a9c1c1612af106fe0ba843f037d3b969c1950695cf2b9c7724b9f8be6193ca2e80df173e23fa73bc5531ced2eae0da8baa8c7b18f4be451db84c6476aa31cdd128c540ae3f5902a9ef3040c7bc47398d5e1ce22bec2b70af911a6359846890ef029443b54858aa659b23b9c45b0ee53f964138fe496130dec5844a478066291a5e3c4fd178d51ee1be958a9ddf191c77744798bf211e219ec04f06791af62b786bca8eb1dbc3b4877503ee1aaaa39c6592ee5031601780c49f8f157c7e3546d8b1a5f5aa35c6992ed94d26b209348816709ac0594d398fd234e2576cdd115d90b7605482dc98730bc461c4ffd80ee3ff2a18c54f286129063268a40a10b40dc78082f721094b0e3fa92c2a1b34364b0c48cb91960e142d253458af2) (ReplayFast.packedGroup 6 0x1ddc22297ee8ee70cac05982e3090a5b5c8a682e528aa5b7c188810319560b8c10484852dae1dcc8a682e528aa5c54bab927f23f2512431086310b8e175c364852509a615ec3cd5757829a53945d780cb1d9237943ef807d2f3e5cae38e965eadbf121419582e505c64534b6f8cab9bb25e7c1348caaadbf0cac24296d72b460b94171914d2e2a53945d780cb1d92379472f87df02265e7c3cc8ec4adaf07ec574554783f66032a2bc32b06025fba059c0b3058a02c406e80432826583c195830111f25fba059c0b305a60134aca93b51bce3ce27c4d04b212e09a485f4f39890a0cac7c495a3107707eca9e468181c613b429993b50d6e5d3c02796de816702cc3c786811e721f9c41d8d81a9ae360241dc83b01661a043c787910ed21dd43b78f390fce515ca6b81fea8af1adc5e687e70ff2342c19582b32a8e5ebcb6b880f0c0a515c7c056d7a3d25d7457d55478ff25d64b9d545783fe5d6279cd5bf29c51a06059878f0d0120ee059878f0eee1a06adf855081673ce405994570f32551ca7b95bf179a3c6c340883aaa8f32f4b958550a8af3ce40598dd10f361c74a2b91492f224e5401180150c4218c406f851d2eae3dec0ff883b145d515e3cd871d197a1544b2f8f1b2a8e2ebc03e96d69e7302cc289d7272e8d02ce19294c105ca121405987990a26374438e9761090a5ce46c185512cbe2ebc03e85610aae5d3c5318c95008614cca3140b381c61e6c2ba850f2d2a3ce40594513864a121407187991ba25ce40a685132f9a1c54c0d93b5061a515ac0dd5a303f61cda289c5130fb2175ca1054a58de25294c0d8258b03b0c2c18394f6b037006494d90eab02f38a472282b91bc940368418eab05764032af7c8f90f3238e4af78f46a45f4144917904705f23bda6e5cdcb1b4d5e2602195709e9f098484d4f47af12425a15bcf4f1e8e0adc7b55815a0ba426c15b9012af835f04720580d9f2e38141318f80af17412c83582eb21850d4ea5d835291f35e2c47c903aaf176034131978b2025603670a82611c69600e0368b44affb4a6c12b57fb8daa0154119832904695fd665e88ef2e8d5fbe2a894f729c55f9e26f94d09abf35b46af8dbb1b7a5f9625483acafc74b6cbf257d79c520b9c71e5717af425c5abe6d62522e745cc2b08557192945ce63f855919051c16b7796e52e760ba48b944679d065a54bb684a912c2477c4c487010e0a1b6c23356d79c525b5c7234b0b84122c2abe4d6e51d065bbc78d80612eda5dc2b6fce832dde5a54bb686dd0952087aadfd6df2b7e42641309022af834084131904aaf67409c15b907097d742ec82482f71e25283e27e8a0f155601ec5f557b19c8237940888decaf57433482782f521612bfeb47904a9577201422a4a8395fe2aec54157a9931a263c8b4914715365ea4802906d04e20862bd4d7a9148e409c89f8ef2af53432489f8f1695372a6c72357a380da5162059ce832dde5e8c05984a91c895e8e3ef973dae7a3852b4ad69521715e7e863906d05723b1aba8d7a1216e5c5e2558e3eabdf57bc85c95ef2e2d3c46ba88f10a95b3e9426894ad18fa5e84bcf90beaf43128c2528e429f0b3e1481d579f845609ac825579d882a1e3cb985795a32e0262bbed65d2cea5df45665787af0e49bcbbd826509f64092bc3d0c709f63b1abc0d62525265df6b57977b02223c5c1328ef2aef73a4c1328ec6a0eb05343ba9075172529e672f8ef71e2e29e4779433f805e0cfabb9ca790dba2b746f25771ae8e1fe4095576d8d5e1ad48124e83adce431a4add6ef2dca5eecb9d82e90d6a38a408984ab1d0507f60fe8eeb1c0a3f547e8895b094d5da685f902104e23902bb2cf811f2e09947ea575d8d6e1c347c094e30ff25d62badc0011a360ba46b649818d6a1fe41ad898123d15d667ea8e051f2e1b7456e57559bda0ba47145751aea23bdc1738efcaea30bcc1769030ae9f3854722973d856e38a27a9cf53201a0d7c7a34f5386ba0da47a94f119e22411c1749066ae7740147fc82e91de556feadf96deae735a4c8605737a0da0bbc8575731ae62408c70a827320255cc6b98826d04de390ab99d659079a2cd2b98d09904e238d2b97d0c920da0bc478b46278c4e18b49fd8d211a66019c04d8179098e580ab95c6b70ade3c6ab94d067203a0adc85855bf84d20994809409d808e127c033809d171152b67d294ad2b7e413ab8fd71f1e355c9e78d86898d125c7e386883aad8f57bc86096c71d915c5e27c8ec8ae2b42e476182b920d152b67d2965504d6431c27e8ec6a8ab40c48278e9b13624122655d05d1d62426c4d8909496171f9c9ca881125b61bdc6554a8b95162c2c558499d933a095412b82a312b21a34a56522b816e5b6a53cc6dd0d6a1bfca2a8a788d6f48ac35b5713a1920bdc78b522fa1e248bab88cf191cbe0aec7795703a03a42c415d8ec0adff4a64b6082bb219a0bdc78c56f5907e2564b6c56f3a1e25b6442156f18e1a4dca477d6b511dd2846b5d904e888311041838a1104b55bbeb45904eadcf408c15b906ca45748ac132826b1c2902ce86690c7204a41bc722904f0d6a02cab72cf19280b3bcc15b8efc95bb1ad4138931b148d2a6e714913f1bd92a2e54d8a8b00fe501456e4a9b80fa01e4a028a9aadc338a472382f11bd95b5e1758e1ca457408c72182632099248e2c289229f4b)) (q (ReplayFast.packedGroup 6 0x43c16e4681816604dc17182810652121443d979f04be1abc4ad805d05d204ac78d8791239a467c255953d244a0222174c80529520ade15c905c826f02cc1948485064e21ec12f80e309da04dca7687452c1e02c467e879b2826013c02185110ad60cbcbfa82e9056e3912174cbeb2d82357c17497e51e2d0ba617982f72166370c1fb42b7a2ae390c6f682f70d5e0184bb8413781660ca4242887b056e04dc34042b781660ca4193887b04be1c14863906f1e321b7403082e922622ae4468896512ce21548678a110f2243040898e452b665db415b4a11a18e1b743cd90cd024e1cbc3b290b910661acc508470581660ca407184ed090a0c9c43d825f186a1e44382828112b60174a9e81ff030e2aecbdd8f850dba1abc40286ff130626144c49181122e21bc97a89610732467c255808902e6044c7898f011dbe0decbfd4abb997a5afcba3495b9c8638a46f68abb1c691c161948485064e097c74194052d261abc15b973d12b6044c55c42b780c21b74194848504be6054402812b0dfe5cec4c288bd0e6e07fc0d182b70e0a00f4b9a4c3581660ca4242832710f6097c2a58f1b2f9232f45859746942304ac3fc8c3490f721ec0598d91050e0a0c19383290f32121450896ef0162500c1978f9710ae4d0c9c981fe9b2302cc43d82870f321c7cb4c962494f3406cbd540f7821e02940ff81fb030e075407b8d0e90f702cc6c8887b1d920a1c72287990e3e29e48604d91816636440c5526fa162406e3868fd69b230acc05983270f321e3c6c8487ba03602ca07bc0f710f621a2912c18703fd479673e810f1dd547368e68ec5021e3c528e6c1150226397a8dcc70d1c09467e78a82e920d5463e80982bb1d6114ee15997390a765eca8abd74f2c1e391a29dc3110a760cba889d09d1032424a80dc2870506097c19383290f321e3c2428d912d66438439487fb2e223e2671c805d10323d1eb7897029c73385415d8de49b233744390871f2982038cba3814d2ac220fc2eb87d92f9a0cbcb474d8180ca479268ac0472b012aee3578aba9a17201456e4cabaec2154240cc729106e0bd4998480d80b63c22405c80b101a2064b224aed85660372557c1ff1c0929e608a962493370174b3349218faa37643698810921f099c84d483d9d363ac41338de48ee7381473e81151fa51d0e17a82f321c253ecb8845078bee18048b644318c42463a1cbc62126e10af65fd8b16816702cc1cb82bd08620b04242832b06020c0c182922529ee07ecb12901b19cd10c61cb820d0862538c15e8b57144e5e443f387f901662a9c2838bdf107a515c3cd93952d6a0acc192856b0e862f343b98be0907b2a9c10694e3144e5e443f387f9060a1dd41958bcd2cea2f84159877381de29e2283caa70ff203347648e9b1d263b1c3a68d812ee510c665582bd072e02cc28384310f1e0c143ba86b72f024d3a218c397057a10c4283962501661484685820d0f361b1c1d183012e8e1dccb0584c515fe5a14be64773aa8e455cbe08e072b7a08e4a2a856120aa3172283cd0b041a5e44adf4431857a0e5c0598cab0862589467387ab019a20f4b638e9b1c725dea218cd0b041a1f9cbc88aed269e0c143ba97872ef90af61cb828b016653942838211058212145d7832b01960b9418083051d923a6c15e8ecb1d821ca447186df106e1d94455899b1482243ca1484308a0f154465585511f1202cc1cb8551175e444c8dc8773064a14840a68d91041a1e6c389871d2cbe24847a394c326a2027c5578d150ca63decb22919f0a0d3d1e03e845092431484406880b11f23d1cb5885610aae248464a51b98c464732889d4e52cba033474d95ef2ef540de613823918bd3e263c795be99571e64adf483daf8249bc41e8263204a13ec749483d9c8a13ec6f24773890a0cac180830326e607fc0fd83e182ea07c21cbc0b305c608243b98325072e15445e694e307c21e443ba8d0b16ae2a9c5f28be126ca15645ef8fd30a4207fc8ae97fa87c30e5c3b98325179a5c7cbf743978ee60c9405982e3107a32ac023806301360e5cb5793e52c4a1a243c787910eea042c7c4925d28aa413481d88051942156464b4397907a02cc1718cab008e5664031809b0c061dcc1928209197a36440a6871d2d06205c9758baf0bb6175c7888791099a1b54bfd8d3910220424ad6837d1f1202d48dc91130e1a5154818903b206e411c1cb83e118b5515611c967d2b7932ae41e8773064a02cc1718209295a53ac3c787910ed21dbc3ba8d0b2dbe5154bfd92e519565892b6fcc2d157230a48ab8559045609ac85f54eba95a20f43b980b305c61a24192820914625d1cbc88b0aa95b20f43b98325016632f45d78f110f1e1e44655ccab22ad515629094aca2af3a6c70e811520953c463448cbc995732ac38697d704d653aa655cfd504d6381241ec773064a02cc1718cab28aa5abc78d975b1e221e3c3c8883d2f765b7c8ab9624adbf198c02393e52c895abe3318047041228c4ba397910fce4f9440b85c12c8951560598773064a32f478d878f0f222ebcbdd91579f0a3e2413496ae99570c9415982e3041232ac5188cbd2e8e5e446168ab916161e443ba97b11852156485f826b2d3132ae78d878f0f225eec655904f1d3640c4b4c8e1d20961abc01780a70e5a13ec8ab4cab84d65d523b9c0b3090a0cacb6b87730aa2) (ReplayFast.packedGroup 6 0x1e64b5590c088cf09bc84d408990da02cc23386f10616096413b808888cf03742b780b308ce09dc17480ad1231022606e90250ade431c07184ed090a02cc233875d082a1e448ab90c104e212acc0a8805026e3f5cb4a81ff009e061c9da808902263c62233d0c701c613b4242879b219a049c2ba969509ae0cac12f827b08ce391226bd06f0e5e0b9419383072f125ca426b8e448adf02cc10591510f321e3c2a58f190ef64304722811310f514ee3138e4081bb02cc2b7830b082a1bc43ae88190f221aec8c280ad2f4609dc19480dd0a821dd4242804f0a765b9cb8b8737829a5ef4b2f46bb8ade1e44059841510321aec12f827706521214b73973d280a6054b4984ab0226201404492250e6d1aee2b7879101660c2c20a86f11032095c12c832b00e6466415982d309da5f9c35d895b114a07ec4c6cb931dd5256e0a692eb2f7a2a2a35dc4150de238a470a8ded0e5a1aec3a7898d131e45a48a38ce31c7a47ccb988e351c5e0d74b2646819c521a0472346279bda38a47218a9b1c8e3f0c61c456f903202cc3cd856f04be09dc13d8329090a038c093974f09da119a2b7c8190f3602cc3138309015a15bcb6d82e90ecb5cc42a8468185de1a02313c8190f3602cc4ad82d3064a1d949fd8d210086189c9758981ab9a05323b2c2b30a961e6c059820b0eca29e41d5919909da143c2ba888315d2432481390bb04e2288a441ca8311065d1a1d5c0b32b1a082c12a82592b9a381c1d58697005207ecb98838b1faa3e044c094e294f30acc3b28a79233213b4287857515762ba4864907121761abc39697a90e9d2ba63948b0105e23c5c5748ef2960340148368ae984e2532a55dcab9179a01f46124a7985661d9412c86d9142229e48648abb204d29e61598a791e2e3bcc55dcadd04e2595a53cc2b305e240148368add100a57a2508d73117991d967148e431536391cb70872d11be1b6c4b38765106632f24adc8190f3602cc24280e3024e0cac276857505ca0c1cbc489192dce5eccb4a97292e9e1ca426bc4d712c12466aca8f3890db003c7734819816609f43758819090a21b41928d3290db2064242886d12321e3c059827d22a2082c2a58be51956357248ccde7016645443c789191de609b47844919816645442a5820b0f320c9443d81132d2e32f4bc8974690f75894bb08bae90db1e3c6f38e150d7638a43968819090a02cc13e91511536237c432874f09da46641928d1c9033379c059878f0ef62064ba7477ba2a21e3c2a5827d0dd6082cbc48d330e3a1c54183877b029920666f380b322a250143cc969302265ecc29682b322a2038c9fe8ace8e870bdc3949330859302c416494128ddb1cb448c44a7907e5af491f43dda272176ca6b4137895260644b040b3826e413c43d904d0d5e02cc12f8329090a1bb4b5d8e9b05020ae470e903b206220143a184a71dee53ec82894d50dfe26144c3891712065b0c82497fb06b60f72253c10f094e4124bfd835b1a1e21b448183dc8e87061ca8446ed81660ca4193887b026e41346b78d6d01c61bb43a2960f19fa53b43cd804f008615d428897f5209238741fb84a9245e597a376c0b306521214193887b026e4134827825f2d1640c4140804d1c3a40ec9da88051dee54f40ff818715762c043c8904b2d3212ac04446a1a0d652e4762449da15a045476042f385ce1c3485842e985a6504a09bc87b01660c9c194813705d20bcc863849d29f629e4bfa449d9d920c9c194820d04be3c6424e82811c8a426c08788051572129c17b90b9219a1164bfd8741292e41d49f785070dd91276194825f093a426a19fc79121810bce059832706520ba409b848510f6097c17994fb23ba1234350833f05021d0c02e895b0dba1abc40c802f1422201437f8983131246044378cf9073a0e645748081019653945858ce695d3061c0ff96211f6d284602e911312c71c347e048198d5e1b747658eb12952206437f8a1113060e648c092f492b701748648819215e21563868fd48e8753ec72397f505ea1a068dc8e3c867f53ec242825f202e43847c4976d0dba1214a7d90e123ba1c9c05b825f00c6463c08488050a521bfc4c189630ece1d0c7a342f385d204dc0598329064e21ec12f8681050221543c8949712b601748e68ab905e61b74357833f100a1bfc4c18989230221bc67c839d07322844017899b095602040c381ff1fa5284675583f51d810cfe758833f212d0bce78b909905e642bc7ea83f503f6420493083991589256e7218ded1c6a5ec436e86af00c2201455c86ff05e6260c71e918107ea4bd41cc8e2e90ab02cc43d813705d21a041408329090a0c9c12f88552fea4a64b8986dd0d5e4edc40286ff1306460467c8395073242144d2935d2c4a032c67348559c8637b471a8e470d5e018440282f702551a06194848504be405c8c7849d890a5c44030976d0dba201409586ff0e865bfc4c19703292e46041fa92f507324032174c13701660ca4242832710f6097c171979f05020ba48378e451d92426c02e88050d0243343c890c1095612748a2468185d62ae40658b5e85d31a0409b80b30652121443d979f0dba0b8c140825f0d5e0ba437f898323021c1467c82b7073a52c43868ae8856f0adc75847059bca0ae4714468181660ca424281372dae075443d979f0dba0b8c140825f0d0241bc78c8e451d92)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2f7c9fe8be0816700b43ca95be811347947024057a39a5ec2016c02d016602248af8329090a015cb07897b29f6527406ed2610305015e01680b304f609f412f808922be015c81290c72136391406e90cd00665db436d880503aa1bfc4c18985121a22f4b9a835b2a620d741b490831ed60c4c3d28c3d2b5242c41ca83df106e10ba02bc0b3005a09f43cd8329090a02248af82ff01ee3b7402b867b062a600c8ba84350ad607fc07192eb21c2405c8c79703100a20dc652405781660224016832901ee0e5413e879b090a09ec12f915f03fa438480b918f1c721abc36d88050dfe261c481825325d6015a129cad507b648948f241fd8166022417f802d06523b7413d827d29da049c07192610aea07ecb2f93211c0903de0168329090a02cc044915f05fe03dcb7a86f304ba006443682a92452060e0fd937281ef00b419480890166265417f848504f609f412f915f01ee097443690e12e22405c8c78e390d5e1b6c40286ff130a22f465e94e505f25c0c5d7831301964034749835d2ca503de04480b305fe00b4194848522be1a5c3799403029a4e7c02bc1ff26e500b601680b30112457c17f81832c1e5e743788415294a0c5c18f87911d92096472285291e32534402b807101ba18cc07b81e8830700b486680b30112457c8128dbf1b820bfc19582b3058a060c863879b0db615bc72281fd00ce34cc34386f50de603747038181093e4c7400884c70562027c0d3917481bb07ec7eb402d816602248af82ff005a5e74a528550805b037404482c50166457c17f8183005a01dc129922b0ec9094e03b825301120b140c182b30166457c17f854b05da5b3400c83aa85db01dc04482c5030602cc8af876484a7022416281830166457c17f899d0ec900b604480dd058a060c05982ff03fa00b418a918524561a5cb839175076607fa016c0dd01120b140c181fd056602cc8af82ff005a34cc12c8de51c2a332c7238e43001e006403980712d9a0bb446288650e7211442769655029a1b448c687eb124500b606e8089058a060c0fe82b30166457c17f86970dea094c1cb802d0136025c24f82451e8900b6008802d00920114158926103f63e047ec8e7d1fa21ca427e8b470d09127e04b83b3a5d605321cbc54b01ba02241628183056602cc8af82ff07561d92176c08901ba0b140c180b322be5cc4bba41fd816602248af82ff1ad6348412a899d1996391c6638ded00e2569450882f91c7a4c7c0ff86052e623b420c1c0b301120bfc10591512c121e6468e854b001e006ca31877b1c82391c6f697b101eb14b456740dd811202cc17f832a813b011c03394f32e9a026a044c09d20de02cc04482e304ee07f486380dd064a03d420a831f1ae21e4472290c1239a12acb12887b0fd6141c40b40f581ba0c9404e80b301120b8c83781fd218e36fc6e082770f3603d472281831ad6127c97584d6844f09cc84d40f580ce53cc02386270135037604e80b301120b8c83781fd218e09dc8a680f5082a1e4472290c10956037207ac0b301120b8c13b832b013a41bc866872f090a02cc04482e303fa431c76480a705ca0c1c18496d70d7652c478c81d51c8a26dc02c810f01ea267a0fecec904ee45443c787991e324334860811103fa0acc19296aa83fb1e6413b8485229a5b1c29095211531027611380b301120b8c13b809d06161bc412c80731ae20c7c20a878f0f22473455c962512b61fe43f392eb102e141c3ba88a503fe2e840fe4227844e02cc04482e3013a1054714872d082a09dc18f8ded198e332c6f282b306161bc412c807100e635c43c787911c865ec472086af157213ec176874f1c7a26441d988791c6a1774b6e880500762b542838e3e844f02cc04482e304ee02741858415090a4534a7e979f0e0a5c5425480dd8f225b1c29084d118f9027604e807710320374059808905c609dc10583250f36060c8c28d6b0d360e5c113849f2d064bac0ff8a8b2576452408592af2f3239f42b58ba10a0e283c7e8449f864a02cc04482e304ee538c0a6827312c656321cbc70f2e8d089e86488552e6d060e3cd82e30166082c2a584bb0d021c3c24f93950fce45243188635044e02fc0c1881727ca141c1cb857a893f12ec24f85508e1f32f49ca870f11051a06a71849f2e8d12ee7638f172e5e043c55c449f84e6502a04ec81901ba02cc04482e304ee0c943cd868100ce53cc023809b013a127c690860302f212ec3798ff513011a0640c832505660374059808905c609dc7218de5123235ac34092eb155d1a0634097469233391c54d96e111be2ae44328b5f019a1ce243dc4d1239a5b1c2908ad890330374242808901660b8c13b979f0d761c1419596d70612568c2a88273056d1aee13b820b00ce549c3ea868d0da634cc40884410299037604482e301661bac06e83251032127c35d4819816645442a5808904161e643bdd1cd10f51aee059915101ba0224b7083250f325ec455c40dd81120b8c059915104ee12148a68dd90e0a1e64b638521239a2b32044c0890652037226bc1ff1fad037606e808920de0b4c81282b301660c9426b878f0de210543c8831f218e096472290c11e32015c523803304e212ac0898dc889af0c941699025056636fc6e080b3219a135c863879b0db615bc72293fb2f12189e6998d2102f2131c45f456f84e22b743fc94e289af) (q (ReplayFast.packedGroup 6 0x4cc0a08f2f193d267e62f83c717bd26762f38141032526462f38ddf02822c724c7d259192d261e32797d2806f00dc743498398920f0c630498181da2eca4bdd5e321b9258e0c39129078e319a39bc57f0c8e050439b81cd05c2228c4538911221a13649f38eee92b7334407382cd267124665e183d1176124360da8bb4884b109466f48ef973633ec5ed485590aa336c6344855986e2152441d55f270521ee59b8865178921e6a7d945090cb05ac0da86470282480c91a4861a7ae318242acced176521360a0864d037226a496a816d00f6317240cc8cb190d1cde39b92668ef70d1c1dc476586ee0ee23a7c58718ed1ce65c08c9d028219442bb864d082631dc3ac81b90e6e227a313c1f30c4d036627180d904791cde45388ad221a4e92379c7b52c0a371422f95e7190d1b6632188608d87192464546bb917e5be234bcb791f762dda31ad129163115be2b78de28c4f17fc984456f9c76389a29dc13516f9144e654855d195d142e56a8c850aba323a26bc557192d12ee5bd8a970aa62de21cbd4f9185d0c5618a807900fa2cfa18acadf00fe2a32059d6a51619015e554926b155900b601680b300ae01b48a88309062a09ec20a8d331a421bd43cb83970882381c0a644418612042cc0480b90a850c56059805722a20c5422084bb2e62538a25dc0b300ae1104b7c802d061235ac3cb878b062a45443b293951c0e18c4a63810a888300b43c58797062a015ca6780b3061201b4194848509760534ba39625088256ac703825d0d1a1bd426b4441898e52f408a844089770ca424280b3005a1e5c3c5831500ae533c8a8831325b65f8c26b84bb2cbe094c38694f689af1e5c3c583092f46142c9a1875a8977131c39c82f88883547c3b98ea50e1a0bbc17643158166015c184802d05aa09dc19541fdaea2189a02bc0b3005a0c5402b806704f61054ae58d331a42347437a832b0f2e0b1c1cb94e303fa5d1a1cbd2eb013e135c04b41fd8de65cbc137940a80af0c5401683970f2e015cb128397062a00b43cb844100af07f402b4441816600b425d8315072e1104b5a89a1272a208c3ca854b04160cac55c82b305aa3f14b7086f32e5e1b642b744418f2a1e5c3fc844100ae144c16784eb05b65cc45e696e10d86540c12c849f8d1a1a5a220c7950f2e2ac4547832b05660b1c16a853b2e5e09c43794397862a02cc016825f04fa12ec1cb83290f2e5d1cb1280570a260b3cb70940b100a11021cbc4bb0a9602cc13e820b005a0c4c24f93952d7e249c31a824b0b920e5a24fc02d0f2e02cc13e92db09760c5465e8737093e0b3c51096e12e5e12a435d449f805a1e5c24f4739895652f2289cf171c86044c85f44418d86038a18ac0b30616082c289827b0a96019c220802d0f2e053418a870f013e025c300804925b61332289c0b30616152c183820b005a144c16d83270e72053422094870eaa540a39cc02d0a260c9c2758797062a02cc183830b2fde5da4c0e87390a321344ba8965e8e7300b4aeb851381660c2c17f8307062a00b43cb8327064a015c2429625303a2ac439c914d09a2597cba890bf0a2608aa39cc05705f252f426382ed2a3e09c425588371de62b84296926b15d51c3e03392eb0c0a2e2412d47058372393a34bc6970eb51bce8138ef305e24012361c4ed0a3204dc35dd0bb1e260bc4834469b9dfa0ad477944c7898e3792344ce151bea0d8c7174469806a11a2343d52318951a0659983cb18c919eead38bc08c4f42fc7208513895242d2283c09f2b32135e30080490999131e71482b51c2902ce05984bb8f1600b2217c4a30e010f6e066943e846b01a426640f788b611749d540b3846a00b407b83d50d9e02ca1ead4cf0a961cec106923f290e25641ea40b3816603dc01694cf0a960b1c11a873b041a1e5c19387452fea23bcb7a854715fe171c2eb923f2baa5f32059c02d01ee0b1c05994568597365c7b14235805a1e5c6e880f7299e0f6cae582cb0d9e0c5439d820d085e0c9ca01819b00ae00445508235242e59249f7442f805a1e5c07b94cf07b6572c275849e87b700b43cb8dd101ee533c1ed87590eaa1cec106842f064e0534a01819b242e0064008939f2f2a127e02b8bae885f02cc2a843db805a03dc39d82c70eb60c4c0a643b38162491218ac795005903de18a80f7005a0ecc3ca87971ba22c2a1d9c3b3064e5c9c65e43b381ee00b4ae582d504221e548a6879709a2597c2a88fa52f42385c25490be875739bc76185911d990c5e4028a9e862b0c5407b8317005a1e5c16a86cf1ba20824195830d290e053218bc02d01ee0c5c3cb95cb00ae589218bc4eb062b0c9c28940f7805a1e5c6e8879501ee0eac18b831501ee0c9c78843ab862a03dc19386892e8d0c5601687971ba21e5407b83271e365d1c18b8314872f07fc0f443178fce0a2418988171f92304218acf1b19790c4e36586c285f3408c76382b520d90bb680e9067056a3b02129c9d11cf907f616d832a81ef00b43cb879503fa03dcbc5934f179903de07b81fd005a0cac3ab875904a62f94553855f17bd094e01687971ba21e5478897650d121c3451783a283fb03dc18680b32fdd03de01687950f2e07f477b8ef31e2a3c5c1328be501ee2a9a0fec02d0f2e1e540598f1b17ca2a9c07b904b204241ac85f80610d6a04ac42690c30e5e4cc207bc55f0ab2) (ReplayFast.packedGroup 6 0x10b45b38b5f25d61b8c3f58179227a093c3844c11881634fc2428b77142645fc9e84bcf969625ac9c48e7323ce2dd45bb8b7b16ce104474497f716bd12d63718179096a0e14be74b91af6e2e4489e48538816038c24280cf1d9e3b4c1f38853277e4e3c1c74b3faefe189c59f8bfe972317f432f87eb02f23e445c84b878aba154c5c348a18bde2284b1e49e39ac644cc5de471b952e061c5a386f30bfa11ec38d84111cf22df45c1857f0bce196c69f8b770aba01ec23084b516ce562c3f1816d179e2dec739857113c607d49f4844893c7392c99790d0896b1fac40b88130df21eb425a471b830e2d1c3798b830c921c6c5b18c1103ea163c5a593891ce62fec5bb89e316f53046324871b16c6105c40e89fb13fa061c23d8c1116fa4c0c327854d0af215c45bb8ae716f601ec61a8b670fd606ce9ff8c0b0f8206ca61ac4890bde196c3f1816d24663a2444b8b5f2516255421c92fd106e3332608cb6311fa2d9c2ca8b5700f20f34b8d471b88f6102c0718485019e34fc5bb855d0bde01ec38d8b7b0ae24c0c745846116f91c6e36c913316fa117c8b141b3886a16142fe81c30cbe06040d983f3064a4a322cac7eb0bfa165440b881307e61c6ca0c96d50c9e39fa5f5cd3f0de52e863f585dd1a6e01bc1df8ce109321a34a0c4b9188664ce25bac53725a6189c031838526ba35225a3c47b16f12cfe1c284c910212c76069937c857b16340a082bc94ff1d3453f46f38de659c2586c1610fa6333a585d39d159d2c0624491829233136c92d42e182823d04a1e882f05c23cfa379c47b12321bcc5c08c8f16024c0c58881f3178616b42b88c969603329440e865b1702323c3258c9d0afe2c045e185ad036a325c95e88ed114622a4633912b1222222cbea84d9185e327464785ff0ae25514afd8c8501d22fd4b37946696032e04bbf853701d215e42b88c85192e11849fa917f2fb91bce48c8849170611ec64886f3193e4c0c58881f3178a16b457fc57119311bce5c1847b192203343798bc52efe15e42b88c8728623262379cb830bfe16b40da8c990ae219c430f8c99019a4af445388a9221a222c7dd86f32b9e01dcbe24aef88f63244bbf85370c4e15e42b880e900ee321c7d08c9895d7068cb234ae9819a228c49881c92bb25f72570cc8b188e32d45dd4ad9836a23b214cd5970531246656c8ca5123231dc4108b3508f6323c5c080cd03724af445188a7115222b4886888b15c2142c6428b1500f614ec9818b350bde11ec6478b810c9610442b88c972e3244cc1c295da95c32e0432d8b3515c2481429d4ae1819a192c2bf8eef0c324e7422f84ef192e43e49a995e695bf4e7449897dc95bb0f446894a838ae23a2a510c07b2bc92706a9691ed08be04cc541963c92332b6459a847b191e2e0406689c10816313c48c813f190a072491e88a70c9e44348d1853a9383329440e8c8f1702033432584850e9a1e9c29d93030a9a15c464b8a212e3224dc3d689c110611e9e2428c8f170203345338a69166a197c0a08bf50392321445388a90bf648f49c4910d126e187430f86210c4607d47778a2121e6117cc03848f0d7a46c40f181e729f61774b4487a7081124660668c4f027e0724454888b114e226c2f7807b1c16519c99a943f02d603a4633926112312b6654d847b0be22124577864d1922033455d853b260615342b885791932321cb8c807b2266117ca83838518a20f44a1f4abb82825bb449e4ab18fd605e41dd4aafa40e4d54959410d8cba05bc3ee810d180d2aa60dd8b72954312242f6865d02de1f7473d933a88f74f6423d4a9b90922cda54cc13517212a3e59b884916692a362ab80ed1e4e398c15c8efe8497092c608447ba36e11ea545cc5d188a32040b683c31cad2a0e948819093231eb4a8c4829836a05ac4c84737891201ec2ab8ee288f711ec890847b0ca215cca158577244607d498185c70bbe4d7c29d91f9082603644148b81166a31dc64b81b9103e196439b482988261d6429d857f082207d4276873910522a14508cd7f158d20a63da864505660d6c2bf882916562cbc5948b130ad219642ab84890372207c0778b231ca61f7420d814514223ca479383790706565c7858f031dea0ac41cd86851dfe1ccc4ae4a119a9e5ba4725832900fa58a2414c93d249e35fc4a5861518da31c4610928b20ed1ce65bb8af5152e2dec03d856916ce05b43ee945c8ad3381c45294db24b911ee32f865114222dd42e088250ad219dc0fa85c52232040408194b30e7a3f8c981853b1a9a1dc439c8b8314da329459b8d7f18f220a423d4739942220943b88d4d0cbe19445ba85c10ad219dc0fa85c52232040408194b30e7a3f8c39c882908f6288e4248a6688f7137c91395f3228611ecb3d82d7276928462bb93030a76284439c8b83194a2cdc6bf8c788e7315dc981865b2b8e212439c8b34942315dc981853b285607d42b98a1117062b5c6528b37190e326432387b5249e24f40a0807b0aae12249838615129605b49458c691e5a14c2508c577260614eca1581f5244615cc577967110922cd46428c970282155c5418c8500f6102c51184851422319a541d55f0fa605847ba4a7982da2742511c43506865682510cc8f1426325a361c6450d8501962f991f501320194034911c942305b406589d0941f033463749d18bce050458e81c89343))) (q (ReplayFast.packedGroup 6 0x1bcc23d8005192202842088c51020e2f1469f8c8715ae06d42d68c99206a57f464f410798a2041cbbf8537248603a43278c9f028e06dc643859d12964a2c9fa8afe836f15e4bbf4107966e04fc0db8c9f26062b5c08388a71152226c4458579190e17bc03d933528ce3cb463441b7966e04fc8d18953115a041e93e8ad681430774002847b19221bcc2fe8107193e02840db8d3f190e2b5c2308bc5036a12d495e855d18d2228c454816f225624dc9ea97ff0b0e21520dbcbc5036a17f459b887b134233cc71b87ad190e204c40887eb0e4631a41e38be8820f1f2c25f871a814311ec0ee800519221bcc73c8ad7193e2bbc59b814117ea2fac64340058142077400286f3082e104423d8d3f054206dc1a783db260615c4258881d020e2b145658acf1d120c9455c4107903a31649818571019a09fc08381c9114644ac1b185ad10c10d8e981857117662ef45dc8e89064a2eb2083c0cd0266541c30588ff22e2003c0088013020e53241928b931cb60d8c72c44b1a5be4c0a1edc81b0f610d3e69f858d10360d3c2818aa2869f140c1a7814717610d3e5fa8503177106de23d8417054207d42c78e73036e0d065df82e1aa522b420dbc47b082e0a8469f81b71f220b845518a852ac620a2170c58f02c207d420b847b0c9a03341a087090f5a0b82150cd3f159a31f46238bbb036a40d464593030ae232245578325184d09fe62481b38b5a2ec2050c00508221bcc050977f0a6e490c0f997f70af215c4327936e8143001405081dd08f62fac0d981b708f606cc20b82b30cb609fc9818b9f15ce15342b882a1069e2a14562860915810d3e1a78b23165e2074744832516250d3e066865b0bde01ec65b834f0fc605b41b98983287e31221b9d24115d10d3e03d80cd187604fc09042a184fe2b2c5958c4518ba31fc066813f07860724b8c943f114e22a43d6807911ea24dc1b984b12fb909fe6318c4b16622b4464083c300f60f6a0dbc2bd0b1a59e45fa8b2b188a1ef454541b38cb631f46238b2d18be17bc3f19423266a05b447e8613112e322c4aa9303091206da050c6f303ba105c20885fd08f61fac21a926125a2165483e81812c8603a4050827f05420d3c32781b2869f312c5988ad115122f8c06683cd287d0a8621a81810fd6590c2fe907d25a2498432f858d057a05847f082a1174217742b893e9281e456c338931d0c420efc1a78fc523c61e6c38986aa8543027c65d8d2d2a1e1184595427f8c9a2b3463e8c47165a2f7c03d813f04420f340c886152e36225c645928b26065f840dbc5711911028621a81810fd649840e185fd0cbe48f42bc871d0c3a1884327880f014247ecb0182a108120d3ca0c96a70d1e0c943c2879a800b07743798005036e09fc4c3847b1a7e1ec4429899f0a0720740da857f0cb6140c3f1816f085623b49eb8acb116222cc2f18d93141224b456784d9090e4e1a281c1b5158a317406692bd08c2157445388a9221a24dc6e2882f0a05267e23d8d3f130e1ec4429864d154634fc5dc855d0bc611eca9f89871ac62fd4099899f0f5a37144a8910d126e4d34925499f954634fc5dc855d130e358c9ae927b173644e403e8e2b1506278a429c57f0cb619345668c7d18be2eec2f1881d0fc64f5c0b781b508564c2c4589465090e255c9c88c8884ff1bcc59f8b74836f00140ee86f304fe06da38dc7cb0e351eee215948c836f163c23d81f527121ec40db8afd16462a1456c8b2c8f632efc5688c8b15b2318a38dc5fd08f6193c65f44bfa60654b425f881084ff001423d81dd0c9a1bcc2fe8e7917d609fc59589e513ce2cc45428b2d08c2178c066855d06821c7c9ae87ad0f92205c9e68b2f0ae234e21a0cb2b165a2a142ae8b310bc6118404f8b0300fa44cc59785711bd24e9c726427f9cf211ec2fe81b719162b446318c81103a09fc5f1871f26ba1f2440b83410ae2324c744832718550d0652d8a5f1a72324c19384cb185509fe2f7816d0fc6196c3f090ed112e22646158def27d24af46498613248106de23d81b70f5a06f62cb8953115a050488781c903725484242840b141e2b1a0dbc1411cf20d6c23d935d013e543c4088bcb037a0ddc1c0950f028206dc13f8bf51caa2a9c1e38ac484ff2b2c62e80cd14f106de0a0864d18be267c95b8e2d1c261ec43dd81b6837b37cc6fb899f08c231741e38bdc836f4b540c881b7037222641a08def11d6072445d95211aed001637985fd0fd6205c4098379070a00140bc8eb71af60eec13f80671496314a002c6f3037a0012384c59719e605044a9953f2dd500160fa93170fd617f400241bd8de61fac2fe881306f21fac0c083b9087e17f440b865f1f224ce430e81bc83330f1c03f89c92802066227fc4db0912153c4aa893109fd1b662f186d8849f178c03e86d883bb2e0c54b871b168e1bcc2fe847b103a2bd45e781d503ba10445b9956f1cf22df469f8b770aba246423084b516f6112c2b8847d21a1077640e8bcf0cb617f40ee85711a7e4c0c3388b7716fa187430f857f0bc61c245b1824f17221ef45b38dc50fc605bc4a589c712aa20e424395d28e132ddc9818b7d08c215742fe847b096a214c2158b6683bb20745e785fd0cbe2decab58c111a7e2ddc9e889451172093c5bd81dd2d9205a40b7876116ce2d7c97586e30fd610cc38983bd2daa34da127c4190856) (q (ReplayFast.packedGroup 6 0x102c00291210532031c1b98bbd176a54fc551855301e22efc0ac95072852117cb0b40f18372136c32c857f020e495a063c299000a44840fb81bb037a14ec902858f018e27945978b2b150a1df45748b1301a34a2ca8640c7800a51148f892050376038c242840b2242031c63f8c71159e31840dc9796818f00140dd80e3090a4814a2291f126061534326840b018e5c641c2950708be43f449a893b113622b4a148c5b18da4fac56340c789b6196400281bb2242038c2429205288a47c42f893030a9a193c23d955916221934205835b03ee031c06880cd158e27544eb89d3158a2b2c0dc881f0efa1f741e5816d09122ae44ae841b0b0635646d591ef1a2e03c442888bb043a587c231874b21e906f614c81bb01c61214326840b000a44842bf858d0bca06f4597954d1652196426d881f020e12d6451894b1376164c41884fd285106f60dd847b0f6a06f214cc0e3090a11ec5dd8299165a0dcebbf857909690a660dd847b01c612142058c6f037200148908c8914a207dc9278c8b288a1df490291f1184e31f45668b9d18bd09fe0c3858d1619038e071867283a3448413f8ac081c70acc2098299037612fc06982b3000a448423d93ed03a20dcc96780e302162e4c1cd874d1cce140c2b197628a07545c56a437393ca0f6c59a41d18532001423d81870b0e074454c8a5b07b507460c3800527da0a6425f82b3224206ec23d814106e60e6c0da8cf303a21eb445195432256325c90d8c2e8737286c1ed8bc286e75f6c3d38ad485330acc209853f037612fc06982b3000a448423d93ed05320dcc0ea874d01c6042c5c98e6705c24c0c3c98fe686e712fc29f8299000a4fb4413929b0376034c159912108f6197c2ca8bb3177a2bf45df87dd0cb217fc3279445240a3a54551810b1726396c72e8bb919b20e6c4038372853300149f687f90376034c159912108f6163428181d50e9a1ed4071810b1726399c14c8e688a074fb415991210b2a2ef4a188bb901c62a8c0858b930af2140a2cad2cf207a48a45978a8501d21d740dbc553036d14fe1598413030e1fe425f81bb000a11ec2c3853b01a62aea25fc2b30376001423d8a5108260f6c94d8c8f18be14fc59684bf1916161e32794468a7f4fb461392cf159a2eec1a78c12897f4a6c9188c5e87b7001489081f7203106ee54b84bf07b611ec00281bb082200a489093ed16f214fc549816f17022dec3f385868a7f00140dd841108f614fc5a5458789b6560a1edc47b000a06ec208853f253600a45b58b4916e22bec94f83e716ba03ac9ca875d0fce17f432489f713f244849448b6d0f5a482426d855324f24d5cb8e833716de252c4dd85b30c2e0f6c2c9453fa5364b3cbed853f21ba2be45b28b710c9e05b48748a98897f06ec2088a970376105c002929b0ff211ec89093ed16f212fc0858b4b16c22d8c5b38b7b16be1f740b787b70aa6109c2c38b770bda1224b6593d08b0f15e490287d31e5112fe00293ed224206ec9af843d27a652bc1618fe48963109cb65449988c2190c58041bb83762c442588b47000a11ec890938909322df425f86430afe2e045bd8b732f861a5a25fc40b152e2e045bb8b7b090a033ca184499a3b200120ddc005224207dc2588b47097e182454981bb0bfa5d8c4788c010e3e273c4ff8a07140a27cc03e8fa0837712c400291210c12165425f8b47093215343248a930cba2a5c5af8b7716f62dcc21084db091257e498a881f037657c224cc4b103aa07d42ff80052242182454984bf168e19c42c386210c3a17fc00291210cbe1fcc0bc95cd2a2634dc3b78499077601a41bb93928c1323cc2cac4bf000a44840fb84b103aa11ec413840b27da07d4071810b0bfe1654bb1939518021e1c3c6820d139e27fc5028a8d13e91656258800522424fb4549929b097e2d1c2c3cb81152e2d9c5bb8b7b170e2a8225fd23d0c42001490285790bf6448425881d5168e11ec25f88f3021607d4209817d2c66111c65688430b0e2a4c7918f2109ee13ec4178f1f1cc2564479245878ed2175c3ab878712d235820bed23d0c4618742fd80050fe605e4a89817d2a9e161c8e582c305ae37522c3c17902aa024c0d744bf800a15e489084b103aa2d1c23d840b27da038c085956b152e2dec25f84848a07154c73144bf8aa6033c73144b1896200148ec84b116222d1c002847b22424e2425f8b5316aa2d445a68b4f0bca3eeca18894b12a24a2c49493f52c7a043c54844bf800a27ac2099805271244845888b47096a2e0457a8b6716fa55a45bd8b7702da1f744f444b5800a448414985370c4e018c08483292e8912c625880050bfa27f44fd8c00896312c44b58b4b168e19240028413152e2bd45c085f1096a2d9c3ee816d097e1884327866b0cda2df4ab4857f224249fc5bd8b5f0e721964280807700f258fc447450181de154c94784dc897f2bd45b3816d17020f2c54b8af513f627f4890923d16f62ddc03d92391142225c230928b0a764fd43be80ef16bd12d62b480048963001425885fd2fb627c44f78c00896311ec20580e3000a4a6c5a3896b152e2bd42428b4b17022d9c06797050a7e0f2c7f2864f06f255a475f43db89fa20c21b1c0d303924d9c55b434f93322902150c1c92202468a083c81f020d07764a886150a0106de509917f116d041e0dc89108143440495e400583ba) (ReplayFast.packedGroup 6 0x2022006c005083609d4646881f0c9a29845328a630936415464a80ef03be23944738def0e0e26f447d94290b2620c40b8800c83bf15d43ac82fd05f61d74145879b05ae077a13ac57f0372207c32692bd1146229c45688f7221a27141d48593106216e4279810681a30f243fc884f000a2b4c0718485081631d41b98b7f0bf205640688c830df601f41bb8275191a234c90589b329a50346002884f06821fe461680e3090a102c63a841b0fba2b4c5bf81b9103e193446587ab257a228c47b83a90b7216dc9ce810701a232521bbc1b914064af21bac9b311a609d21b9c84f0ff200140718485081631d41a08c2d16660dcc5e08ddb02d622cc44d8ad3253a0ca45f24373800a1fe44278b3301c612142058c75068230b456981ff300a319434087dd083605b41ba8c8327d60dcc44b4375800a31940b68c2d081631d420d87dd0ff22dfc0dc924f1936232c3d592bd11460dce47b83a9065256f20cad20303290d063fc832f81c64da215fc28d0e9a033c15f88e111c6241449c97670c2a5e9210ed2f11346156410e42e18afe19144ab4299a92a36242ed96f481c7038c0028ce683bf10c438a84a682fb05b43ee856681c70acc002864d0826038c650817d17862b5449580cb01d2077a13fc5590ac2087664b90551909077e914875d0eea325c2ac811d1fd222142d8933c83a303a4b428c9682fb0acc209817d24ea038c63393ed185e59944588def14822b52071c84f0566104c0e8817d24ea001456980cb18ca299441381c3087a5eb449582b327da34ac8789705185a05fc3ae87751fca3254197837906ee0dd49418c8d01c61d5464d8c7b182a1ed41ce8ea083a3213c159841302fa49d40028c65000a2f040da8ad31482228c895929527da30b20dec15901c505f61598413000a05f40de9265178506f60be82b308264a6c633864d036a00146508b350bd629a4533882727da30bcb328a95084e22c4a4691271bde2a6409996230b0a323c32988cb01c63214695855507d6263a0ddd2e9190905f642782b308260014599882707be20cc0ff8ad3234206d452088a3114e44ac44d94092656563c20c80e91866325497496cf19064fac632410d88ae21ca079c5f51f39038e329847681a313644d540c78c422c6a002c1bb000a031c0719121090a0344079810d02fa07441a09303037a140c3c8914883a3074489081df0a062bec5f68419172606d495189991291077e8908bc3177a2a8c8a48bed0eba4a0c5d6417d821a031c06880f3000a44840dd847b19122b345dd8c8f01da06d457d914917da5afc20884190eba309c5ef929b03b623a462f410d818e034407980050376038c242912108f604340be8341240a06f4208912125364fb45c981df159e2b2c5628ab90bda12249fa816f0fba12c20efc1b50b5a4af46308c292afe228a0ded20522422ef45518bb915d24a2c9fa8325172505f6014912119122b345dd8ae101da06d498192050a9a31f458d8aa10fe6317a086c0c701a203cc00281bb08f6163457081d1028e4a144a988ad196a54fc0e440f3800a4b3c20840d1818e06ec002810d0c9603440be858f01e62a645988bbf18964fcc57d40f3837605f42c780d1021a031c0029121037a17f457d8bed0832104494d92a50f5a087457e81d1165e2c8c58981b502de03ccbc981de843b33cc5d888fd176506f65e18b352abe33ca0bec0d1021a06ec00280c7005211ec32f885b037a2cd40be897b153217cc327920521b2321456a8ae7246d06f600280c72fb61042068c005018e11ec3fc80d10a76161c20840d18ff204340dd80c7000a05f406881b5076e0742068c0050376031c3fc817d1762034457e417d8b1a0af4014885b12f6220a086c0c7000a06ec23d8c47165a043464787e715f6106420883e326be2eea086c47b165a00148908c89018e00a40868c8b240a163c63e885b24fe2b3462f8b9d184d0436063847b188e03463fc827e818f038c0029121037611ec242840b018e5d8c47883db0df21c745288a4d1486295452d848908c2153c2f181b9103e364c49284ac818f11ec0dd80052242031c64780d10a060e6a068c1bb08f6031c64780052242325c26d865901c612142058c7714ce19340fb8373166a043454c92050efa321456a8c2f01a22ba2086c81f037215fc30c88ad1bbd031e23d81bb01c612142058005224207dc06381d5037a17fc086817d05c22c443278159240a2bac448860b1d6e00541d18325088d05f600281bb018e038c242847b081606f408681b50c9a44840be821d18fe2b3c050c0a11f7508762bf84db0b5a2b1c56593c912963eea0bec0050376031c071848508f6102c0de87b50b1a17fc0ea91210af248f447986211726042c0be9633195a111c2eb87ed1e4a1f3c38a947c821b00142ff80e3090a102c890847b191231bc566810d19162c443278159240a2bac63e8eb70bda3cd462f410d837611ec002912119122b3407680e3090a102c63785ff036a17943da8e530266043463e8f350aae317c3f98eb7145601dcaf0410d8bca15fc0dd847b000a44846448acd01da038c242840b18de207c32e81d50c9a15e44798c27021605f42108c5f088e04346fd852b1e4106f60ea864d2242163c09a857f0bca06f47f88b2f16521ed426d881f279212d20dec1b501e3493c59640c788f606ec07184850c9a)))) (q (q (ReplayFast.packedGroup 6 0xd142ac856101d25472064c005001a0534006884b01862cdc00281ff22ea31a40b68b830816121456b863f0192327c3e5935d17d20f1c3b185af10323242064cad701963f1c4e88c9100ee01ec30d8c870e3e15d4bf140c3909601fc0068c7880ff0034002814d043a212c006807f1ef6327a03fc00d109608745c1860515ae01fc63481b907be104c0f2863f0cae0d6c2bf92cd19221d6406182e5083611245c4832904ae2fa411c905305860b5c168882f20663a747fd873101921a12061c325186101fe0dc8a6b14de18fc32b87eb1ffe327c2bf85e1259a535c37c871f0e3a2fa464389a30ac201f44b6896f12e252640838def137a244c06180c9039a01fc7f984b302721cac2458862843b0034002814d0672212c0068b370bd62e0c56b8cef19221d6400281ff04524d7430d8e11013e4674192800d17060874114c7ad0f96546464f421d801a31a40028cbd08360f7c224816d170612849ae8551078e08e44d48c9f0b0a17dc1f241e585660ce20efc3830702204493d8dd9227107460e8806302aa4a5a0ecc7ef0ef50746a6b8811070a4e8a0e7c005178106ee0028485081631d208fc6e325d61fac1c2837922720eec525851481c704cc64d97ed191903462058c78804b05e46bd837906410036012800d000a03446508a6314ca4572068c025001a001408f8a5d01a218fc5c080e3178606ec6178ad503f6074c0948c85026621720ddd42f023d038e012811f14ba038c2b48484823f0094002811f0c0a5afc3f392ad232e0e140dd8e03002a005c8ae41bb8fce465cb5f860502ea47fc0d7915d003a005404d411f801a00140718a6714d2319c0688b81090a0f7c08f8bc302de301c20e81d9116204cc4838947065a4da422383a30d1a08a41c783290d8a07ec5f382571715047e06883df01c612140068c67004a05d41978c2f0836073c0ef8ad506522f9c11c81e505ae0b6408f8c8f019a4d946778e751d3a325c2f491ef0375047e5348a670cc6047c64286030aea41548858af10a42325cacb86d10972156491f8d72823f32c42b0807d12f2223408f97d903a107966908257035e17e45d341cf8372056464e8ad5259a073c13f8c8e83bf319c617841b02ea06e456a82d1071e0cb44a389091216222c4ba88ab19624af46428c8f20aa442c64b80770ab25f620e7c13302b2227c64e8def29fd05c601e82950d090516711882f1c49035e3f386110f864eca068c00d01c61d3a060c20f041a3f9452140ab841a5044882407f903e4584418402582e2003400280ab004a32845318a6516661eccbcc80d70f5a077c64d402581561fcc0b8800d004a030494d91972f32035c5b98b2917b62ed4639807f18d9030694d8c76804b02ac00683df082600943f98b3515ea50bc2b4919716262bf459581d31509009631f80ab0fe605c40a2942f232e5e6406b8025039e1eb43e187c9018227ec5af8b4b16ee3004a3a89bf0aaa156c2e2854d16f61f645bc40c181a2546406092fa839f5e643c040c1ac5e0302068c96d12de44ac6f780d1177e376c61541458c7e195c0068b81028a32742bf80d11146229c6f78107221a25bc77792fb09de323c10e8ad4828b00342f5863f015600140a28bc3285e30bc6ed912b12da073c64288cb0f5618f456a41cf93462b520a2c3df082615a4055407f80fe20a206bc0d724b904362c285f72639035e703831f114902ae0b881e50156035c0028bc118ca2ccc5f283c716fe21944788c9a81af001405581e501ae5f6c63a40d7800a02ac6328b3302e22f941e381e50fce23c48cb8c9b15a621345bf40ab83ca1f9c0b8824b16462bd4478919716622cac2f0827515fa02ac9f696b516261dd454a8555165d02ae57a81b502de178431f865708262ca4159881f180e10746bc88b103b229246f782e1028a15542ad8561039e02ac399810d01ad09d659885e115ea1f9c9af8c0316522c4c13a8b2d19de2a1213acb2b16062bd400281ff013e2a14658856100fa25e4704888d0ad65f64597424b83ca1f9c0b8863f11e2465c17d824b16ce2d5ca1d82fd16ed092e17d863f0fce09d414583352d6a4d643ba84190496318ca468bb28497092c1e3816d176e48645dc855517790cd65da8c5b18e60f1c432428b97b62e6c5f18dcd26b109d617d87e7000a0f7c24a8275051650846318dcd17650bee31f82fb16ee2d9c5ab816d05fb0f1c2d78a9685f71f9c9af8c030c7e09d46368c5b17b65a6c2b08ac684eb06e413a828b18c6317486f8def12de32c4562428b8c7e05b41e389a90497092c060427583722f345f18a2717aa289420d8141221e2ff43d6832d2321092e9d68c8083cb05c400680051942038c59a8c6717ce121431f816d12c6102c5c08c7713522a640f28c8511961eac3b18ad483cb05b42d78ad483bf2f046798b7e82e305c43f381df03ca1c7c9ae9197124e1f0c3e4878328ea25649ca8a45049507960b887e726be28a20efc3df145105c6071818a81a306e486f400d800a1fe442780e3090a2dfc326840b18ea0d04616837315a600340bc8569178207ec60780eb2f9604a445a80cd0266222c64681ad03521714301807727b645cc08f400d8ff2038c24283290ff200144278c650fba0d04071848515a62dfc2058c750372207c61695bd17ca0f240f2833501a2326c3da85e5001a320c37d807d06ea) (q (ReplayFast.packedGroup 6 0x18ca718ed501ce09ac74f434587d605d433381d9026210f4495929b27da4d7c91485c70fda1dd49e983a91a320d547f28b4500c606ba192c0930cce58920ecc09308f2213c63b417182aa0e4a049c17103b25f6c536809283cb1f2419541d98cce102a0b8c83302630f6c0494101868607640b840938cce0534333802d05fa0c944258ad724be0fac30281750cce024c7b48131020259fa098c66701263da42c28cbd10962b5c92f83eb0c0a05d433281312cbe11240f293652cb904c64258ad70cce024c7b48cbd0816070c92f8665196225b4945950d08265972049c84b07522b5cbfc81470f7a024c31d85592cfd040609881012cbd04c633383a90816497c0e187db2cba157c066858507d605d43328cb112f222349b185510e3e4d741c592db068a1f1c88886ab0ed61394b87863701d21684be7811881270ea4bfc925f07d618140ba8667028e04c4b2f871d0d7a024c8d8858b08be47ec93692170abe11bcb2e41318cce497c2b08d450c7659743d6856b0451040638e93c2812318140ba866524c21fac21a8131020203f41de802b021a055c04840938c0a1c74a138093011e00ac07e84e7266d11ee03e97d888f3199c1ef840a88db2c7c93483e483cb15d4329846d0b4a07943e0947288ef45b4a82832088c7083c104832088bb0d640b8445790162e2a226c20f0d2a082435387cf064111263f4849088430e14367838287d70fac33381ff08910fae333814d08420ea42268457027e199c3208baf07d6226444d8def12e241649788cb12e4212142a685592cbe5974b3f871d0c0243dca13848f0652141a22bc6671ed9113633381ff22ea102a210c66703fe1084224c9eb081510861d497f8882f171c3f691a8882717dc1a28b891a2110464278c4e87d717ac42583ea88170bec01643ed894a31f21f5cc51266a31a21f2c7e308525f7a0ddd5a504ae16140dd43db909629b21d4c00d0737199c016439384460caa124c24910f2002a083c64d020d0a66b828298872317e4575438f84be5cca1c6c4a522a90e2e388891a83cb11740f243898e324cfa1c2c00d297505ee0068a1681ef03dc0bd4383801a3e7a1c0c54f09310de6327900686ef20ac8f14375801a46fa1b9c27b2f110d3e18497a2868b1f9446d4341801a470219cc00d2eed0cd60068390865f00341c6432b801a0e4a190c00d07150c7e006838885fb003420b42fb801a1042170c51917090b660069248831300340c442d7801a5de214ac00d2ad90a2e0068d0484ff1a3c3a34275801a2bda125c00d29e90876006944c83cb11e4a0641df84d637e20e8c7e92551073e276946c83771fa4a354171801a4fc2094c00d2b81047e006938a822f0034a9c40fb8ba214f2071c26b134d034608181f701f501fe4158ba8804b1d8429a400d80fe00140068ca3004a0034061c00502990096068807f004a06ec006800518ca030c0e794e5036a2ebc1a790da8187030c03f802503760acc2099555000a298c5328605001a070c0ba94e5175e193406580e313b64c4435880e9192a05540d780770126045c08f965e81c70014006807f018600940dd82b301a2038ca728baf01962074094838526ba0caa094c00518ca30b421486051712077c7bd8a6314ca05d420981c30cca1f8caaa800d035e04a41f383e907da079c1c791e902e217342eb832b258a0254046965f005613a431b91070caa146c28896bd26861d7464a8a73107105c69cf832a825318145c4817503e2018c299825d1d663a74195839926ba0de4756411f8aae2214443928b1bde4ccc30a961c81c7030c302807f02ea00940dd82b30826034400689971dd24c2498f81d10359034603f80250376030c15981e50825009601283df11e50096061800d07be038c2268025000a01fc0688413185a07ec63294e505662074002835b0c9a06e45e08ad305a20b640948d7911da3e0c0b88fdc81c70f7c061807f001a00142098c2d01c61124a72842305661814002835b15a60ca416182d705a20b64ade8b8904ae414c7fd90331d3a0a542dd40e382ea047a012c1790fd61d9401240d1ab762f02061c0c3001a032600294e4818701fc00680050c9a2ccc0618c65175e03245e081b52b4e23b43dd80e3224d0326002800d175e01fc0618c651666032463a81bb019603443d687cb26b63da2068c40b000a4d74982832a8193003400280c90f5a1f2ca8c8f68819306e40b6864d00fe0034002935d0aa20f1c03c89a925aa326c09985f72fda16ac646845f257a033445188a7115223dc44d8937139248e4afa8c2d19064b0464a40c3800a01fc599800d2f3246747b48c8303fe2ebc742807b191a20a45e09179082631d43ac95190f5a4d7404f8e1080ff0034002814d001a212c03f80d1170612140648bc5018618fc56b8a4121fe0872114d2ad10221c4c69c41e582f21b8408f40c3801a00140a6800d10962cdc5c180c9178a030c3d687cb19e6327a061c00d0186212c0648bc517062cdc0f28c690bd618fc002935d17d20f1c43d9167193e04ccb4f8c910ec62eba0f2d799193e33cca4687ad083249ec8bb40c98192030c205884b001a00145c18ad7029a12140ba863f1ef6327c7e38c9103ca08767bd8c9f0bc218145c48a7114da19a46588559190e326438e86bd25c907963028485019625bc4bc8def111a07242c084852f8e) (ReplayFast.packedGroup 6 0x3ef2355c2b324391aa615998108d4f0acc5a046a585661f52093c2b3024d1a7615992fe84eb0acc13a469785665e12349c2b315911a2615997048d0b0accb6c468185665bf2339c2b30e89087610e84848cd70accac3466985663762330c2b32929195e15994fa8cab0acc9da46538566498a31fc2b3292118f615989b48c770acc977461b8566265230cc2b323b9185e159914c8c2b0acc89a46138566264a308c2b313491826159911485bf0b7c24242d585aa1212168c2d109090b4e169848485b70b6c24240db81b61212160c2c109090b1e1638484858b0b1424242a385461212161c2c3090908be159822e84630acc118422d856608b2154c2b3055118063a984848beb0acc3ad42af85660aba156c2b3055917ae3ab848485fb0acc17e4315a08e38f485590af0fbe42c2059c3150165178684d8801218d13661da852706f6387a082c105200240241b0900287f74604b15417b825e0fec0bd8350802f005c26c4091802e02422e8c01729050b3e00b82ce8453005c11440ab802e02aa209c0170825129e00b84a68b7b005ca4345bb802e4c8a2dcc01726f516de00b93ee837f005c0df45af802e4b0a2d4c0172891169600b94728b33005c9044595802e603a2c3c0172cc5160e00b91428b03005c8b2457b802e485a07fc01701fd15ae00b94e68747005c1d14569802e3faa2b3c0172511158e00b93488ab7005cb914555802e5a222a5c017244d14fe00b93f68a7b005c8d54535802e4572297c01723d114ae00b923e8a37005c9094519802e444228ac0172209144600b86aa8057005c015450389b63714230874d264d13ceba88e40836317042e781b088f309bc1328e9888b7116c1378d2488b73fe4134901288b3425c84e9095202638d4a78903a88770f041e78c66884b3884171441f9e960f041e68b2287c71d345dd43db884a16645e240f383f603cc1ed83691b1d0f6e7e6836f1efd05fe1ed8a0d02fd0f6e7988f3306ba3caa079c0f31e810e86b2c8be686db2d5c1e08b6686cb082c6ad8db706ca3652105c20b1aaa3592105c35d06d636820aec15d1d7e0d94754415d86ba0dac7574105820a41941ae905a820b0dac1b2905681bf0b4c8a6402785a609dca6e40238046009c83d83672151009e011836d06be423a011cf771eaa0d847af401d803a008c4f285eb146a199c1048027002a083c4fd815d012604fc50d81f91e563cc41ae85a88047037c533801d0046140c1ed4023803a041452a80df14ce1814a3b8a35003a1a8c011820b0d3a083c50d83a1144a5afc38f832714da43ec51795af17261e143b08ef8874305bc1e083a1124e0f6a1d0c2090416083c37c87990e3a29342f48555202a41e46d8903f04c60e849104105812627ea06fc84f003902663f9820b041e110c0c083be803b037c104820f14c628d400283e3013236344fd8a1b036a275451a86a70412008c34a820f003a1f443268afb28ee1064979914f1162290c6f7843b039a28bc082813301d659a21f1c005146a08240138015041e0574a25809903e9037e53183e31436026651a8027002a11640f9815d13f600141048015041e00740f989d513ca04fc06f8573149a026403d868881bf00540118a5101be033473743e394da288c20f83e328ee298c2fe89fb14da27549118ad914a10f8e4fd8a3507c6279222ccb11000a08240138015041e059422c9742883f29b400b820d041e298c002841907fe1a9c3518027002a008c34a8a43083e301451e44598d4e1a543eb43838f2e0b8a0fbc62128a5035e00b820d2821007e1c283832f1e08c200bc01f03ee448400b8f4914d1007eba4801788b629944ec80d7002e007c288809909e607dc22c91b70ae24c0c5278a532a1611e222dd25f0cce035c28881f70d4a1aa422d869327b651d42a594f7161e27b2288c1f708b24d2a279c9e701af035c27981f71ce60d6c0fb8a65109629c4281c0292f35035e27981f70cc2545422c845b13b228fc4fe8a372276297c2818a650bc2212c53880d727b6294a06bc093143a1aa43498cef153a035c52245039ce607da06bc0d7146113ce27991ff03e629940498a0a89e707ec0fb84f30ae22402279c1f70ae207dc3bc8dd0865f0d6419744ef984235445da44e7a71e564419544c38ca23eba0f7c1ff03dd12e625c84c30bb913961348c1889b30834a1644bf9ffa40b48ea8e1689632d7c5c1842d169503ce0798f32895b0d947bf41578bf2055a250c0b70e8a445431b41d986fa076224cc5d90999055e0ab9600833305b40cc44958a9e14bc3b085bd279d12460da93012811122e0da963088f301ec8c5446f80f60ea2224c7e51025023604691d08817207441c43eb865604b419043a98c8e05042cb93071e0a252a1c9c0e90a6d0e2e3ee8ac2868b179c87643298bf6552a110c64d04410c960768aa0859f48fc9ac42558d220d5200dc25704aa1a6400d8354823301e408c423b86aa3632086c7eb021a0ef20ecc37b047616aa0dec51d059e147a0bfcf7d06be3dfa098c01b196503ce1b58f2a81270764098843d25364fb49af92290fda1dd49e9809306aa039e5eb8fe501830b0c17e409382620764914877501260d14a9b8479018210f41d1929b27da209c0e1817f0cce0c9449583eb001a05640de87cd00162f5c3d58f8d01e62d14b82855f019a0ca436394810af6))) (q (ReplayFast.packedGroup 6 0x215c14e8bfb1edd0a764248c4e83b70a747b08a2d057a2d8a080c571020219443ed4101a24204040ed95fd1ee1076e0808571058e076c64792b519150b1e5c092b516f9076e42e82c709220404239877d0ae24484361930325d630ac5df8c9f15a232042278c1f01d603340ed46c3a6063272239c5ff0efa15c4890820d2aca34fc8d881a10346023c64e91ed238e11ccabd91170b5e1e84b484101858e17fc42e877d0b1a04043619565284a4e5c69f91b12886023c3468be704b22b545e18c8f170230bc9c791c7019a03ac72c84791cc91b0e08082c710ba1df42b891210d86323c5dd8b791922309c99681b5103a10b4975861f109a317a361c10110ba15c4890820d0d862f145c18ad7194a321c0da80cd265a4f7430f8c51298e4b6c40893430a5d1b0e08082c710ba1df42b8881d0d862ae45518a9715aa10b40da932d25d6187c562884da5b61f8c0b789cc8d8704042c682c710ba1df42b891210d862d2c5d68bc32a7e2ee46b1855d25d6113c5d9842910991b0e080858d058e21743be857122421b0c6178b5f184a03342ae846125d6113c66a884da1a24e9c76746c38b1a040436182c710ba1df42b8912101d610b44268b8116ee157423092eb089e3c84868956708fd213621680eb036a0334a0f894883b7157479094bf1d9d04062f287f90b1a124416385ff10ba1df42b891210d861ed44248c31178a2e0c6488ad701d61e740da80cd18a24f7cbe5813318f22134429894b225659940ed8c6908320402429c7b50bca1fe42c98fbb08be46c4429484d978a2b5c61880eb192205e40d08177089e31a4ab291c7084e213479044918ae25d4c163c77d0ae244840fa8e73123a14ec1638ca515aa2f0c6478b81185e2cd4361842d019a050424842c790c207d4739857110ba1df489082c70fb619e430f964a858f07d448e853b10c602dcab391e12b5e559423f87b5058e21945dd8b7922f62cb2432c84d115d218e4248ad690c315c40fa877d0ce61c442e2867890bb1df42b8878f0a921f6c05b861f0425215e5c18c9f278a3142429c82919092136285855d105321246434819a22e04c4a31481396f22ddc54b904116ad1f6e33889e10ced1f162b885488a0f15c4996861f0f3e1c7424795650cae062c2834157952e2de45bb8b5700fa461a0a8c5d92726055c0a8477d8ae21de41818548853b0a747ab470b97ba15745ef46258f8a602a2a4c5490a8e1714a03457d8ae24c0c0b0453d81262d5a274c72f0152589a200c0350ef90fce29e8406879f367c1af8d3087432e040498ca08493171cb4641cb887a09220e2cc6516ce2ecc0e588a7221a0714631438f98ca024c5b342c395a6024c54b429d86b60e3c1d0420b87e6082c8088d8d0ebe20bc807420b88020d346c683f30ebe49441ae836b1e1e082c16181050e5a029c1e78f0709d238cc1368a15117645a4414829c89d3062c031804506ba0dacacc8d49033e069424d86bb20720984ae8970b0fb6422438e870b2e490f3e1b5835d0ebe494400283cf021e13a21e7c35d06d615f41e683c1079e2b54a958a848afb15f443b82f121161e4484844e99f7e204c71944019b1a522c1f9c2fd1b190ee61dc836b06ba368a1dccd6706c2355a1a6c15d080109463628d84829752f41808ece80cf0bec006818b0c0a05e40a587eb0b321f0c12893af234a019c02283b92df610cc40d931c84a300140fd414bab5a34540d7406787e60d343d287eb02f254443e193810c0a003400e93af234a5dbc03380450b42052c3e3802b09d2189440c8251291632e405f481980ce1e940c5875f001a007440c825889d318dc45f84e90a2120aea648c3d2f7d20a61ef82fa8813146400b8408903734ec6a1835d1a8120666d685108f9b1f344258be888033a3c1b08e968077128c01d86b30801204e0d181fe880313e4200480f95a22b2c2308acc901314ac4ac4807800a538a3edc35d06d64232256c599000a07ec0bf43f180da51a21a8cfcd095a3ed2097c00d07e204bc1a847d786de3cea3eac83f02991f4632c97008f9b00145f243d7a91600fc164948b0b3200fc0bf83ef07ad1f2683090a505723ae23e1d6a9077505460a8802a8b330034002859918990e069d08381127e20bcada47c18282165c88090588b33003420887c30f82003456082fb2ff2209cbf993952f3610643ae8e811891159e2cc85668f87024c0068b628f8300345d847bb85ea0e7460e47b7806608523d9c6af0dba09ac38047b1855e070c2dd47a78e820ab23c6c57b12451e1e17e802c8f071b3c11893a88f0318c4310804d00aa147a3bec6b309461b6cb3b477b8d6612a40ef44258d12002a159c2b30849007e159801e8edf0acc4d744a18566527a242c2b30941005e00b84848ed35ab424244218566108224fc2b3093d1d96159937884930acc124476385663e2a14cc2b305311d6e159919281b303642424759856624823abc2b32de51d4e159886c8e9f0acca81474b85665bd21d9c2b307651d1e1598dd28e8b0acca6e473985665b42399c2b323351cc6159949a848f0acc123472b8566215a391c2b31ea10dde1bb848483370acc0cd423d847a121238dc2b31ad11c661598b688e230acc6e7470985663d0a383c2b32825071e15981c68a670acc29946f38566360a246c2b309190dd61ba84848dc30acc50f46b18566) (q (ReplayFast.packedGroup 6 0x14ec0128a8f019601ec0a0854109ae0482012cb7b16be2bd40128b82823f321429d8b2b0a822dda07ec0fd0f2a071c0de8577002a18fc2b9850723920014193809f08660b3414680cb1bca37b472382e10a5a13cc63f40fd837a15dc98185730a0e46dc8e480050f36047c19380fc823f15dc0de879b038e4c0c2b98651236e197c232828303c21f4c891811f08ee1cc20f0c577037a1e6c28381c708ca0a0c98191b703ee4724002834505c61bccb1a832b145a0a7442b41c7837a15dc98185730a0e46dc8e480052752062c3cd80fd813e10cc07e41bd8ca215dc33885c92606005431f85730a0e46dc0fb91c9000a1e2c0de863303e20c3cb4381c70316027c2198450838f138432886710b9218cc0f8830f26065a1c27186310b82001432f81c703c24d1c15941e189c60ba43ad974f2e72044cb0941bd8f16148c28e804f09061a3434786950f0a4da418787530a29036e61080ef18e10366abc8b5e80a731a44248c66802b00540c585070aee46dc0fb91c9002a4ea406c805301b633f49b4849103ce078432880050cbe4c0c33885730b8210cc0de879b0e7a08f492c87bf105a1a541ff83490ba108f63c28ba708a106f628391b7239215cc21985772606001407ec77f08a103669a8959880a715cc00a850703ce014c9d485770a42183c8b64053847a13849d485770a42194496c85072392124406c800505c64da4106970d02120ac400790ef0696014c98194b5182e0caa029c5770bf615547cd40158a0e47243288577000a183c00a865500a6566407e85730caa4e6ca4984e10866131c18182ac81fb185c3c1852080a7141c00a865503c607840f3860f01fa472432885770cbe0c9c33885730b82171c9b0939b29261214318810900da0ef400284050ca215dc33885c104be07dc276865f00a60b8c26387950f1614240de40538ae60c9c12f81f70aee13b4002828322da10c4290878b00a606f6002849d2b16032c7628ecb1d8e100476140539c7a38743dd8e46802b141c0f080fd001e004408483270a0e06f40f080fd0022003c0848309002a14cc383804f0ae615dc276800500a65d3c3ca83ac80a7141c8e48432802b141c0f081e701fa0044007810906220c248db91c90922078c0de833505ca00543078577000a014c26f852105c611c48b644df8ca215dc2c18671068e0922029c053008e10c422ccb190c6a258c59a44319d62425c08a8e3480a7003c27682e30252491c02988f91632116219ac0fd0022003c084860f236e141c8e486510aee0014193849108621fd419a44318d1a0044383872b022d0cd65d386990d1a0c9c00f84050c6210c43c0851f00a604a2146cb7b0aae2dda0dec50703c203f4008800f0606042207ec5772606141c07e8f990aee137ca638651236e001436180150e221c1c395804f037a16942a5858924b21ea43d183352e86306c621828d2abe41ca388c6510aee4b643c588248d87137c32885770caa15cc9cd463fa232171491145078ca215dc3ed41f7a44617fc8db8507166a141c8db8ad50a0e46dc5c085070ca248f48db863f190a448464b85570aee4c0c64e93a92446171ca1580050e6e1f6c22f91f903ee30bc42080ef03ce3c5231fc507244617fc328923d224246dc2bb8005190a325c03d85571702032c76287631c8115063da87c08a0f141c31f86c3019615048db92230bfe15dc9818abb02691b0e31f8541236e488c2ff85772606141c09a85c70ca248f489093a90fb647e49af8d7f127a30846388c6d129603bc2ab873709124a2c22f93990a6118fe2a091b7244617fc2bb93030a0e04d42e386510fb64d7c5084541a44617fc54291b7244617fc2bb93030a0e04d42e3942b0ca248f489080050a824ea406c8b2f16561f6c2ab87b523f22c4c07790c51e2a079c0848841223e07da2a0d2230bfe171c328923d224215dc0028b2f16561f6c2ab91f926be2c4c1a28a3b1651141e91185ff15ea488c2ff85c70aee4c0c328923d224246dc00287db152e14ec5bb8b7b23f201ec2bf85570a0e5ba47204507914a05f45b344a180ea00aa248c50716c612448db857709424c0c3e94507892246dc2bb80052606076a250c005145a36340b0812d28e1076e3e98161026a557c0ed44918aee45bc24893a901b20ba42904491a2de128431f8520889b113400e446f89a2133403492468867543c5f743ad9c7e390c70e84f3075a38521d4c09f212a38d484f959b1eb10d062198340868b19442bb8673037a0d14058804f15d90d1633986510aee148c0cd92230bf617cca4942cb9922157464342c7820257f42b89121000a0b1c73985fd236e4cb40f9861f0c4605841a285d90bae123c7f0847317f60b2c2a381f10eba10647b383a9101e3d921d4cbfb0a0e1ef42378b771656321c40e8edf02260ea2237c55d16f23244596881d08dd0b2e24781e70a823d9c16584910a0f322c2ae8c8085970b2c56b449189222de42ae8b7689230b2c6488bf5190d11ce0b08b631582312c6238c452a460af42ae8f72868b57f408082c71ce607cc0b08571265a187c30e91b70bfa1df489080050cbe4d0c38885452e0e078c0f385070bba494c3f587e506aa062c0098131280611fc2398ac11896314460d8b1718760d145e9447397f6107c7ae8f5b1cda2e346f942c7820257f42b89121000a5dfc0b087d32abe) (ReplayFast.packedGroup 6 0x37e2c280bf22da366c6608d9d09fa12a459c40d38b0a02fc8b680d301be050c1af94c51b35037e2c280bf22da34b46978cbb09fa12a463540d38b0a02fc8b68cff19ba050ca6240b1aebe17342e783bb1ada36646d383991b96161405f916d15e62c9ca6280d319fd01d6169804d041218bc316858b0b96173c0c4840701be457c058868f00561a9432a8074804f0b4c01381890c7a36fc11bc82f1b8d08ce1398269198e0dcc6b6402785a601342c280bf22da08cc2ea86a9004d08ce0e38026840f0b4c026820922be02c44c5848d0d1e1a9425041c7800a0b5c1eb975f03fd009e6f38585017e45b42e685cf1b4e34a46dd8d991b7a1b4cad980272ebe331c6e583bb1ada12a41cc8b2481bf18bc316840708060c04a0140bf838e02fc30b8585271e18ac30e80df0ed1071e05f8585271e172c2e08283050259aa0c7c00d0d3a0b4205fc0bf038e08dc119837b001a0b7c10482d305820b540c7820709a636fa103c6eb040d134e2e685cf077636ec6d38d9919ee35b427e839918bd063e05f8233070e00340e382d505a6063c16f84d30b02138a269c5cb0b82133426985cd017e08cc1c388150c5a10542bc87d48b0317342e088151b76371c6d38dbd19ee35b427e88010afb09a45fb41c7817e08cc1bd83870b9617040e384d32b9617042e580bf04660e1c1bd81c709a60a042e68815001a0b7c2be8581057236ec6e38da71b7a000427e880122be2fdc1348d6c8b0302fc0068dbe838f1b240e344e3817e08cc6da837b1b3e35d41cc85cd0b9e0eec1c385cb0b82134c40a85bf1bae0a042718bd88afb02fc0068cf705be604a119c57d0b82172c119457dab9615f436986a5093602fc006857d0da636ec6df82d31f621ae467b800109fa1bb45e3457d8afa0b7cc0982d28afb17042e582332b9602fc16f800d0b0a15f46458dbf19ee13f46dd457d817e0034694451f87ce217a142ccdd1a1a0d9c67540bf8b0a162cb2785cb0b8202fc119c4d30f32133a05fc5cb0b820a1416b84cd017e4db46a340bf808e0a04119862d0a3e18bc32982c10b96170414284cd041218ac2c585cd011e00ac05f87912aa61c3489288472c31147e2e585c11bce0b4c32984d285bf15d431585cb0c3a170428e851f099e133433482de869b1cd42fa415d869a05747484577862617d22b3c51507d604b46c681b28a97402c6ab820a8a4705648844515865628b40d94509a1360ae475845078952258401a8b8e89ff00fcac944f39c8638d41348e1c89c736d41348d7489c3426c134904e89bf0abc347869f003d135ebc68fc08943173c2e5858b0941089e86382271c8912761b99571008e0b8a248c69b1cbd11ee3678051046111de42288430b8e2c82126c65f0b0a193c12643f78ce60fdc1264473b0260b8a208c4111db61ffc75c44118ffa3f2a206ce430ffa39221cdc76f2af90af680b94a9100a54ba14ec2550f2a426c3ff90ce84ab5e0c84c87fd213d09363398685081a0aa20fbc2130ae2042a0f5c22d045e004c12a41b38366040e0f5810318362b042cc8015188e2d8c066824d189244842b88e73058e4cb498186210c460a740f98bb12f96310c20381f728dd0a765608015188e07ac1268c491a7e31142ae85712606312c5b180cd0afa0af423993a71ce1093600a8c4715822d8c06681eb0206306c294855301de09342bc894d2606312c2d68bb103e6058415e8ee11f5a39c2126c10318362b040778015188e2d8c0668c4527ea24fc4a28933111a5f7422f952318962c44a838133300239dc58b81f3176107ae5b1824d1762040c60d8ac103d631240778411189a00546238553019a5214aee424d882231345608103183607ac62480ef189e16644248c510b6a093429b897b1e1109362088c4d03d631245608015188e040c60d8c4f109231442da8c3b16c603342a985992e1a0a74621841b0372207c7d68ec11d8a33d40f38579049a2c44343429d97ae52bc9af41eb88223134890829d18a1040e08181b387363132081cb631582005462380cd036644842b881030ef231449818bb10fb6601c62581b50c3e31142bf85e325ce0af42a1924b090e2124886930b189e37146c38c3a836700546238b631582312423d81eb0366188c6228b631582005462380cd0b32490c0e18b17188601ec58a847688f700546238ac10aa62d8c2cc923d0af2193c62585ad17625dfc0b082bd1ecd07ae6248015188e2d8c622847b0bfe12445d881eb061a14da248c48915822d6c73b8bab00ee331223dcc4518922d8c5608015188e03342cc8b1700f61b6423bcc4b173e2b9c6f2439b8b320e6a238c7491aa5118e00a9812882f1e2c41f44058e9e4b5a032c64f00c910062fb8566875b0d6c37e43778aae11ea1a5c7e7082d0c962ab8324833317bc0cc4345806a1dea19ac2692b85026604c858085d318041bb4295852a0072107c20f0f4a1442170c5ef13810ab632c84fe851b334c4ad4275816e1cca126c64b15bd0276126809c847b1ddc39c41c788c609d2081c5710206071a0fbd7b7089d078636786c90f35071e3bc8548837b0564312864f0bfe169c1c8860b063e3adcbc741218c423a9a00ac015236e2b54424801503ee2b5a00ac0152855047e4248c8481fb31fc03d8b2e804b309403d8b12802b03f40e385772606005431f85730a0e46dc0fb91c9023e))))) (q (q (q (ReplayFast.packedGroup 6 0x54ec1809092840f604c9b44205864206ca101c43b17ce0f145ea41eb873a2f520e3c1fb036314f45f24199813e10cc166418f8ac21564b2f88032cfd06260028c691096319201bc03f006d04ee17e9368818b009c56b40358f320c9c3bb82e306020c0c17f823d23ee53dcb8895a3005a15e4ba2803481073e5413882651c3900d615e86b7174a2fe40768ab2804730543e48023006a15bc16b82b6806b008c09d8c15006a12a4062818905722f1c817891f20ba09dc438800d0b321ac41178f4d0d1a5be477d810f00b24dfc09f808283133a6475182771d6200342cc86a70d6208bc1168ebf1cda1a34348800f00260d9c7dc82592df23aa448a830b1cba0d5c8b48ebd07be13a2062c023027600d422986af182a080c36e805d0fbe03144be8395031e3a8c39682e7051e3ac475985990c2a0624754418f804604ec13584a902d61eca09dcc1502760ae482f818f20b904ee60a8eb51d46063c28440c591a2259425487b2804730548318ebb040a029c84d859905ae063c2b790a1095200bc22986b3004642a47ed863d04be09dc7af904300ba066446480c5122e04ec234419980ba1b74102897d12ee0e54148861120f606261988333261d008e84d818f21421acc2cc800d0f5a0624358822f045a3d7c011868d0d22003c0098fb906ae07ac48a83df072a46048b4897d20860964b7c830b1e1a13a485341898952426c2cc8453040a097c13b90430dba05ac38187b90f5e11a448a91810d160a444bb416b895226144c4891710de2584067899a82cb31dc5e1841d18cd058e0fa953c82b7431c09290b882a716f442182250051050e1c283ad036504de23182e2820f260463041039ea656e2070c6630052436206fca59229102c62fe80b1265a188452c939481631e64493403180c600aa013c833175e2a5c00a8acd004e4c0c2b88acf09b615e432789d52cda17f40188a85257202c40dc8ac701be2ae40708f2f2fe2054c0ad85db0ad50386981854d020604fc1b1936881bf00c45428027260615e45658571159e207400a8acd2cda3a243b08ac527425e647c8894102062a9ca87889b027e47f2058c031150a009c9818579159615c4567854d002a2b34324881d2cda02c455c8e890ec22b146649799114626e408140b1a60615e45658571159e00545668a7f26d100c601393030af22b2c2b88acf0c9e207400a8acd24862a8c0da8a7f00624da455c4031885a1252013d66d1a7e59b40138a9715a215fc00a8acd000a196c565880f00622b3c06f894b12a602c44568ac72852041c27a84f1216a57fc86040df8bc62a5c00a8acd0c9227547778593150a02fe3d682288163009cb36932d0c3e00545668ad1152e2b2c4078031159e531c2f1857f000a44ac05881b515465dfc7bc8a85157202fcb3c82c7086a51ba05fc9d50cb645e456287e302da06644aa8aa7090e4d0c2db40b1804e59b49968015159a2b4454b8acb101e00c456785e30c4618844a7810301625dfc54281411c6d02c654b8833154604049eb824b06822b12018c5e30afe192440e865b09b60e042a78075106a1d849458107122250e455c93f5158e06d40b480e92fd62a8a013cad10afe0054566966d0cb615342b88579159e2b2c40784db0702178c41a8761157200c40b4802715462a5c03a928b020e4fd456380e92fd501d6324921e804f2b4448c8027158d00c62f1857f0c9250e4156894b2429009e0b7816b158a432c5424007830207ba000c585017e45b4316862b0b9a18742e08007004e01346f382d300020a04ad99745102a038400a851d0f221f52000c027009a01d40008005001a00c40ff4001804e0b4c6f38585017e45b4000975f0c7a604c2768da71b76331c6de82331b8e200409b4001804e379c96580010b0a02fc8b68dbb198e372c6de84a9167501d601382d3009a001c2c2858b036202c40c4816306f601d46df8207007d02c601382d3009a001c00081b10b0a2cc467e84fe804f001c0008585017e45b42c2862b0c3a149464580270c5a17342e087910f3220fc40b8585239d009e2b28cff1a0e13dc68140078f2a17042e688170f1618b400340018c5a17342e0800105aa009c002800d05b21a5c40a878b0fa9001e00387d4804f009c30e85c10ce200b2013c797000316142c5802701620002069c015029900062c280bf22da00046948fb3004d000606980270b0a02fc8b685890b1617342e7800d05a2071c19c851f06aa00041de82b904ee33fc66e86930b223432069c0270b0a02fc8b680d31f661752069c5850b1602c6028837b02c9009e0138db51b3e02c42cc82d1079e0d8431e8ddc816336fc013c027016209dc8af800101a6037c13b95ad046d037e8af800104ee034c315861d0b0a02fc8b685250286037c67b4143a2be09dc05f849c81bf161405f916d2ebe36ec6e5945a81a7166416886b11fb60ae414240b18b0a162c058805101a600340b240d3804e161405f916d0c56187429284d2816318ac30e8585017e45b4013852501620b5c26940b18c5618742c280bf22da009c29280b105a233dc013862b0c3a161405f916d0a4a02c41688dcb0c3a5d7c3158585017e45b4292945b1b7502c6baf85cd0b9e0eec2c280bf22da02c400685990d2e034c6d78cf11986349c6d984fd0952050c59c40d381a60f0c16f80df19d50b7e1af83991a45) (q (ReplayFast.packedGroup 6 0x1e6416b801f0276053430b85790ae21c247f7819c85ab2d5c5f18bdd17be540458e419d802a59c40ce8b9b059b546c5ab419dace2093c414807d0df6390a083c1290f320a3c0ab82d7003e04ec9b4832705c600d4180830305fe5c0cb88819d029a59c400a8571059a041a127ca9f190a323c64b824f19390b3680b9535057a0e7454f8be708f23a320f7c84917cd067629b802c82530b34180820d003e0e8c0a6832726d207bc30b82cd060208341d18157060a1e6c14782d7003e04ecbbf93030bfe19c40ce812883df0b34180820d0746055c182879b051e0b5c00f813b26d20c9c29082912efe4c0c2ff8671033a04a43a3939303dd04a60949253224614520cec2d70bfe19c4310861d2ea65dfc32f82cd060208341d18157060a1e6c17f8303051e007c09d9369064e068c0ce82d51b0a080c24981b302aa053c118856302510b36147815702764da419382e3045e01ae03582cc8617171c2eb84cf254d071e22581c685bf146c4af852b107d0a2e287804f2b09055e3cb879505ae007c09d9369064e034c1478291002a4c0c0ab828a85af007c09d9369064e11640bd82df0f2e0b5c09d9369064e00b400a93030bea0e6c39d953b0c2e1d1c23d84d107510b7e16b813b26d20c9c17282cd05fe0b7ca9a86170e8e049681d90992a6638d4092909485bf0c9c9b4813b059a0c0410683a305b3118c0a642d782764da419387950f1e1e64166820d06020c0c17f83a305aa1d1484b802d213640ec84e8f09002a1ca420288f90ff50b56a9a8747086259c2166d8150e8a0ade284905c854b1c7404f401f803e0a42129c32716ad007e09d801504a6084400f93690516604ca9a428b802a17d439d98132a75094e00f813b26d20c9c1298290840f0054103425b8e8a1d1c6f24253816200548098d3f30261d1c7588e352a422d645c180cf004d08f62bc969c83db033c3a690250e8a3b220f5c3ab151106a65c684f91c9237d42c88c8a825708ac85a8f672b364312045c13b05ca0c1418182ff213a3c2481d80610ff604ac39490990f2a426a00fc13b26d20c9c069801f045e022c18082e302f7118c016408b827608cc00f832726d208bc069813b08e6007c19381b326d208bc069813b05fe604c01bc0372e0501fe74d8ecb17e63b2201bc36d2a423a6c749826103d5007e069813b26d20c9c142803700fe02c42fe8d3f1cf211f404581f3302601ac106830105fe16e434f82a7003e2154094837d208e42c483f90ab1d820e64a9084fd16d501ae069813b00d60b8a045c28501a604ec9b4808b060201ac239408b80fe34fc193809f050a39e42fe80b102764da40bd82090e8a08c403585b90022004c17f877d054e1a7c26f83590f5a06940d4958b0df2411c83f8399011505ee142807f1a7e39e4069936930260c9c04f813b26d20b8c17f877d11f210cc5ef8bdd154e2f8c5f080cf0db101fe01b81ff01a604ec03f830100d60a3c171407f806e034c09d936903da1a940d1828f052a0c7c17197030a6a05ec18183e100fe21520f6d369006e0c9c0f6823100a2225489c41ed81a604ec193828f05c6083417f853511f2154203fc295027601fc11e41c790aa52c2035d369064e08c402880110e8e1d1430b8037050a034c09d81ed08b2071c9c985ff0e12189c0d781ef0a9a1e642bc857100d608dc125ca9f2a422a1cb038b792ad22dec3218502846f3b2476194e11cbe0f8c897880e83df185c26788132a423b247618de51d8a1d341f641eda6d20c9c11880510e8e082401b80d303da18140d785db02ea07ec11e94d70eda1e64044932c83db4da41938231001e1d1c3a28209006e0a14069813b03fe17f469f85b917121db412d8089265a1e640d4c1a516ae10cc27941a5aa4210cc6f240898c3e303201bc28501a64da419381a50e8a1d1c11880510352116401b832726d21d1c09d874504120c0418182ff07463f3c09d83270112135c5cd8bd508562fa2044c13b299a07b4ac586230112024c88d8ad2834b034c09d9369051e4dca094c8552e05034e06981a5064e04a410682ff0e7607bc10181b308b20c043cb879502761a4436586cd0d9e1d5428a856706420e140aa83fd054a156c2b182550a1601a425f8be6834b0c9c094820d05fe1cec0f7820303660a2c22c830306021e5c3c5879502764da4069868d0d221b2c36686cf0eaa14542b38321070a05541fe963b054a604c2ad85630fee09542859551153e340c0d28d8081a70c9c094820d05fe1cec0f7878b07aa4da406985f483df1e2c3ca93f906264b6c2bd824b0dee14bc0d941298f2a04a496d831327f20a3c11b878b02764da419382b7002a1d44125857b0366535c40b852f03fe172437b825306120c1cc0e837d07fe07bc42a8fce856f1e5496d83130f2e127c15b86170eb211ec11897bd07ba003c12d82cd1d8a3d9c540822a859b0ab4ba8883d09e6045456542b7805a52f469f82ad2e62027c17c97310e1e116a156c70b154d04a614787970f2a04ec9b48327040611640d98291002a4c0cba985ff0736055ca5e812904aa55d4237850a82af0e6c24f86172b9611ec3678231289e003c0ab825b2a42104441e8be6838f07ec0e383a107920e3a148c13b00590a3e9b49813050b04ec119424b883e080c2bd94d6847b18142dc423782764da434a86a30bea08ce00a802c845b) (ReplayFast.packedGroup 6 0x8440fa92e30302070493882af0d1e14ec09483aa80b750cc26b88ef1f9d014630b82090f36078433486ab0ad20d0c0288249073e0efa028c2c9086608ac7078dfd1c1a37ac02d8de0800f04ec9b480510eee0c44187803700d2022c0038abc811701a4028878f0f220c9c9b480350c2e04ec03584d1033101a602887770f220c3c188813b26d20a4400a84632d8a1f6ca58946f01fd014601a813b26d2034c02898130e0e059400a80af011620ea028c0d3064e4da401a861702760b9401680150e12008c02886a50cd21b4c0f092eb038e15e42b8806880a300b42ff86170e1200540a5879b25d615e42b880510da6025a0a5c6c900a308c40288eb681a70c9c9b480350c2e082409d816303320694016806b247a15e42fd823d0c4602243cd81e1099e052c06986ab0aaa0c2c2ec843f06120d1c1df406b8c2e19a403541a58e8a604c2ba81e08333027c219817b302d050e78c84f71e2503fe07f95211d920f8c3a6955a81ff55bc5a54019806a082400c80110042165407f814282cb00d4104813b26d20134c0986f30e0e505400a80af107607fc07f814307c1052e22c82b68207040c18f81b2806b00d41484143888a00da068c0d11092142a01ac207006904de63e855318fd034ead192e3006d033e64c8ad70aa6324201ac0d30522005409d9369064e033ca90803505c6397c3ca878b0f2e0be4a8f94bd0a9214b45f08e9304de54ea01ac0d305220c141808035285e568c23b802303e900d601a8301060a4da41488015019e548409d93e301a100d617f8301060a4da41488015019e548409d8327006a3a4c7608e9b1d8a3b2c3cb8799106e405c1328be8806b04ec01a40cf81a60a4400a813b26d22a5c5bc80cf026e0c14180877d0976050c5c18035806a3b120a1c13b26d2050cb8188371d95050e09d93690f2e3b5c41b814a826f0054171878b0f2e52f42a484ba824b167c54b40d386064da409d82e30f2e52f4188951f061a0a4417688370f2e4c0c00a813b26d20c9c068942f2c7602c4890802309761dbc1cd81db06a61082068cad719220b2c2a99807193102ae3f5962c804700dc3bb801f0d2204ec9b4801505264fb4c0980230fb60784310884306020b8c3658142804700dc9b4801530261ddc09d83270f2e00d430b80230c4219b442183012a79008e01b91ad004600a400f801526d2604c01a86d30af24fb40588691064e148c05581a30262117201ac797027600d49b440ab8af21e643cb803726d24fb414980b1002a04ec19382e501560c0417f831502ca1034c0994892a425ee45ac40ab8af21e643cb803726d20054c099121016204ec19382e5012f071c034d81300d1008e3cc8797006e4da400a98130eee007c356813b064e0b944218301060e0c3417186170da6008c0e34069aad25404a9094890459008e12a8023105e041a01bc037052201a40f98b07011501a6148801526d2604c00f813b064e01a430b86cf0da61b2403582e51022116404182ff056d020e22c812480d7011c04f80970af217ec11a40698522007c348813b064e020c3cb86cb0156027c2fd95d5271201a4923832b00d502ae00f80830d9a1e5c3ca8291002a4da4c09813b09a202aca5e9731002a0c9c15640ab803e020c36687970f2a1344148801502760c9c17f86b7055a0662041c291002a4da4c09801f02760c9c17182ff01061e6438a96b9013e23e41564083852200549b48037302604ec17183030602007c34a868f064e020c04f973f0af217ec15787b12682012424c4083806e0a4400a9369302604ec1718303003e1a3c18097030156004415793410bb2172480b82ff064e020c0688579034a094a068d8132d72135415640ab806e0c0418190e305fe0c14148801526d2604c00f86950d1e04ec19387b101a20064ac580ab034a17242ec93ba81a3070c21c80d12c7216ea045c17503d20c34976407f9faa39f47758fd11fa65484ae2406b8ace08ec0d9403785224da400a9813026e04ec9b4803705c6034ca9d4037826e00dc00a806b003e1ab409d9369064e0c1418182ff0efa01fc3ca86cb01a60954045424b802a154c647408b85fe04ec84b95bf011501fea9a96b92e065c44125824f1d363a4c130807e849f044415d84fb2e82409a125d0cd209e409429682610c5107b684b8eb1213a426c406903a838f433c85e8ecd136241ca09bd369003e1b3c01b801500d604ec0f0830530261f6ca3781c6806f15c43cc8797002a01ac00f86950d1e1a3409d9369064e04dc36981ed06060bfc125852f0366604c3cb80372a69092e12598130579092e5f38c9717862b5435b80ed07665c4209bc5710af21e643c887970a9a0054035801f0d221a3409d9369064e4bdc3fb8137040611640d9980b30260b541258411045904de32f868d05ca04dc17f824f2a6a185c0008125008e026c04f85ff1b01093e14580e50dad04de011874f29de0c8a035c01f02764da4193841906020c3c0358291026e15343cc85790ae207b497b824f08c6008a127c015040611640d9980b05aa0954116c24f15a907b600a86d308e504de00f813b26d21e6c3648136820f413c8378f1908aa431a035c01f02764da4367875501a6604c116401f820e4da4193822f04120a3c0ab813b003e0e8c180806a8253548454b81ed16f1007e0839369064e08c402887470252))) (q (ReplayFast.packedGroup 6 0x37c55881290b3200140fd87cd140232f411c8188825303142cc800503620e3c09483c11fee386c138807d2e563862086c00d0036066468a86051712001c699810d008a5bec0d1819f01be16643e6881b08ad0436558800701be06642cc8005095a15441c78129078230fa06fc605001a037a00dc10d003606742cc800501a707ec069410d85f6070c0ba86651022006c0ce82fd0c0a003400e8599255a0d940e887e50e26043421c8408821b1994302800d0dc606640dd82fb2fb6006c0ce8599000a15441c781290782310200dc81105f60f9cbf986e3025e0674002871d000e1e640d2810d03f605d49a0801b0332003400e974500c608a4084410d818a166400292ed021a0614b2f85610cf5006e38e82fd000e06940cc800d0dc6006c17d83e72fe603143cc819d0ebe1814002818f0362597c094807d0289063e17d97f3018a166400281fb021a06140c7867a834b003437186050892435a0cec2fd05a106160c28f8283330bf40c5419586f659420c2cf3706de3f7a086cfed0fae3e1a059c6b3016503ee002892b05f5024693084350fd618140e181750cca16144918389021a03ec04885a1271905ae02e88c712f905760c58bcc82972bd40498b32825306c4ade80930251041608281b9121904165548b4a802f00140a682fb001a007400b86c52b3e1e3c404401785f64fb40a5800d00520594718929b0ebe0074907810502ba1c5c3908587002e144441f85c704fd057600285992e8e538c10190e5188256f411c8d3c820b0bec9f680050b32052c006802902ca5d1c6738e31253604cc3af801d1b1609740b583e9087a04140c28587094e1eaca45815d019a58920c2c00d2abe0bec1ef8599000a1b1c38b94e30406411485490a3047229d40e2416b8f1e210a0b2c00d025a0f9ca5788408297003400e8599000a052c061816500520bec8e988410746171c36385ab179105962cc814b018605943dc8599000a003400e82fb19ce474c94d814707463d8438b820282cb16640a5800501860bec67391d325364fb41d28c6707425d1c2138bc2829700140a5814c82af07fc799414b8d8a00349dc8df12ce503ce2cc800501e504ee88581ad097a53a40d34017802e0fbc907412b8d720e32069c35101a63e3c1ae83b9041504a65b3823916bd049651c8aa681ff40dc5ef40198aa60062069c36b06c2152a059c4a90dba05ac38140afae1a532204bc00708c9020e066864b25ce167423081dc80e34c94777406ba0e60ad4766403788325b3c656403580e601c462b95a4803f2b141ad8a97004e2a8c00f8ad303f6213c8a78ad5158e00d409f806b150900d656980271546031454b8a3308322bea00fcac5004e2a8c54b81b50c9a03140588ad5006a008c00f8133039a228c895966527da2ae200fc015018a02c41ad8a97004e2a8c56a81b5076e2b441a58029159a1f6c06281b50a9a061455c8337003d008e06280b115aa1f740b7864f15a200dc0118aca80d7031496e8827158a4a7cbcd96bf2d6a49cc55c8b9302162a9c18e974a804f03140138ad105862a5c0588ad500d64b3c542893d12a6219c94d9385158901ae563802715a20b0c0588ad50bca2a5c3da806a804f009c56b82c30106506c56240838586193c2cd80b1006a2b5203fc5d1266d016e3fc9625158e2a5c01a8ac500b601fc55187f9037200540418b11240a06f2041c015159a59c401492bf0fe6448455c9303159e153419b407f8ff227540f981bf0a7259c202dca970ff22b1c56885e50f6a01acb384035958e2a5cb0d805b006a2b442f287b510922b5c035cad10afe207c32681b9002a44845668acf273a12d202dd61b103e2a5c32681b9150a016c568857f0f6a21242cb8ad7129600548908b0b1599016e54283cb02da17c4b0d881f152e19340dc89d50c9e17cc2c78195284604cc56095071122117c06285a915720054902912108362b345658acf02ce22840c58432806b17e41ca8ac713aa193c58881f3154621241d38ad71582056444883a3002a481422385a7006900de3da8a9713be2a140da85fb0bca1f74322816f0cba15e401b8aa707924a84028c007157100de04a8721111d008e0588ad50f6a194456689e9003f448456740198c96033473b9485026624c47724007864e4da401a80070f2e1e54ae586cf02ae11ec275813b00321eb4142802d0046204400f40238bfe3ada00fc7ad0c2e134401687090256007c0d490b71c7e1ff4059401f8c2e07ac12d4019827608cc1939369006a185c00387950d9e055c2758749027600b438480ab07363b3414e8a9e800f007c00382ff06020c9c9b480350c2e00dc370802302f20ed4293955709b22c242eb81af0d4a19a434782af01760064ba294a103f5008e00f813b004600b201bc05127da00da028c0070606007c4ed82ff027640ac97c929b005a4da401a83270e361a5c1178007060a04ec3be86170e1207842bc819c803f001c17f830306020c141939369006a185c09d8291002a01ac072801f00b60a9c93081f500fe1e64028407fa4c207d400a807f1c0a15e4219401f806a001c148801501ca0c9c9b4806b05fe185c09d82e5003e00dc36986c92a86020a02dc00705fe0c0402d83b4811714ec1d58069aa42049202dc32726d204ec01a800706020c0c17f829100d60054072942f1612016c30986170e12) (q (ReplayFast.packedGroup 6 0x216002825f04fa0cf484d904f21720da46d44057800a3c6481282e300ae1e640029025218e119c00280852172431c36d90250d6a3b2407b8e4509522d0a07bc005218e1b6c8128ec9007203dc13d909b0d6a025c33f931281ef001481290c71d9200e48278bd11192234445e89652626001484d9025218e1ad415e84e4810b001481290c70d6a3b2401c80a5213609bc07b8e45021e01644eb81391ed6055c042849b01f254148674157800a409484d826f1d9200e4100886910d6214445e81232e6a0d6c8e19530827309bc01c8369031a2e5cb9a40f9800a431c84d826f0db61ad42f0931b1c0103de002909b204a01242609573209e34241b4953100c354147b54057800a083478c8ec9014a1d7486081110a5a015c7228061218e00ec85c8049213609bc0a2904f04f6035640c8aac80c3001402b8e451e323b24860811113ae14b41068039014a08043ae82872c12413c03082f701f221fc43e915310b221d407b90b90a4213e4571846b01aa206409c80451ed503de06994c280af001478c90c10a5a3b2408880a50eba055c863815f00ae126c06880f682bf001478c8ec92182044485c8521171a13e488b8ae280af0014860814d000a3c64296875d028a413c13e805682af1ad436d827109562d0a0a6c26d2135052e03082f724ed051603082f7250103ee07d90b88263243c827412f873a426a090c3f5210503ee8b8938f01be46ca07bcbcb01a70014981802c819700147eb40c987a2426a046c005093612a424090b880d71ddc3304037804e2b545428105249d007e002801f01e602bc06e801522424fb406480691726397a00fc00501e6034c057801f006e019c17140378c9e091c0ac862500d5007e002809701e6034c05785ff0162007c1718001006e0234aaf9073219e0ae4766408d800a025c079801f05c60a0c05780b101a617fc00080370412037441381712a8201ac0ca83ff07e60484046923d002a4484386916d00d208da035c097044a0a0410485ff104e06bc2ed853e806f001410488270cc6565c3e986d328f618f4111852b006e0fca00fc0af0162007c00a839a803f001404b80f301a602bc2ff80b101ee557c0358ecd2052032c140866b15823adc00f40f7812e034c05785ff02e203dcb2d850d236903de04b80d301e602bc05880dd104e4fb400a91210f2e1e5420b80690822042c5c986070a16398a079c463015d0376002842481a7001406981d503ea02bc06e865100d2604c73e40dd81a602bc05880dd0be614ec00281b503aa03cc06581f508c639f2079ca85249e2b5206ec0d303aa07d433a80ae81a7034c002842503e9034e00280af0162209c33181cb15462bf45e180cb0a822efc73e85f30e45034600282328183092c64b40bb800a159a029c6c905bd00de0bb8d81035d0086002817b002f001401b8015000e005c01080c100a61e442b8879921e201a420883971d95014e00280c12e06008401b8015012e001c171820d002e5ae4068879b0176195c3d3868924c2070c0f8801101ee352c067842900a5034600a878f0e4243c406840c98ce602dc32b81f68183001401082e307ea030205dc005006e001c17181010216022e5c997108043001401b800705c6198415486810d0a09340088021011645f429b815f0a29022e002800705c60aac34782a9002200dc00a824d231a1a04010820d002e5c0c1d1808b07b613ba045c0050a6e057c0454037800a0b8c003801701925c0c069866105521a0434280bb029a48b401b40d3800a0b8c00b814d0d12060a064c00505c6001c06482a9002e060c21e814c8193001400382e3002e02dc06480d30cc2060c653814c81a7001406482e3016e0372064c0050042001c17180c107ea5e9c15540c3800a1452060c0051b1a081200bc017102102be002802c8037001422840178e3e025a009d28b00e900160ce8004801b1d840db4005800a004c0a6801701821664006800500520bec00d81651fca034a00dc01701e61664787800d000e0bec9af9229087a52bc3ba93d2802f066400d8017001a16d406082fb01f6001c9148fe50eea02ba00bc2fd0026005c00d8807001a00140fd8b8b27820bec00397fc8037030c009c00d00360324009801d0b32001417d83e7087a07e40bf840102c100c602180ad006104a63a082ce8193003457d801b80360324094800d003a0bec0e18665082504a617d8013000a07fc00d814b0b3245d41c783c329ca031400980050036052c2cc8093191a066406681b100f250fa064c00500360324049800d002616640948bfb02c2055a00dc005002616640cc801b018904a659983cd07862f94632935d1cd61eb42ef85f7193633cc5e081ff25c245d463a410d840630ec5e983c9189d037e2e393b0812300542bb40678f2e4c0a00dc55129ca34047b681b50441004e00d801301220bf403340918036003406f8013000a07ec41540138036003406f80912dee0f9c17e86050332532461e800512e604c400996b70da24d2c086401382ea066400d8665001a037c04896a32992004c0028605187a5bdc1f3897310164b6c17e801d0f8e1e34174810da6d24f4a048c1750cca037c00d8605001a00743f592eb2f6e1b142c286e705f6146404887c281bf001c17d86051712006c0cc82fd01be095c8c2926100cd037e00d8199000a181408689732b5a) (ReplayFast.packedGroup 6 0x33a446788d110de2594030808d21721acc254870302e617847b5863d219d0236002803d0062015436a869d011a05cc7b583870e7e433a030c005006241bc02b82811c8a09dc82782eb007a33a4467886f11924504028828329aa032c39784ed02b61a742878ec9014e0a7c030870d1e32043c16e8d0f03aa061c0b14061800a0d6c83782eb007a33a44668903213600c4858955d073a0df41bd90cf1ed617840c683d880af0014065803d005a19bc0308e4500ae2a9a030c0050062032c04b82d31d92029c397803d00c2413c36f82eb234e286478c88d90e1a45ac858812f048101860028031008e00b42bc957280af001401880cb012e0b4c7648dbf1b820144087904f1e320c2435d806103c6042a028c005007a00c416983f9014e3b2201ec0050062097c02b809705820104764803d1e32014408890c1000a097c3cc802d218e15e424e84e080a3001412f8097007a3c6401882c100a241ba02bc0050062012c02b8081858241ba02bc0050062097c01e8f1900823914764810f00a30bc4028404b84be025a01ec005007a391402591510261012e0028227007b097c018803d0083025c169403d800a097c0188dbf1b8201040028ec9006200f412f8097058241bc860804700c6026c82782eb09c2431c26290b90a4213e40038c26807b001412f80311b7e370401e804186125be404e8d6a807b0014018825f00c6011c04d84c9006713848634031800a40940208031006600f4722806300960b8c05b830300c20422025c00504be36e423390c6807b00141388263007900ce0028fd7000a02047228041006200cc02582e3010e015c054904f00ba1864393870d21620bd412188d112ce1e644db90c681530014339848d016e36fc6e098090c3609d48ba866d0059021e00286df0db600f202bc00500963b240188041204a015c8639151209e426c04388c9117a536410c953106d242e45cc8f6a810f001484d80410152409202bc005010239140439024809700140408e4500620104812805700960b1445d906f07f6413c8a890c70db6021e685909a80c300140304057800a025c3cc802d051215c41a74033800a40940408e45006600c402082e506120c0c82782e319d202b446488bd0096015c2878085809e1d92040c007000a0204171804100c600c4030945881030014020806300620c0c5a280618ae200b2022d77f013d00c60028041204a426c018826f04c200f68639151209d00c600280410102391484d801d00c640940228f6b007a00c4030808504361b0485c84c500920a1c04d4085800a0204722804115b6413c81288bb23020ebc18c4061800a00c481280451ed600f402080811c8a426c00e80632182431c35a86db2e6a06cc46088c50656224c4b287010936128c85c80490da2120c9b580d70b1a061c09181488063001481280451ed600f414a80410102391484d801d21820b8c02180310246018486386b50db65cd40d988c1118a0cac44989650e02126c25193612172061c36884830b1a0522030c087050e22ec04b8060808b001402080811c8a018c8128045010a431c06488bb050e026c04b84c52c2903260028085218e020472280450082426c00e8063010e035c0d980450082053c1439598810f00148b49181008241bc8a88287209e025c4bf4085800a01040408e452136007486090250df21ad436d8087118a259437f87010bc202148674087800a409410b821b007214cc764401d800a018c812835b2a4a0da400e8f6b008a04b406b803105c50216002849b0946541485c4061800a426c81282192626085485c90c72a620da4262806081030014020902500ee00cc040808522a2413c84d88f90dbe021c36086bf2172433c064821506b654941b491c51ed503260029025008222ec8c080a9875e49ba043c00523b60e749374085800a430486386b524a9020600290c1008203240408303010a3b2408a800522a2413c7eb870d21620bd455c4085800a430406480811b8201041818dbf091a1d7405b86730426070c2429151209e017481282630066145c85c86c1094a426c042808710d221ac8c088bd075e086c858835b0c765492040c005204a01048a8904f04c600cc83782e3015a02a41758ce9119e21bc397805d010e02042ab92aa81931d743cd4057a172426c360821b06d2015a054d09b010b00140c680578e563daa025c005148e0864863833d2171010600280571e3240940258e4500860214162906f227e23648a3916b01524304064904f2bd655cc86384c121361ad485c826f00824352064c0051e9e2f42054c005010a3c6402b82c520de44fc46f896705e21cbc0258e450a5a30e486380070ece315436f904e810b00140258e4500ae010c78c8097010a097c13d90c1209e1fec3978cfd20dd0216002804b1c8a015c78c90253026049c04b84ed2172097c13d909b00821b048278bd11a1223241ad83692a4a245c7b5948f0b1a11aa025c00500ae3c648128059006602a404b86f33026097c27680f50096049c86390b90d6a1b6c254850712c2477c46189892e6a0324381404b800a097c13e904f17a2232445e8917067a021485c8f6b0d8211ac025821b0b1a29da07ac0051e321d748609681022603d2054c005058a41bc05482f1227e236446e91471102291c86380f7043242e419e90c10a5a583207bc0050299)))) (q (q (ReplayFast.packedGroup 6 0x134409b8aca807b00c498180070002448400a8003007a03949c7818b000a195c3d3806b01461a2400f8b931e26397c0958f14807b00140039121002a00e4c09803b8cae01acb888689172500e60c5800080631e443cc8579000e000412f9121002a20cc001818b30260074104827702a645c4016803b007200c408581e7007d00ee0028e9b057240c201cc00500b21d0c85d90c920e21ae4254805e8063001459e402d800a091433183f70cda0a64085898c803b001412291210162198c17180170eae0fdc327866d2b2e0a6430c808a8003001c002801522420004018810b172600746f6802d0c3e188401c8ef704d6098c78b8ef3012e1e3c71882090582014a01cc005005a1884000912102162e4c00e8ded002a00c401c8f1721ca1e3cae64039800a00e2016c005000244840858b93003a37b400a8031005a3c5c01cc2731e1100c65cd82cd154d00b600087990fb5007601c8001224200b4ba294df002a007405886630006001c0028e2b1cbe3c2477580051a3617fc33681a103460e445ca8edf265e3bdc78984fd1916164478e8251006100e60028001224200b4ba294df002a38ac00e85ff0162198c00193030fb65d4c003932f0c3a06840d18b9517263c4c7848f151dbe3bdc72f84fd1916164478e82511e2e201413484a317e100b6000801d0bfe448405880150af248f49c492050c3a06840d180071726042c0028663172a023c7848f15005a3bdc3f984b90276050c018cf17100a15f2016c0051e12000cadb8ef7021a03fc27d814309ce397a00ec1f52712027a000c0050162005400380010a6e40f445284591e12007471a973f013e3484a2085791d6207b484b90eb02223e1455c401d800a10cc2bc90970226009a000c007224202c400a80031f5a025c01880330002003c037806d007200743c8803b013216d401683748077001422c8eb1207638d484c909704d6045427d8aaa803b00140038031224200cc000800f00de00e40588e070f3611642bc801c8073001405880150f1e1e64703930308b238d41948432800300148908007006200cc04b80151f5a5c34bd78109168a02e405a82e3000200ec31080391c621e3c029403b800a0b8c00580b1002a198c91e863706f200a441194b706ea02643e7832e8073001405880150c42193c42d938f08b238d49a284328067018cb9f8108806344840f993891f46189a016d29b0636381a00ec4331c6900266448acd191e2eec63e8dff1659000e00280af0012000c86680c522421ddc0028009004e042c5c98f188013001400190cd007a39143c790c7000a000c8668791000a010478c80630062413c36e8033000643341888043005a3b248608fd70e1a42c4026902505c600e4989831b117623141ef918111d6259484d839d003a0cd401d800921720cec024908301ae0d240d9404d800a0b04140906f05ce2f32019c00500064334018878f00650106002802d1d92000c02090cc808700140168ec90006433404b803d1c8a0a0417186571e320106088833e807b00140168ec90006433408a833e805b0014065802d1c8a03cc0028031209e426c133805d00064334b07906f05a6409401e90c700823c6438690b105ce0e7411f88c9117a1edc10c835b2a620da4a9290b91ed6168ca474041800a572408990b9067a430201ec00504d6291c45d91810d0625dc1798f18805b00140658031000643343c7802d002a001402090c72136201401e40418502010201ec005218e138484d904f0dba010c00190cd2c1e41bc81286b5020e1c343b290b1000a426c81282e7007a0e7478c8241003a339201ec005204a426c130839d24020a5ca9883692a4a0f7c8f58f6a80771ad42174031800a000c8668791000a00c400190cd082a391437890c102263c640c596f88063001400190cd082a39143c890c1005a045400a98131d91000e001803b006200be13b809680070014827803b012e001402680511c8a015c860803d00620a0c86384ab005e3c643fd81450cfa000c0ef402f800a015c86080511c8a00c414190c70956426c026803b007a0154764802f01c626b40b582e505ea41bc1cc8681024242c202ac005007600c402680511c8a0a0c86383452172015432a404d800a0144722803b00ae4304018811502263b2478c804d0ca9014601d808d006100ee0028057218200f40188dbf1b8201847648081007604547228fd70582021c140804700c61c3483795990136426c858872f014e180c0d082ef05361aec46c904f22d6170a01dc005006200ec722803d05022a9a01dc00500ee00ec827800500620b04028906e8077001404080611d92015c01e80310eba0b0413b915106125be48378aa51ad61bd417784412162060401d84430ec22ad201dc00500ae4304863803d00621d746e08aad00761f6407d4081800a01847648057218200f4018875d1e32029429681110296413c04e8e4500b23e4c040409d8412011c13c80d480c30b4c0184057800a00c402b82c100c23914046c281012d018600280770062015c160809700c242e40689171096e4ef40164061800a00c402b82c1012e0a0c863915f209e1b7c01e86b309520184276821e80c3001401880570582025c14190c72136457c827803d01ca3b2440280b280af001401e803120de015c140828304ee426c72290c7209e535402e82eb00a2) (q (ReplayFast.packedGroup 6 0x4e744338b2f27d6009a049d121002a02c4bbf92430a6e0a4c3108fad004e00043c480cd0f261fb4abe841080b7448400a8c8b19121ed432c805b165a5dfc3cb800080ab009400e881f037202bc00a864d001a17cc3279243004e00043a4963718161eb441889c311560ec495e93eb165900960579121002a02c40068b8116f22dec0128b6700aa193c921802715ea01ec26e889725164fd407495a301b101565c087dd2ad22df46e289e9129605b49458af507264fd2012c0af22422dec00a8b7901622e040068b051c0e506c3ae8abf0a7500760068055003a2b1c63a80b118ee2dcc0128b2900f62dcc0588c77002a44846378c71019a1b6429d941b18b6277407495a301b5009600681f3002a44846378c7116220334a188c72803b02bc9af8027259e02c4005843d0386176c2e687f3268203a400e8093004a4fb45af4025904e003400f8ba3183a009458993eb13ba2274614888b1fc6519c6134093970230bc00f8ba2803b10f42ed800b268202dc07487f30b9a171c01392cf016202d40738663001a0b941f8809317022cd4633801f0bde01ec0b682a301720374444889b1c1648cc4ce8133189e007429d40dd80f62e04a3380bf802a323a05cc01308b2027c96440938b9a176c21e93410fe6198c2e382e507e203a401392cf0162003404180130866116404f8e1b226e08e48908c60810703740c5406580fa004a02dc14102da1f741e5819680ab024c5b980930cce5f6c673400d959602e4643811f16ee02bc00a8c7d019a0194640808317720154172800d188a051c02d8b2b03e614dc7398d191f5a017a02dc06519022ddc0068c45028e02bc0c38161017e31747c88433013e016a05fc00d188a019447e8c80801b019464080af00aa020c5dc80b9190e2ddc00a8c7d001a2cac2f380bf18ba43b45ee935d03161eb43e040bf96ee02bc02a8083177202e4643801518fa00345958065190245e4a0b899118d900360ba81f317fe439c29b8e7302aa57dc0748c7f001a062a032c0af2606193c0418bb924862cac03280b9190e207402a8849190a15c43e5979918fe4d7462e846d002501962a680b9190e01540578b77188a04fc00a857118fa31fc06680ef0ec250dc45b401d8be6076432791ed1122083c00e852b0dca019414440b981062ee40578b77002a448463e8c7f026e192c06680b9190215fc05f8b2b259e31b40dc881f00021d2477840bf96ee02e464080af002a31f406680b11576321205cc0af002a31f48908c7f09b604dc0418bb916ee161432780b918da00043a4870481072ddc0da8055015e020c64280b1190e5f544588def002a4af463e40839092321c0578b77002a448463e85ad18fd01560038c24802702bc5ab80550026020c2b8857917c22f7409280071799020e5ab805510922f9c00a8bdf00264c0c5f181411a7e2a9c5ee80bf010504ee0a088a303910496553920701de251400a888d024a600205fc0150559004e5ab801502862f740928b03154e01545128013173606d400a8bdf0c9616b44248be117ce15c49818be30bc61184925910d017e164a009c01502860ab45ee8bdf160601540f9813b162214dc2b88be301d22f842f1846127ea136c009414380aa34fc0f7413b90924c5c5f3405596ae04ec5ee801517be2fa40588be722422f840928aa728622f8c58880191736506c0f98bd508b22c0c02a817c827700545ab8be901622f9c9c49121240a2f845f195010bca04ec3a4800082772f7c26d8125154e16b42a98b9b286a07cc0a08b0282732fec02d4129a45210f4094800a8263204440b87e90a5d04be7d48708800b00140fe412d800a0e0a095c005302d049e002951e8247001435b4103800a040a090c00529c1043e00282bc821b0014ba74107800a5c4207fc005098d03ee002973881f3001415940f7800a5ae207ac00511f10396002825481c7001417640d5800a1dca065c005075503260029016818b00149e2400b800a002a05cc00528f102d600296408167001453e40ad800a5b92054c0052951029e00294bc814b001474d40a3800a33da04ec0051d8d023e0028ec0811b0014761408b800a38fa043c0051e2902060028e4680df0014765406d800a407a035c00505c501860028e1480bf0014737405d800a3d9202dc0051be901660028f6680af00146634055800a3692029c0051a3501460028ec4809b00146f24043800a3902020c0051c3900fe0028e5e807b00146f6403b800a3baa01cc0051d6100de00284c702261242018c5ff0355008e01180c501622b52011c0c50ff2009c54b802300b6163c01b8ad08047009c5519121159e2a5c00a8acd27da4a6c55c8b93158a008c213848b247a22d4a308aca805b00147238e411bca1ca42e9401d856214ac9064001800a44840008007003a00b401882e30076062a018c001002a604c0c5402d8002062c00e8031000202c400a800530261e3c1408e431c6a0c5c6f2401d800a00c400380012242005400e820902a6062cc09828305021e6c0169816803b001c000818b000a02c400a9813002e0b8c00e820d0e964c0c3cd87f10fda565c38b851080630014003800101620054018930300721e6c38b818b0506604c00b844d05c6565c40482aa80730014018930300ee00048908015007a00fc1719813007100fe002938f03161e3cc0986a103fa) (ReplayFast.packedGroup 6 0x55401540898a76212404440bf8c3e1e7c00685710a86125c0318101004657f43be80470122448400a81f30f365dac05f871f01ea004a05fc53b0136022205cc0f70315026e424801c81132e0c59b8e851921018e2b89303008e02440358571002a018c9d3804f091e0ca2032c02300ca0032031c047012201ac00a981300c6579c0068047012201ac2b880150316024c996861f298e00143c786c50f8a02241078ae50205024e006877f0009018eaf3800d0122006c031818b00ca008a031c04701220082023c0910ae2005405c864f271e02fc00680470046018c0c5801300fa006c00a80b90c9e02fc0068571008e4e3c00285710122005405c864f271e02fc00680470126018c0c595ad0da6008c009807d0c3e531c104878f0e4a150c04485fd0a5e17640d981af0271018e03180968127011c05f800d002a02e4327938f0ae2024c031c2830009011e05c861f0ae2018c2a28497008d018e0318047808e02fc140809a817f005405c864f271e187c2b8848f0bf61e7c3c784cc817b07ccb0840b9802a48f48b8800d017215c405e80970502001205ec015247a45c405c85710316003433885ff013e001205cd23d0ae24cb414193030ce217fc04f877f0122029e219801a81231e542b880150122559400693032bfe0012048c0a70ae2005404886010bd64c0ca1295cb017202ee0c5809e817315c42ff97530ce2068c30f80c30206531c1074091ab96024400a834d0ae24c0c00a8091284a003405c802322421524a67870d0132049c071855d106e3242048c0b9004644842b880150d1e1b3c365878b0a92601ca67870d0132049c071809101ca20dc28940b98ae219e433b85c50c3e1e2c2a140a788c60b6a022c5712606005405386d7284a01140359813016b062c71540458ae20084080818b0089029e2b89303002a4cbc02490f928fe018c03580d707d60b1a050c0150f0d026609680a68127025c160407f89a2003202dc553010d01560c58012803b2b5400e8ca100aa016c2af8561191e024c006405b800e30bc00e83a117862e040da8ca10c8201fc00685e903a6421c54a805a80ff015400e8ca100fe323c049d0552d4101fe5c0801d07422f0c0da8ca10c82001c61780eb03ae033408e4055800e30bc00e83a1178603ac0fd8ca11702325c08585591dda01542ba9287191d01560038c2f192e2e0400e83a1178632842ac860d194a00342f481d3152a015202dcca500ab31dc94d8c66803b001c6178b81002a323c00e8bc3036a01542a98c972242329452b97d480ab00745c08bc3000e30bc07581b5002a323c066951722423294216912c803b2e0400a8c8f019a192c0128007185e07cc59a809300aa325c07784db00b600749028c9d006204ec63b928b2e1248a202dc007185e015464b80ef0126016c6338015191e32941cb84290fc622dc4a189cb0815015601281f3166a015402d8c67000e30bc8908ca5085215c40128b81002a323c066807e8127016c63380251702005464780cd000e30bc2a685530a16325c8908ca5085201fe24785fb002a43e40f3972d011d016e01281f3166a299c0c0802700aa17ec2bc923d0c3a187c02d80c10d7a47ec3f785af0aaa46c423a86d50da202ec03f405b80aa15e49818c9d0bf62e0400a8c8f019a016c24790f92e5a014202dcb81019a001c6178c97072e03bc45b928b027501565c08015191e03340038c2f001a142c69a8c9d260615c464b803981de5074a864027803a48f4310885a804b2e045888c9d004a325c261856d191e00340668571039d009605f8b81000e30bc9c4800909963292004c025003a198c00a9121001217cc32793030c9a15340138bbb2a7e2ef426d8031176a209c9f690d902162e4c01f4031a8520f4c0004027803a00242c780231622005401280b1001a06d40138019191e0c9462f929b0fe62c6c0de8028804f008c8908015004a32240668027253650bc63897cb1851009e012801d0012163c01180152242322406680b1192e193c2f98c61004e05640d980e1078a00e2013d12114aa4c0c3278585002a198ca8391ed11fe45c4368812d074602f400384468013448400a8025016200740068009004607d402a81b5006217fc0118015295602c40138c9d19160c945ad8e772cde318a013c0230aae00540588027191e0c9462f929b0fe61ed46378a2b103e11c40004055a242005405880548013448400a802501620074006800900ab2f0c5dd953f177a50c45df40098046448400a8025016200340da80090063325c64480a1192500260118025002a52ac058800d001232740138c8e801300342448025004606d400a94ab003a0c946ff800916b62eac73b802700ee05a40998031166100260119121002a02c4006800918be46b43f980c6804f0334a428461126257d2012c01d001a00545bc912116f6136c2a78489169602c45c08a972b3a0c944a28b6711724a6ca178b73181e2d7a00ec01d004a06e40578015224202c40068055192e323c26d854f004e00043a48e4e80ab009400e81b9015e448400a805500b617cc3279303004e00042a687492c6e02646308e5118bd016e02a8025003a06e40578015001a016c62f8c8b160a03c202dc0b1012604d47dd8953115a4af40134055804a007440f81b9015e193489080b1001a015402d8093026a15fc7dd894b12a6))) (q (q (ReplayFast.packedGroup 6 0x1934172800f0a525b4c7d68175004603340188b11193e010401f893e8083154c077865f2a1a57b400684870af22534681801d0bba1ed47d58ed8807f154c06684db126657d4282845f0e9211840068579115d00c640e803324760f9200fc2e5001e14a40578023002a042c0188bb3178a2eec00f881d0af23a24006403185ca003c29480af0216113c01180150062109c60988b5128600fc6488761103a24ba01fc0ef0aa654340028f208063003c0578023036a03bc00a8c5f18d2192c26d8761103a1f44be8401f85ca113c0778bb31776308c8dd400f815e00c4006802f002a006c6448c61007e02c49c49205003a07cc6498023177a17943ce87b5019a06d41c581b3001e5f2c009813318e2007c10e403f8062003400d8c61002a32242bc802f193200fc5de81f3262e026a01fcad9004500c601880af007e006c64c403f815e126c0044031815e008c4198015003632242ae80cd005e126c172803103e65b4c7d68b111926528c9e54031802a006c64480cd18c210a41728b93177a06d4896402f815e00c400a801b007e00bc64c8c61191205b4021800d0bde01046498023019a03f40238193266a04cc0d98f2f27d60072023c89d11162882020c0af003600546448e85004500be0578031002a010462f8c910fc610a440e87611072272c4a18849005e0072020c03f015e00c400d80150c96136c0238c69007200342bc85fb2606327c01180cf019a03bc02080370276004c22f928b0e42133424395ec8073008c0668038808f00fc3b08043001a4e844a2888d004603348c44043815e212469f801c807f02bc0188b23166e006c5978015165a20741f289cb1286008c019c5532b1100c605782e5007e279400a801b00122cb459785792712192c26d802303ea03342a9803100662ca201fc0af01620074172801b001215e49028135127a05044a589532256219c456803f113e28f46308c5b24362ecc019c129207a020c9af87150066037a020c119110a2224945889b0a6216c43f0402f804634fc017403f830e00749c2853a807b006c0574037819a01c4afa40218be601ec2a9880500422224510402fa40e0032016c07900a9008644d84af26ea064200bc48928bd00468ce80ba801f191c88186e8800703cc00140058af20032001c0170022003c0108003000a1e6406480af0af20034254808d057601b2002c011001e0014057804b008d008600787970041005e0078017000a00bc00880af0af2008c006807d00c500863ca80048023004407f812b001e025c1418020802300443ca8011001e00863cb8004802f0a0c04b4011812e000c057804d057601848af825f0079003e0168003012e097c01b80af001e013415d804100c1003e0578037012e097c016804f008602bc01b809704be00b400180670142000400d8047001e17ec2bc84d50dde1e6a007c01b0ce6028c32f802122e2003c0088017168a182415493bf007e193c31b81c31725019e17282ff06020c1418180a5011e01bc01f87290dbe103c5e84043808602ba027c06b008309dc01e4037806e604c287804f005a33f4011810d01f6044c32a80ac806f604c0578573025e45b2016c041000e1e5c0508795005a00dcaff965b001e02bc2fd91d704ba4abc00e8043024101068ca803780ce02ba016c02d000a048c057801526064e3a016c013000a062c0508037001a45c40108011009e00b402080ae805b000c07b80f9019212ac0164021a2e24f8498c8020806f00140c580a10046001c01b808501aa034c034800f0022042400d939703fd01a69c7965b231a1b440104037800a062c0508023000e034cc09938f006e01a407b8107022604440264069acb600440cd4037806e0262031c03d015d010600a80672bfd00f600a803d0026062c14498130082010c00a809d0152007469f800d22e212a40464043802a01a2020c015302601a4026403d800e1e543cc878f015e000c00a801b008e010404080430e521fec01e80131f5a0a0c016c02d00c1011e3ca800100461e6498180150026062c14187210e3e008400693bf05b203dc08a84a50119001626880050019008e01180ae808b17ec006402ba61a0032012c00702b9006e0118025001a006c3c79806803702440238015003657f4012800d0bf6123c2b884cd284a1b440224025803602442b8849b0056083401282c70202007498b85fd03e6027c38f81310e821e6a015c01b008e024400a806b08c602d2012c49b004a061c00d809f0056062a012c49b0036011c0488571002a0094015818b1c5601acbbf81008057006c023809108c6025c143810e804b126cbf4809f165a157405c401b805600943b8876b2bfa018c3be820d008e02448908571002a022424b960f0f1e024c045818b004601940098cd7097e0b2c04d852f0035022e00680f9019203dc00884ab094611fc0454093858e018a044c089004a15c403187190ee200ac3b595fd041a02440c582c700ca006c2978092811300942b880630e3200acafe8091002a4efc0c581012efe029a015c025091e17ec53d4025abfa018c0238571002a0b1c012932d005600342fd95e722961c5446b81168057018c01295fd0ae24cb408080bd003a008c8908015011100960318101058e008cafe820d224215c400a861f0a86151c3cf85c5092e02dc00680bf1ce600940448fef2cc2) (ReplayFast.packedGroup 6 0x64005802f0a020afc016400b81a200ec005803f1f4e4a4c2eb800c8003034401180af003600040048005006e00a408580868013034405780070162007400d8021004a008c0048001001e4fd40218945002622e40148003064a303c00f8018801303440578007016200742f6802500360084011803d285e00643ee800900260a4c00180ed02de107400b4009815e001c058801d003600840118dff0086000c07495a2800f02bc00d80230012001c000400981a2004401280af003600840118047002600d401c8009000e4bac0078031003100d60688047002600a40018011015e006c010802527ea251445c8007001e00d43b096c880530344057801b0042009426d8023006e0754014977f1622001400a804127e9011e0688011004a02bc00d80210046010c01c8009000e003c01880ab0031010e06880af003600840128023027a4fd2020d28b08c2178c03a403387be0412017c3df005d002e0058032807f4d7c019403da7da00ca01dd03d006500e600e8849002100de01285530041000600080d8806b0004258402f800255da014c00112d500860008b7a803300045b3401580022df2009c00115e900460008b82801f00045af4003969600060578015004a00f40078023002600740178003000e02bc000803700322eb2001c003005202bc3278023248616d493f8010802702bc3278023019a00ac00181b3000200e40038019175a490c589807b287e0f341e18021002500be00181b3015e193c01180cd0056212464c8019178a490c56e8b36801f00bc057801b000606cc00080250072001c0078c2b0046051c06685ad00be2eb46be8d8b021214da017c02f001f008c0008003015e001c613801b007206cc5fd8161001e154c0028058805f02bc00d8023007600bc01a91bd0a6d00be057802f000a00ec00181b3028e00040629591000e01742308c26805f02bc011801b00025dfc003802f175900ee0018d7d21a500d65df94a7192500be0008c270b5a00da001c003015e0054012c0070069000e0018001004a001c5d64025815e006c01185ad007100867c88c1c803f4a6c01940038006008a007c001162630ac7428c268007001c057800303e62c440ba801500360004613803718560334007801d21ce4c5c03b86d90009003e057801b006e00540008c2728620014bbf400380060074007802f000e00460578015003600045898c27183a00dc06685530be202bc327802b27d601ec244889d12520084259400f803a00bc0008135000e2c4c9188c1c800700bc00780030316004c00f87cb000e004200fc0af003600e400a8001000e2c4c6138c1d002201e41e3864f05c200aa008c0af003600e400a80011626309c615801f08c2117c002800900fd003e057800f04be4d743d687cb0002001c0128b130f8230aa007c03b0bae17f400a837f1cf200140048811002201248d7800e807717f479e82a5102d00be057802f00761fac01f8f3d06fe0024055403f815e00ec3f585fd03023cf400d8013007202ac01180090fd601f42ab8799051900ee00380af0002009c6a5402f815e00040f98b0511aa00bc6184039800e00de0008c28806b309c0008b78805700140154033800e30840008b72801f4e3c0f2918c801b0034aa4800e803f192c01b400d89aa0032008c4cd0019003e267800c80131c740064001815e006c007800900022ef400a8c891a3e008a007c01b001200041728bbd18e22e4c0088c9300663124007834300120004172810b1726197c01d805303ea5b8c2ff8c99109200747c88371003e2ac2019c1b50f3a4a8c2d993288023008c00082e514aa197c00785850c9e17cc0088b2f02f200cc64c87f3086e02cca8995b126ee01cc9638150806700240008bbd036a5f5445880151bde4af464440118be6193c004818725710026000800f001200f40088c7122f2493400e884919310046000803d001e02bc0138c991042108c01981b901a232240c0866505ca008c95e8167114624144a38849065a00742fe87eb1f2200448ce806500ae4ce2019c001007a02bc00782e50a7207cc64c802fa3ce026a004c0af003600040048b2f015e008c0178c49027e00542bc8c89260603341508c92805f000400480af004603f40068b2f002a32240668e8519262b9c5cf804c801302bc000800f05ca07cc01e801523ce4e24588853719123eb40118c930fa6528c68c80cd019500060578023000200cc0064001805e007400480010b5a48440668849007250c454d93c7193d00ce000857909da14a401180ef019a154c04382e51f5a0142004c00f004e002400080230aa60b94294810b172615e4043402f8002003c01180ef019a3e448ce80230aa60194006811b25624fd200fc03504b10006011801500023244007801f001a481c4a2888d109200747c883770025007e00a80011922003c04d871d015500060078009247a1fcc31084170001003e172802f001e14a432c80af002a008c077801f001202c49028579003a5dfc085805b18be2eec645816f18261f740da838b0afe17944598013125a0254aef401f85ca00bc0078529015e008c00a801f03e65b4c7d6864d0082317c63488490066007449f9159007e318a020c02f015e007c0f98175001e008c00a8041192220741f2846d1396004c4a192072f6a0032020c0af002a00bc2ff801f03e6)) (q (ReplayFast.packedGroup 1 0x188431c80150afe000401e927f103e00cc6048002800303440578009008a001433c800701624c0c00e8025003600840118037001e000400981f5004e) (ReplayFast.packedGroup 0 0x1a2008c057801b006e008401284db000e0024002802b2606)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43814 : (runProg 6 (evenMask 217) (s43814,get4 s43814 0) p43814).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [40] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 27] [40] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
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
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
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
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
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
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  intro h16 h30 h32 h62 h64 h72 h78 h88 h92 h96 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s43814 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3067,Z7412,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4156 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1514,(R (R Z5421 u32 32) u96 96),Z1514,Z1514⟩,⟨(R u107 Z2276 107),(R Z6768 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z162,Z3388,(R Z7700 u30 30),Z162⟩,⟨(R u88 Z1027 88),(R (R Z4733 u72 72) u78 78),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1780,(R (R Z5755 u32 32) u96 96),Z1780,Z1780⟩,⟨(R u49 Z2493 49),(R Z6925 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z344,Z3582,Z344,Z344⟩,⟨(R u88 Z1176 88),Z4939,(R u88 Z1176 88),(R u88 Z1176 88)⟩,⟨Z1965,Z6076,Z1965,Z1965⟩,⟨(R Z2651 u56 56),(R Z7119 u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u107 Z557 107),Z3774,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1350,(R (R (R Z5154 u32 32) u78 78) u96 96),Z1350,Z1350⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6418,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2831,(R (R Z7298 u16 16) u30 30),Z2831,Z2831⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u45 Z3121 45),(R Z7455 u30 30),(R u65 Z28 65)⟩,⟨Z922,Z4232,Z922,Z922⟩,⟨Z1586,(R (R Z5532 u32 32) u96 96),Z1586,Z1586⟩,⟨(R u109 Z2316 109),Z6801,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3439,(R Z7750 u92 92),(R Z193 u72 72)⟩,⟨Z1070,(R (R Z4767 u72 72) u78 78),Z1070,Z1070⟩,⟨Z1847,(R (R Z5780 u32 32) u96 96),Z1847,Z1847⟩,⟨(R u113 Z2516 113),Z6957,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3649,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1194,Z4988,Z1194,Z1194⟩,⟨Z1992,Z6156,Z1992,Z1992⟩,⟨(R u120 Z2673 120),Z7146,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z596,Z3825,Z596,Z596⟩,⟨Z1375,Z5202,Z1375,Z1375⟩,⟨Z2200,Z6526,Z2200,Z2200⟩,⟨(R u113 Z2921 113),(R Z7321 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3260 u128 128),(R Z7526 u92 92),(R u1 Z45 1)⟩,⟨Z958,Z4512,Z958,Z958⟩,⟨Z1616,Z5592,Z1616,Z1616⟩,⟨(R u45 Z2333 45),(R Z6850 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z247,Z3493,(R Z7783 u30 30),Z247⟩,⟨(R u88 Z1122 88),(R (R (R Z4828 u32 32) u72 72) u96 96),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1876,Z5986,Z1876,Z1876⟩,⟨(R u49 Z2532 49),(R Z7001 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z472,Z3683,Z472,Z472⟩,⟨Z1279,Z5030,Z1279,Z1279⟩,⟨Z2041,(R Z6252 u16 16),Z2041,Z2041⟩,⟨(R u113 Z2720 113),(R Z7186 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3877,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1415,(R (R Z5272 u32 32) u96 96),Z1415,Z1415⟩,⟨(R u107 Z2226 107),(R Z6588 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2975,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3326,(R Z7592 u92 92),(R u1 Z100 1)⟩,⟨Z991,(R (R Z4569 u32 32) u96 96),Z991,Z991⟩,⟨Z1742,(R (R Z5665 u32 32) u96 96),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6893,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R Z296 u72 72),Z3527,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1141,(R Z4875 u72 72),Z1141,Z1141⟩,⟨(R u109 Z1924 109),(R Z6037 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2590 49),Z7047,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z508 u78 78),Z3733,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1311,(R Z5108 u78 78),Z1311,Z1311⟩,⟨Z2067,(R Z6316 u30 30),Z2067,Z2067⟩,⟨Z2807,(R Z7255 u92 92),Z2807,Z2807⟩⟩,⟨⟨Z752,Z4076,Z752,Z752⟩,⟨Z1477,(R (R Z5375 u32 32) u96 96),Z1477,Z1477⟩,⟨(R u43 Z2243 43),(R Z6715 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3015 43),(R Z7377 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3076,Z7421,(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4168 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1518,(R (R Z5454 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u45 Z2298 45),(R Z6773 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z166,Z3394,Z7716,Z166⟩,⟨(R Z1039 u92 92),(R Z4745 u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u43 Z1789 43),(R (R Z5761 u32 32) u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2500 49),(R Z6929 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z349 u72 72),Z3594,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u88 Z1180 88),Z4946,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1975,Z6088,Z1975,Z1975⟩,⟨(R u120 Z2659 120),(R (R Z7128 u30 30) u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z568,Z3799,Z568,Z568⟩,⟨(R Z1354 u92 92),(R Z5166 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6430,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u120 Z2869 120),(R Z7302 u16 16),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u109 Z3150 109),(R Z7459 u30 30),(R u65 Z32 65)⟩,⟨Z927,Z4280,Z927,Z927⟩,⟨Z1590,(R (R Z5544 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u109 Z2321 109),(R Z6809 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3455,(R Z7764 u92 92),(R u1 Z206 1)⟩,⟨Z1089,(R Z4790 u72 72),Z1089,Z1089⟩,⟨Z1853,Z5815,Z1853,Z1853⟩,⟨(R u113 Z2520 113),(R Z6982 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3656,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z5002 u32 32) u96 96),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1996,(R Z6198 u30 30),Z1996,Z1996⟩,⟨(R u49 Z2682 49),Z7161,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z612 u92 92),Z3848,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1385,(R (R Z5212 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2204,(R (R Z6536 u30 30) u92 92),Z2204,Z2204⟩,⟨(R u113 Z2937 113),(R Z7325 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u64 (R u62 Z3265 62) 64),(R Z7532 u30 30),(R u65 Z65 65)⟩,⟨Z967,Z4524,Z967,Z967⟩,⟨(R Z1620 u96 96),(R (R Z5610 u32 32) u96 96),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z6854 u30 30),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z258,Z3500,(R Z7788 u30 30),Z258⟩,⟨Z1127,(R Z4851 u72 72),Z1127,Z1127⟩,⟨Z1882,(R Z5995 u30 30),Z1882,Z1882⟩,⟨(R u113 Z2552 113),(R Z7005 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z483,Z3691,Z483,Z483⟩,⟨Z1286,(R Z5061 u78 78),Z1286,Z1286⟩,⟨Z2047,(R (R Z6260 u16 16) u30 30),Z2047,Z2047⟩,⟨Z2734,Z7200,Z2734,Z2734⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z3881,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1422,Z5300,Z1422,Z1422⟩,⟨(R u107 Z2230 107),(R Z6596 u30 30),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2987,(R (R Z7357 u16 16) u92 92),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3351,(R Z7598 u30 30),(R u65 Z118 65)⟩,⟨Z998,(R (R Z4580 u32 32) u96 96),Z998,Z998⟩,⟨Z1755,(R (R Z5671 u32 32) u96 96),Z1755,Z1755⟩,⟨(R Z2457 u16 16),Z6899,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z300,Z3540,Z300,Z300⟩,⟨Z1160,(R Z4882 u72 72),Z1160,Z1160⟩,⟨(R u109 Z1936 109),Z6052,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2604 113),(R (R Z7058 u16 16) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z512,Z3741,Z512,Z512⟩,⟨Z1321,(R Z5129 u78 78),Z1321,Z1321⟩,⟨Z2077,Z6350,Z2077,Z2077⟩,⟨(R u120 Z2815 120),(R Z7260 u30 30),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z772,Z4092,Z772,Z772⟩,⟨Z1494,(R (R Z5381 u32 32) u96 96),Z1494,Z1494⟩,⟨(R u43 Z2247 43),Z6725,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u107 Z3033 107),(R Z7383 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3100 u92 92) u128 128),Z7442,(R u65 Z20 65)⟩,⟨Z883,Z4192,Z883,Z883⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R Z5467 u32 32) u96 96),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2306 45),(R Z6777 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z181,Z3412,Z7730,Z181⟩,⟨Z1046,(R (R Z4751 u72 72) u78 78),Z1046,Z1046⟩,⟨(R u107 Z1818 107),(R (R Z5767 u32 32) u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2508 113),(R Z6936 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z357,Z3613,Z357,Z357⟩,⟨(R u88 Z1184 88),(R (R Z4956 u32 32) u96 96),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1984,(R Z6108 u16 16),Z1984,Z1984⟩,⟨Z2663,(R Z7137 u30 30),Z2663,Z2663⟩⟩,⟨⟨(R Z586 u16 16),Z3816,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1358,(R Z5180 u78 78),Z1358,Z1358⟩,⟨Z2175,Z6440,Z2175,Z2175⟩,⟨(R u120 (R u88 Z2876 88) 120),(R Z7307 u16 16),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u62 (R Z3183 u30 30) 62),(R Z7492 u30 30),(R u1 Z37 1)⟩,⟨Z932,(R (R Z4384 u32 32) u96 96),Z932,Z932⟩,⟨(R Z1596 u32 32),(R (R Z5550 u32 32) u96 96),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨(R u109 Z2325 109),Z6833,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3462,(R Z7772 u30 30),(R u65 Z226 65)⟩,⟨Z1094,(R Z4794 u72 72),Z1094,Z1094⟩,⟨Z1861,Z5840,Z1861,Z1861⟩,⟨(R u49 Z2524 49),(R (R Z6992 u30 30) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z455,Z3671,Z455,Z455⟩,⟨Z1257,(R (R Z5015 u32 32) u96 96),Z1257,Z1257⟩,⟨Z2018,Z6218,Z2018,Z2018⟩,⟨(R u49 Z2699 49),(R Z7177 u16 16),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R Z616 u92 92),Z3861,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1401,(R (R Z5237 u32 32) u96 96),Z1401,Z1401⟩,⟨(R u43 Z2212 43),(R Z6545 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u62 Z2952 62),(R Z7329 u16 16),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3317,(R Z7536 u30 30),(R u65 Z69 65)⟩,⟨Z980,(R (R Z4558 u32 32) u96 96),Z980,Z980⟩,⟨Z1624,(R (R Z5616 u32 32) u96 96),Z1624,Z1624⟩,⟨(R u109 Z2357 109),Z6869,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z265,Z3506,Z7797,Z265⟩,⟨(R u88 Z1132 88),(R (R (R Z4862 u32 32) u72 72) u96 96),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1886,Z6006,Z1886,Z1886⟩,⟨(R u113 Z2556 113),Z7012,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z489,Z3712,Z489,Z489⟩,⟨Z1301,(R Z5066 u78 78),Z1301,Z1301⟩,⟨Z2051,(R Z6280 u16 16),Z2051,Z2051⟩,⟨(R u120 Z2763 120),(R Z7238 u92 92),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z3980 u72 72) u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1429,Z5333,Z1429,Z1429⟩,⟨(R u107 Z2235 107),Z6638,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2994 u126 126),(R (R Z7363 u16 16) u30 30),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3359,(R Z7602 u30 30),(R u65 Z128 65)⟩,⟨Z1005,(R (R Z4588 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1770,(R (R Z5710 u32 32) u96 96),Z1770,Z1770⟩,⟨(R Z2482 u128 128),Z6911,(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z319,Z3559,Z319,Z319⟩,⟨Z1164,(R Z4902 u72 72),Z1164,Z1164⟩,⟨Z1947,(R Z6062 u92 92),Z1947,Z1947⟩,⟨(R u113 Z2614 113),(R Z7066 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3760,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1330 u30 30),(R Z5135 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u120 Z2083 120),Z6372,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2819 120),Z7270,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z776,(R Z4124 u78 78),Z776,Z776⟩,⟨Z1498,Z5387,Z1498,Z1498⟩,⟨(R u43 Z2252 43),(R Z6748 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3042 107),(R Z7390 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3104 u92 92) u128 128),(R Z7449 u92 92),(R u65 Z24 65)⟩,⟨Z906,Z4212,Z906,Z906⟩,⟨Z1572,Z5485,Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z6788,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R Z189 u72 72),Z3433,(R (R Z7736 u30 30) u92 92),(R Z189 u72 72)⟩,⟨Z1064,(R (R Z4760 u72 72) u78 78),Z1064,Z1064⟩,⟨Z1833,(R (R Z5773 u32 32) u96 96),Z1833,Z1833⟩,⟨(R u113 Z2512 113),(R Z6949 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3635,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1188,Z4982,Z1188,Z1188⟩,⟨Z1988,(R Z6133 u30 30),Z1988,Z1988⟩,⟨Z2668,(R Z7141 u30 30),Z2668,Z2668⟩⟩,⟨⟨(R Z590 u16 16),Z3821,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1362,Z5197,Z1362,Z1362⟩,⟨Z2179,(R Z6498 u30 30),Z2179,Z2179⟩,⟨(R u120 (R u88 Z2885 88) 120),(R Z7314 u16 16),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3237,Z7520,(R u1 Z41 1)⟩,⟨Z941,Z4448,Z941,Z941⟩,⟨Z1612,Z5585,Z1612,Z1612⟩,⟨Z2329,(R Z6843 u92 92),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z233 65),Z3467,(R Z7778 u30 30),(R u65 Z233 65)⟩,⟨Z1105,(R (R (R Z4816 u32 32) u72 72) u96 96),Z1105,Z1105⟩,⟨Z1867,Z5956,Z1867,Z1867⟩,⟨(R u49 Z2528 49),(R Z6996 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z466,Z3677,Z466,Z466⟩,⟨Z1270,Z5021,Z1270,Z1270⟩,⟨Z2029,(R Z6235 u16 16),Z2029,Z2029⟩,⟨(R u113 Z2713 113),(R Z7181 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 Z628 45),Z3868,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1409 u92 92),(R (R Z5268 u32 32) u96 96),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2221 43),(R Z6572 u30 30),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2962,(R Z7347 u16 16),Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3321,(R Z7579 u30 30),(R u1 Z89 1)⟩,⟨Z985,(R (R Z4565 u32 32) u96 96),Z985,Z985⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5644,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6886,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z283,Z3521,Z283,Z283⟩,⟨(R u88 Z1136 88),(R Z4868 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1890,Z6029,Z1890,Z1890⟩,⟨Z2575,Z7025,Z2575,Z2575⟩⟩,⟨⟨Z501,Z3719,Z501,Z501⟩,⟨Z1306,(R Z5080 u78 78),Z1306,Z1306⟩,⟨Z2058,(R Z6309 u92 92),Z2058,Z2058⟩,⟨(R u120 Z2776 120),(R (R Z7248 u30 30) u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4012 u32 32) u72 72) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1437,Z5360,Z1437,Z1437⟩,⟨(R u107 Z2239 107),Z6676,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2998 u126 126),(R (R Z7367 u16 16) u30 30),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨Z158,Z3378,(R Z7691 u92 92),Z158⟩,⟨Z1018,Z4628,Z1018,Z1018⟩,⟨Z1775,(R (R Z5716 u32 32) u96 96),Z1775,Z1775⟩,⟨(R Z2486 u128 128),(R Z6921 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z323,Z3574,Z323,Z323⟩,⟨Z1168,(R Z4918 u78 78),Z1168,Z1168⟩,⟨Z1956,(R Z6068 u30 30),Z1956,Z1956⟩,⟨Z2628,Z7092,Z2628,Z2628⟩⟩,⟨⟨(R u107 Z548 107),Z3764,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1340,(R (R (R Z5149 u32 32) u78 78) u96 96),Z1340,Z1340⟩,⟨(R u120 Z2092 120),Z6406,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2823 120),(R Z7293 u16 16),(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z4144 u78 78),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1507,Z5400,Z1507,Z1507⟩,⟨(R u107 Z2272 107),Z6758,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3052,(R Z7402 u30 30),Z3052,Z3052⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3068,(R Z7413 u92 92),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4160 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1515,(R (R Z5433 u32 32) u96 96),Z1515,Z1515⟩,⟨(R u107 Z2277 107),(R (R Z6769 u16 16) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z163,Z3390,(R Z7701 u30 30),Z163⟩,⟨(R u88 Z1028 88),(R Z4737 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1781,(R (R Z5756 u32 32) u96 96),Z1781,Z1781⟩,⟨(R u49 Z2495 49),(R Z6926 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z346,Z3585,Z346,Z346⟩,⟨(R u88 Z1177 88),(R (R Z4942 u32 32) u96 96),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1966,Z6078,Z1966,Z1966⟩,⟨Z2652,Z7122,Z2652,Z2652⟩⟩,⟨⟨(R u107 Z558 107),Z3793,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1351,(R (R (R Z5156 u32 32) u78 78) u96 96),Z1351,Z1351⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6422,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2833,(R Z7299 u16 16),Z2833,Z2833⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u109 Z3143 109),(R Z7456 u30 30),(R u65 Z29 65)⟩,⟨Z923,Z4252,Z923,Z923⟩,⟨Z1587,Z5541,Z1587,Z1587⟩,⟨(R u109 Z2317 109),Z6802,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z194,Z3451,(R Z7752 u92 92),Z194⟩,⟨Z1077,(R (R (R Z4774 u32 32) u72 72) u96 96),Z1077,Z1077⟩,⟨Z1849,(R (R Z5782 u32 32) u96 96),Z1849,Z1849⟩,⟨(R u113 Z2517 113),(R Z6961 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z406,Z3652,Z406,Z406⟩,⟨Z1200,(R (R Z4992 u32 32) u96 96),Z1200,Z1200⟩,⟨Z1993,Z6178,Z1993,Z1993⟩,⟨Z2674,Z7148,Z2674,Z2674⟩⟩,⟨⟨Z602,Z3830,Z602,Z602⟩,⟨Z1381,Z5203,Z1381,Z1381⟩,⟨Z2201,Z6528,Z2201,Z2201⟩,⟨(R u113 Z2924 113),(R (R Z7322 u16 16) u92 92),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3261 u128 128),(R Z7527 u92 92),(R u65 Z62 65)⟩,⟨Z959,(R (R Z4514 u32 32) u96 96),Z959,Z959⟩,⟨Z1617,(R (R Z5598 u32 32) u96 96),Z1617,Z1617⟩,⟨(R u45 Z2334 45),(R Z6851 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z249,Z3495,(R Z7784 u30 30),Z249⟩,⟨(R u88 Z1123 88),(R Z4835 u72 72),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1878,(R Z5990 u92 92),Z1878,Z1878⟩,⟨(R u113 Z2549 113),(R Z7002 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z475,Z3684,Z475,Z475⟩,⟨Z1281,Z5033,Z1281,Z1281⟩,⟨Z2043,(R (R Z6256 u16 16) u92 92),Z2043,Z2043⟩,⟨(R u113 Z2725 113),Z7191,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 Z660 109),Z3878,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1416,(R (R Z5274 u32 32) u96 96),Z1416,Z1416⟩,⟨(R u107 Z2227 107),(R Z6592 u30 30),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2976,(R (R Z7354 u16 16) u92 92),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3327,(R Z7593 u92 92),(R u65 Z115 65)⟩,⟨Z992,(R (R Z4570 u32 32) u96 96),Z992,Z992⟩,⟨Z1743,(R (R Z5666 u32 32) u96 96),Z1743,Z1743⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6895,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3533,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1146,(R Z4876 u72 72),Z1146,Z1146⟩,⟨(R u109 Z1925 109),(R Z6040 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2591 49),(R Z7053 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z509,Z3735,Z509,Z509⟩,⟨Z1315,(R (R (R Z5117 u32 32) u78 78) u96 96),Z1315,Z1315⟩,⟨(R Z2070 u56 56),Z6320,(R Z2070 u56 56),(R Z2070 u56 56)⟩,⟨(R Z2808 u56 56),(R Z7257 u30 30),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z755,Z4080,Z755,Z755⟩,⟨(R Z1489 u30 30),(R (R Z5376 u32 32) u96 96),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2244 43),(R Z6721 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3018 43),(R Z7378 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3080,(R Z7434 u92 92),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4172 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1550,(R (R Z5464 u32 32) u96 96),Z1550,Z1550⟩,⟨(R u45 Z2299 45),(R Z6774 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨Z167,Z3395,Z7721,Z167⟩,⟨Z1042,(R Z4746 u72 72),Z1042,Z1042⟩,⟨(R u43 Z1793 43),(R (R Z5762 u32 32) u96 96),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2505 49),(R Z6930 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z350 u72 72),Z3595,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u88 Z1181 88),Z4947,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1979,Z6092,Z1979,Z1979⟩,⟨(R u120 Z2660 120),(R Z7131 u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z573,Z3800,Z573,Z573⟩,⟨(R Z1355 u92 92),(R Z5167 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6434,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u120 (R u88 Z2870 88) 120),(R Z7303 u16 16),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 Z3151 109),Z7464,(R u65 Z34 65)⟩,⟨Z929,(R (R Z4330 u32 32) u96 96),Z929,Z929⟩,⟨Z1591,(R (R Z5545 u32 32) u96 96),Z1591,Z1591⟩,⟨(R u109 Z2322 109),Z6812,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u1 Z213 1),Z3456,(R Z7769 u30 30),(R u1 Z213 1)⟩,⟨Z1090,(R Z4791 u72 72),Z1090,Z1090⟩,⟨Z1856,Z5825,Z1856,Z1856⟩,⟨(R u113 Z2521 113),(R Z6983 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3660,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R Z5012 u32 32) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96),(R (R u88 (R Z1248 u72 72) 88) u96 96)⟩,⟨Z1997,(R Z6199 u30 30),Z1997,Z1997⟩,⟨(R u49 Z2687 49),(R Z7173 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z613,Z3854,Z613,Z613⟩,⟨Z1397,Z5224,Z1397,Z1397⟩,⟨Z2205,(R Z6537 u92 92),Z2205,Z2205⟩,⟨Z2942,(R Z7326 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u64 (R u62 Z3267 62) 64),(R Z7533 u30 30),(R u65 Z66 65)⟩,⟨Z969,Z4552,Z969,Z969⟩,⟨(R Z1621 u96 96),(R (R Z5611 u32 32) u96 96),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u45 Z2338 45),Z6857,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z261,Z3501,(R Z7789 u30 30),Z261⟩,⟨Z1128,(R (R (R Z4859 u32 32) u72 72) u96 96),Z1128,Z1128⟩,⟨Z1883,(R Z5996 u30 30),Z1883,Z1883⟩,⟨(R u113 Z2553 113),(R Z7006 u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z484,Z3707,Z484,Z484⟩,⟨Z1287,(R (R (R Z5063 u32 32) u78 78) u96 96),Z1287,Z1287⟩,⟨Z2048,(R Z6272 u16 16),Z2048,Z2048⟩,⟨(R u62 Z2751 62),(R Z7205 u92 92),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R Z693 u16 16),Z3884,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1423,(R (R Z5317 u32 32) u96 96),Z1423,Z1423⟩,⟨(R u107 Z2232 107),Z6612,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2988,(R (R Z7358 u16 16) u92 92),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3352,(R Z7599 u30 30),(R u65 Z125 65)⟩,⟨Z999,(R (R Z4585 u32 32) u96 96),Z999,Z999⟩,⟨Z1756,Z5672,Z1756,Z1756⟩,⟨Z2474,(R Z6901 u16 16),Z2474,Z2474⟩⟩,⟨⟨Z308,Z3553,Z308,Z308⟩,⟨Z1161,(R Z4888 u72 72),Z1161,Z1161⟩,⟨Z1939,Z6058,Z1939,Z1939⟩,⟨(R u113 Z2605 113),(R (R Z7059 u16 16) u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3756,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1322,(R Z5130 u78 78),Z1322,Z1322⟩,⟨(R u120 Z2078 120),Z6352,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2816 120),(R Z7261 u30 30),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z773,Z4100,Z773,Z773⟩,⟨Z1495,Z5382,Z1495,Z1495⟩,⟨(R u43 Z2249 43),(R Z6732 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3035 107),(R Z7384 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3101 u92 92) u128 128),(R (R Z7444 u30 30) u92 92),(R u65 Z21 65)⟩,⟨Z895,Z4200,Z895,Z895⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R Z5468 u32 32) u96 96),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2308 45),(R Z6783 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z182,Z3417,(R (R Z7733 u30 30) u92 92),Z182⟩,⟨Z1056,(R (R Z4754 u72 72) u78 78),Z1056,Z1056⟩,⟨(R u107 Z1819 107),(R (R Z5768 u32 32) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2509 113),(R Z6937 u30 30),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z360,Z3620,Z360,Z360⟩,⟨Z1185,(R (R Z4969 u32 32) u96 96),Z1185,Z1185⟩,⟨Z1985,Z6118,Z1985,Z1985⟩,⟨(R u120 Z2665 120),(R Z7138 u30 30),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z587 u16 16),Z3817,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1359 u92 92),Z5194,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2176,Z6442,Z2176,Z2176⟩,⟨(R u120 Z2878 120),(R Z7309 u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3211,Z7493,(R u1 Z38 1)⟩,⟨Z933,Z4420,Z933,Z933⟩,⟨Z1609,Z5567,Z1609,Z1609⟩,⟨(R u109 Z2326 109),Z6837,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z227 65),Z3463,(R Z7773 u30 30),(R u65 Z227 65)⟩,⟨Z1095,(R Z4796 u72 72),Z1095,Z1095⟩,⟨Z1862,Z5867,Z1862,Z1862⟩,⟨(R u49 Z2525 49),(R Z6993 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z459,Z3672,Z459,Z459⟩,⟨Z1258,(R (R Z5016 u32 32) u96 96),Z1258,Z1258⟩,⟨Z2020,Z6220,Z2020,Z2020⟩,⟨(R u49 Z2700 49),(R (R Z7178 u16 16) u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z617 u92 92),Z3862,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1404,(R (R Z5248 u32 32) u96 96),Z1404,Z1404⟩,⟨(R u43 Z2214 43),(R Z6550 u92 92),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u62 Z2957 62),(R Z7330 u16 16),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3318,Z7542,(R u65 Z70 65)⟩,⟨Z982,(R (R Z4560 u32 32) u96 96),Z982,Z982⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5622,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),Z6870,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z267,Z3512,Z267,Z267⟩,⟨(R u88 Z1133 88),(R (R (R Z4863 u32 32) u72 72) u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1887,Z6008,Z1887,Z1887⟩,⟨(R u113 Z2557 113),Z7016,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z495,Z3715,Z495,Z495⟩,⟨Z1302,(R Z5067 u78 78),Z1302,Z1302⟩,⟨Z2053,Z6298,Z2053,Z2053⟩,⟨(R u120 Z2764 120),(R Z7239 u30 30),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z4009 u32 32) u72 72) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1433,(R (R Z5342 u32 32) u96 96),Z1433,Z1433⟩,⟨(R u107 Z2236 107),Z6640,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z2995 u126 126),(R (R Z7364 u16 16) u30 30),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3372,(R Z7603 u30 30),(R u65 Z130 65)⟩,⟨Z1009,Z4600,Z1009,Z1009⟩,⟨Z1771,(R (R Z5711 u32 32) u96 96),Z1771,Z1771⟩,⟨Z2483,(R Z6917 u16 16),Z2483,Z2483⟩⟩,⟨⟨Z320,Z3561,Z320,Z320⟩,⟨Z1165,(R Z4909 u78 78),Z1165,Z1165⟩,⟨Z1949,(R Z6064 u92 92),Z1949,Z1949⟩,⟨(R u113 Z2616 113),(R Z7073 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3761,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1333 u30 30),(R (R (R Z5138 u32 32) u78 78) u96 96),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2086,Z6378,Z2086,Z2086⟩,⟨(R u120 Z2820 120),Z7272,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z810,(R Z4126 u78 78),Z810,Z810⟩,⟨Z1499,Z5389,Z1499,Z1499⟩,⟨(R u107 Z2269 107),(R Z6754 u92 92),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3044 107),(R Z7393 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3105,(R Z7451 u92 92),(R u65 Z25 65)⟩,⟨Z907,(R (R Z4214 u32 32) u96 96),Z907,Z907⟩,⟨Z1583,(R (R Z5511 u32 32) u96 96),Z1583,Z1583⟩,⟨(R u109 Z2313 109),(R Z6796 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R Z190 u72 72),Z3434,(R (R Z7737 u30 30) u92 92),(R Z190 u72 72)⟩,⟨Z1065,(R (R Z4761 u72 72) u78 78),Z1065,Z1065⟩,⟨Z1837,(R (R Z5774 u32 32) u96 96),Z1837,Z1837⟩,⟨(R u113 Z2513 113),(R Z6950 u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z376 u24 24),Z3637,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1190,Z4983,Z1190,Z1190⟩,⟨Z1989,(R Z6134 u30 30),Z1989,Z1989⟩,⟨Z2669,(R Z7142 u30 30),Z2669,Z2669⟩⟩,⟨⟨(R Z591 u16 16),Z3822,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1363,(R (R Z5198 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2195,Z6506,Z2195,Z2195⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7315 u16 16),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3252,(R (R Z7522 u30 30) u92 92),(R u1 Z42 1)⟩,⟨Z953,Z4468,Z953,Z953⟩,⟨Z1613,(R (R Z5588 u32 32) u96 96),Z1613,Z1613⟩,⟨(R u45 Z2330 45),(R Z6844 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3488,(R Z7779 u30 30),(R u65 Z237 65)⟩,⟨Z1114,(R Z4817 u72 72),Z1114,Z1114⟩,⟨Z1870,Z5962,Z1870,Z1870⟩,⟨(R u49 Z2529 49),(R Z6997 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z469,Z3679,Z469,Z469⟩,⟨Z1275,Z5023,Z1275,Z1275⟩,⟨Z2032,(R Z6236 u16 16),Z2032,Z2032⟩,⟨(R u113 Z2714 113),(R Z7182 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3873,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1410 u92 92),(R (R Z5269 u32 32) u96 96),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2223 43),(R Z6574 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u62 Z2963 62),(R Z7348 u16 16),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3322,Z7586,(R u1 Z90 1)⟩,⟨Z986,(R (R Z4566 u32 32) u96 96),Z986,Z986⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5653 u32 32) u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6890,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z292,Z3522,Z292,Z292⟩,⟨(R u88 Z1137 88),(R Z4870 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u45 Z1892 45),Z6032,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2576 49),Z7029,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z505,Z3721,Z505,Z505⟩,⟨Z1307,(R (R (R Z5092 u32 32) u78 78) u96 96),Z1307,Z1307⟩,⟨Z2060,(R Z6310 u92 92),Z2060,Z2060⟩,⟨(R Z2785 u126 126),(R Z7250 u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4052 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1438 u32 32),(R (R Z5363 u32 32) u96 96),(R Z1438 u32 32),(R Z1438 u32 32)⟩,⟨(R u107 Z2240 107),Z6692,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2999,(R (R Z7368 u16 16) u30 30),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z159,Z3382,(R Z7693 u92 92),Z159⟩,⟨(R u88 Z1021 88),Z4648,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1776,Z5726,Z1776,Z1776⟩,⟨(R u49 Z2490 49),(R (R Z6922 u16 16) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z340,Z3575,Z340,Z340⟩,⟨(R Z1169 u24 24),Z4921,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1959,Z6070,Z1959,Z1959⟩,⟨Z2648,(R Z7097 u92 92),Z2648,Z2648⟩⟩,⟨⟨(R u107 Z551 107),Z3765,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1341,(R (R (R Z5150 u32 32) u78 78) u96 96),Z1341,Z1341⟩,⟨(R Z2097 u72 72),(R Z6410 u92 92),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2827,(R Z7294 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z4150 u32 32) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96),(R (R (R Z827 u72 72) u78 78) u96 96)⟩,⟨Z1509,Z5402,Z1509,Z1509⟩,⟨(R u107 Z2273 107),(R Z6764 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3056,Z7403,Z3056,Z3056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3070 64),(R Z7414 u30 30),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4162 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1516,Z5435,Z1516,Z1516⟩,⟨(R u107 Z2278 107),(R (R Z6770 u16 16) u30 30),(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z164,Z3392,(R Z7702 u30 30),Z164⟩,⟨Z1031,(R (R (R Z4741 u32 32) u72 72) u96 96),Z1031,Z1031⟩,⟨Z1782,(R (R Z5758 u32 32) u96 96),Z1782,Z1782⟩,⟨(R u49 Z2496 49),(R Z6927 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3589,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u88 Z1178 88),Z4943,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z1967,Z6084,Z1967,Z1967⟩,⟨(R Z2653 u56 56),Z7125,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z559,Z3794,Z559,Z559⟩,⟨Z1352,(R Z5157 u78 78),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6426,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2839,(R Z7300 u16 16),Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u109 Z3145 109),(R Z7457 u30 30),(R u65 Z30 65)⟩,⟨Z924,(R (R Z4274 u32 32) u96 96),Z924,Z924⟩,⟨Z1588,(R (R Z5542 u32 32) u96 96),Z1588,Z1588⟩,⟨(R u109 Z2319 109),Z6804,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3452,(R Z7759 u92 92),(R u1 Z195 1)⟩,⟨Z1082,(R Z4785 u72 72),Z1082,Z1082⟩,⟨Z1850,(R (R Z5787 u32 32) u96 96),Z1850,Z1850⟩,⟨(R u113 Z2518 113),(R Z6962 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3653,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z4993,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1994,Z6182,Z1994,Z1994⟩,⟨Z2678,Z7150,Z2678,Z2678⟩⟩,⟨⟨Z606,Z3842,Z606,Z606⟩,⟨Z1382,Z5205,Z1382,Z1382⟩,⟨Z2202,(R (R Z6533 u30 30) u92 92),Z2202,Z2202⟩,⟨(R u113 Z2928 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3262 u128 128),(R Z7529 u92 92),(R u65 Z63 65)⟩,⟨Z960,(R (R Z4516 u32 32) u96 96),Z960,Z960⟩,⟨Z1618,(R (R Z5608 u32 32) u96 96),Z1618,Z1618⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z6852 u30 30),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z251,Z3496,(R Z7785 u30 30),Z251⟩,⟨(R u88 Z1124 88),(R (R (R Z4839 u32 32) u72 72) u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1879,(R Z5993 u30 30),Z1879,Z1879⟩,⟨(R u113 Z2550 113),(R Z7003 u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z477,Z3688,Z477,Z477⟩,⟨Z1283,Z5044,Z1283,Z1283⟩,⟨Z2044,(R (R Z6257 u16 16) u30 30),Z2044,Z2044⟩,⟨(R u113 Z2726 113),(R Z7192 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 Z663 109),Z3879,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1417,(R (R Z5276 u32 32) u96 96),Z1417,Z1417⟩,⟨(R u107 Z2228 107),(R Z6593 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2982,(R (R Z7355 u16 16) u92 92),Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3328,(R Z7595 u92 92),(R u65 Z116 65)⟩,⟨Z993,(R (R Z4572 u32 32) u96 96),Z993,Z993⟩,⟨Z1752,(R (R Z5667 u32 32) u96 96),Z1752,Z1752⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6896,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3538,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1148,(R Z4878 u72 72),Z1148,Z1148⟩,⟨(R u109 Z1930 109),Z6048,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2602 113),(R Z7054 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3737,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1316,(R Z5124 u78 78),Z1316,Z1316⟩,⟨(R Z2072 u56 56),Z6342,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R Z2809 u56 56),(R Z7258 u30 30),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z756,(R (R Z4082 u32 32) u96 96),Z756,Z756⟩,⟨(R Z1490 u30 30),(R (R Z5377 u32 32) u96 96),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2245 43),(R Z6722 u30 30),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u107 Z3028 107),(R Z7379 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3092,(R Z7435 u30 30),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4188 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R Z5465 u32 32) u96 96),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 Z2301 45),(R Z6775 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z175,Z3399,Z7725,Z175⟩,⟨Z1044,(R Z4748 u72 72),Z1044,Z1044⟩,⟨Z1807,(R (R Z5763 u32 32) u96 96),Z1807,Z1807⟩,⟨(R u113 Z2506 113),Z6932,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3606,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R u88 Z1182 88),Z4949,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1981,Z6094,Z1981,Z1981⟩,⟨(R u120 Z2661 120),(R Z7133 u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z579,Z3810,Z579,Z579⟩,⟨(R Z1356 u92 92),(R Z5169 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2155,Z6436,Z2155,Z2155⟩,⟨(R u120 Z2872 120),(R Z7304 u16 16),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨Z35,(R Z3153 u126 126),Z7474,Z35⟩,⟨Z930,(R (R Z4332 u32 32) u96 96),Z930,Z930⟩,⟨Z1592,(R (R Z5546 u32 32) u96 96),Z1592,Z1592⟩,⟨(R u109 Z2323 109),(R Z6829 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3458,(R Z7770 u30 30),(R u65 Z221 65)⟩,⟨Z1091,(R Z4792 u72 72),Z1091,Z1091⟩,⟨Z1858,Z5827,Z1858,Z1858⟩,⟨Z2522,Z6984,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3661,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1254,(R (R Z5013 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2006,Z6206,Z2006,Z2006⟩,⟨(R u49 Z2688 49),(R Z7174 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z614 u92 92),Z3858,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1398,(R (R Z5225 u32 32) u96 96),Z1398,Z1398⟩,⟨Z2206,(R Z6540 u92 92),Z2206,Z2206⟩,⟨Z2946,(R Z7327 u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u64 Z3270 64),(R Z7534 u30 30),(R u65 Z67 65)⟩,⟨Z971,(R (R Z4554 u32 32) u96 96),Z971,Z971⟩,⟨(R Z1622 u96 96),(R (R Z5612 u32 32) u96 96),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6863,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z262,Z3503,(R Z7791 u30 30),Z262⟩,⟨Z1130,(R (R (R Z4860 u32 32) u72 72) u96 96),Z1130,Z1130⟩,⟨Z1884,Z5997,Z1884,Z1884⟩,⟨(R u113 Z2554 113),(R Z7007 u30 30),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z485,Z3708,Z485,Z485⟩,⟨Z1292,(R Z5064 u78 78),Z1292,Z1292⟩,⟨Z2049,(R Z6276 u16 16),Z2049,Z2049⟩,⟨(R u62 Z2754 62),(R Z7217 u92 92),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z3885,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1427,(R (R Z5330 u32 32) u96 96),Z1427,Z1427⟩,⟨(R u107 Z2233 107),Z6620,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2992,(R (R Z7360 u16 16) u92 92),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3355,(R Z7600 u30 30),(R u65 Z126 65)⟩,⟨Z1003,(R (R Z4586 u32 32) u96 96),Z1003,Z1003⟩,⟨Z1768,(R (R Z5708 u32 32) u96 96),Z1768,Z1768⟩,⟨Z2476,(R Z6907 u92 92),Z2476,Z2476⟩⟩,⟨⟨Z309,Z3555,Z309,Z309⟩,⟨Z1162,(R Z4895 u72 72),Z1162,Z1162⟩,⟨Z1943,Z6060,Z1943,Z1943⟩,⟨(R u113 Z2612 113),(R Z7062 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3758,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1323,(R Z5131 u78 78),Z1323,Z1323⟩,⟨Z2080,(R Z6366 u30 30),Z2080,Z2080⟩,⟨(R u120 Z2817 120),(R Z7262 u30 30),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z774,Z4120,Z774,Z774⟩,⟨Z1496,Z5384,Z1496,Z1496⟩,⟨(R u43 Z2250 43),(R Z6739 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3037 107),(R Z7386 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3102 u92 92),(R Z7447 u92 92),(R u65 Z22 65)⟩,⟨Z904,Z4206,Z904,Z904⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R Z5470 u32 32) u96 96),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u45 Z2310 45),(R Z6784 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z187,Z3418,(R (R Z7734 u30 30) u92 92),Z187⟩,⟨Z1057,(R (R Z4757 u72 72) u78 78),Z1057,Z1057⟩,⟨(R u107 Z1827 107),(R (R Z5769 u32 32) u96 96),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2510 113),Z6938,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z366,Z3632,Z366,Z366⟩,⟨Z1186,Z4970,Z1186,Z1186⟩,⟨Z1986,Z6120,Z1986,Z1986⟩,⟨(R u120 Z2666 120),(R Z7139 u30 30),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z588 u16 16),Z3818,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1360,Z5195,Z1360,Z1360⟩,⟨Z2177,(R Z6494 u92 92),Z2177,Z2177⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7310 u16 16) u92 92),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3216 64),(R Z7512 u92 92),(R u1 Z39 1)⟩,⟨Z934,(R (R Z4430 u32 32) u96 96),Z934,Z934⟩,⟨Z1610,Z5578,Z1610,Z1610⟩,⟨(R u109 Z2327 109),(R (R Z6839 u30 30) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3464,(R Z7776 u30 30),(R u65 Z231 65)⟩,⟨Z1101,(R Z4798 u72 72),Z1101,Z1101⟩,⟨Z1863,Z5903,Z1863,Z1863⟩,⟨(R u49 Z2526 49),(R Z6994 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z460,Z3674,Z460,Z460⟩,⟨Z1266,(R (R Z5018 u32 32) u96 96),Z1266,Z1266⟩,⟨Z2021,(R Z6233 u16 16),Z2021,Z2021⟩,⟨(R u113 Z2708 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u45 Z622 45),Z3864,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1407 u92 92),(R (R Z5258 u32 32) u96 96),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2216 43),(R Z6554 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u62 Z2958 62),(R (R Z7343 u16 16) u92 92),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3319,Z7552,(R u65 Z71 65)⟩,⟨Z983,(R (R Z4562 u32 32) u96 96),Z983,Z983⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5629,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2381 u78 78) u126 126),Z6871,(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z269,Z3517,Z269,Z269⟩,⟨(R u88 Z1134 88),(R (R (R Z4865 u32 32) u72 72) u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1888,Z6012,Z1888,Z1888⟩,⟨(R u113 Z2558 113),Z7022,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z499,Z3716,Z499,Z499⟩,⟨Z1304,(R Z5070 u78 78),Z1304,Z1304⟩,⟨Z2054,Z6306,Z2054,Z2054⟩,⟨(R u120 Z2772 120),Z7244,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z724,(R (R (R Z4010 u32 32) u72 72) u96 96),Z724,Z724⟩,⟨(R Z1434 u32 32),(R (R Z5353 u32 32) u96 96),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u107 Z2237 107),Z6658,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2996,(R (R Z7365 u16 16) u30 30),Z2996,Z2996⟩⟩⟩,⟨⟨⟨Z139,Z3373,Z7608,Z139⟩,⟨(R Z1014 u24 24),Z4620,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1773,(R (R Z5712 u32 32) u96 96),Z1773,Z1773⟩,⟨(R Z2484 u128 128),(R Z6918 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z321,Z3566,Z321,Z321⟩,⟨Z1166,(R (R (R Z4911 u32 32) u78 78) u96 96),Z1166,Z1166⟩,⟨Z1953,(R Z6065 u30 30),Z1953,Z1953⟩,⟨(R u113 Z2617 113),Z7076,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3762,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1338,(R Z5140 u78 78),Z1338,Z1338⟩,⟨(R u120 Z2087 120),Z6386,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 Z2821 120),Z7281,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R (R (R Z824 u72 72) u78 78) u96 96),(R Z4130 u78 78),(R (R (R Z824 u72 72) u78 78) u96 96),(R (R (R Z824 u72 72) u78 78) u96 96)⟩,⟨Z1503,Z5391,Z1503,Z1503⟩,⟨(R u107 Z2270 107),(R Z6755 u30 30),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u107 Z3045 107),(R Z7395 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u62 (R u45 Z3108 45) 62),(R Z7453 u30 30),(R u65 Z26 65)⟩,⟨Z908,(R (R Z4216 u32 32) u96 96),Z908,Z908⟩,⟨Z1584,(R (R Z5522 u32 32) u96 96),Z1584,Z1584⟩,⟨(R u109 Z2314 109),(R Z6797 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z191,Z3436,(R (R Z7738 u30 30) u92 92),Z191⟩,⟨Z1067,(R (R Z4763 u72 72) u78 78),Z1067,Z1067⟩,⟨Z1840,(R (R Z5776 u32 32) u96 96),Z1840,Z1840⟩,⟨(R u113 Z2514 113),Z6951,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3639,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1192,Z4985,Z1192,Z1192⟩,⟨Z1990,(R Z6136 u30 30),Z1990,Z1990⟩,⟨(R u120 Z2671 120),(R Z7143 u30 30),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z592,Z3823,Z592,Z592⟩,⟨Z1365,Z5199,Z1365,Z1365⟩,⟨Z2197,Z6514,Z2197,Z2197⟩,⟨Z2893,(R Z7316 u16 16),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3255,(R Z7523 u92 92),(R u1 Z43 1)⟩,⟨Z954,(R (R Z4474 u32 32) u96 96),Z954,Z954⟩,⟨Z1614,Z5589,Z1614,Z1614⟩,⟨(R u45 Z2331 45),(R Z6848 u30 30),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3489,(R Z7780 u30 30),(R u65 Z239 65)⟩,⟨(R (R Z1116 u24 24) u30 30),(R Z4821 u72 72),(R (R Z1116 u24 24) u30 30),(R (R Z1116 u24 24) u30 30)⟩,⟨Z1873,(R Z5968 u16 16),Z1873,Z1873⟩,⟨(R u49 Z2530 49),(R Z6998 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z470,Z3680,Z470,Z470⟩,⟨Z1276,Z5024,Z1276,Z1276⟩,⟨Z2035,(R Z6242 u16 16),Z2035,Z2035⟩,⟨(R u113 Z2718 113),(R Z7183 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u45 Z637 45),Z3874,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1411 u92 92),(R (R Z5270 u32 32) u96 96),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2224 43),(R Z6582 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u62 Z2965 62),(R Z7349 u16 16),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3324,(R (R Z7588 u30 30) u92 92),(R u1 Z91 1)⟩,⟨Z988,(R (R Z4567 u32 32) u96 96),Z988,Z988⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5663 u32 32) u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6891 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3524,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1138,(R Z4871 u72 72),Z1138,Z1138⟩,⟨Z1913,Z6034,Z1913,Z1913⟩,⟨(R u49 Z2579 49),(R Z7037 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z506 u78 78),Z3722,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1309,(R Z5103 u78 78),Z1309,Z1309⟩,⟨Z2062,(R Z6313 u30 30),Z2062,Z2062⟩,⟨Z2787,(R Z7251 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R Z749 u16 16),Z4056,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1439 u32 32),(R (R Z5373 u32 32) u96 96),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u107 Z2241 107),Z6694,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u43 Z3009 43),(R Z7373 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨Z160,Z3384,(R Z7695 u92 92),Z160⟩,⟨(R u88 Z1022 88),Z4692,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1778,(R (R Z5753 u32 32) u96 96),Z1778,Z1778⟩,⟨(R u49 Z2491 49),(R (R Z6923 u16 16) u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z341,Z3578,Z341,Z341⟩,⟨(R Z1173 u24 24),(R (R Z4927 u32 32) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1962,Z6072,Z1962,Z1962⟩,⟨(R Z2649 u56 56),(R Z7098 u30 30),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u107 Z554 107),Z3767,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1342,(R (R (R Z5151 u32 32) u78 78) u96 96),Z1342,Z1342⟩,⟨Z2102,(R Z6414 u30 30),Z2102,Z2102⟩,⟨Z2828,(R Z7296 u16 16),Z2828,Z2828⟩⟩,⟨⟨(R (R Z828 u72 72) u96 96),(R (R (R Z4152 u32 32) u78 78) u96 96),(R (R Z828 u72 72) u96 96),(R (R Z828 u72 72) u96 96)⟩,⟨Z1510,Z5405,Z1510,Z1510⟩,⟨(R u107 Z2274 107),(R Z6765 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u64 Z3063 64),Z7405,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3071 64),Z7415,(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4166 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1517,(R (R Z5444 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u45 Z2297 45),(R Z6772 u16 16),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z165,Z3393,(R Z7703 u30 30),Z165⟩,⟨(R u88 Z1034 88),(R Z4743 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1784,(R (R Z5760 u32 32) u96 96),Z1784,Z1784⟩,⟨(R u49 Z2499 49),(R Z6928 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z348 u72 72),Z3591,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u88 Z1179 88),Z4944,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1969,Z6086,Z1969,Z1969⟩,⟨(R Z2654 u56 56),Z7126,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z565,Z3797,Z565,Z565⟩,⟨Z1353,(R Z5158 u78 78),Z1353,Z1353⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6428,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u120 Z2867 120),(R Z7301 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u109 Z3147 109),(R Z7458 u30 30),(R u65 Z31 65)⟩,⟨Z926,(R (R Z4276 u32 32) u96 96),Z926,Z926⟩,⟨Z1589,(R (R Z5543 u32 32) u96 96),Z1589,Z1589⟩,⟨(R u109 Z2320 109),(R Z6808 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3454,(R Z7763 u92 92),(R u1 Z200 1)⟩,⟨Z1083,(R (R (R Z4789 u32 32) u72 72) u96 96),Z1083,Z1083⟩,⟨Z1851,Z5793,Z1851,Z1851⟩,⟨(R u113 Z2519 113),Z6963,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z429,Z3654,Z429,Z429⟩,⟨(R u120 (R u88 Z1234 88) 120),Z4994,(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1995,(R Z6194 u92 92),Z1995,Z1995⟩,⟨Z2681,Z7159,Z2681,Z2681⟩⟩,⟨⟨Z609,Z3847,Z609,Z609⟩,⟨Z1383,Z5207,Z1383,Z1383⟩,⟨Z2203,(R (R Z6534 u30 30) u92 92),Z2203,Z2203⟩,⟨(R u113 Z2934 113),(R Z7324 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3263,(R Z7531 u30 30),(R u65 Z64 65)⟩,⟨Z962,Z4520,Z962,Z962⟩,⟨(R Z1619 u96 96),(R (R Z5609 u32 32) u96 96),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u45 Z2336 45),(R Z6853 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z256,Z3498,(R Z7787 u30 30),Z256⟩,⟨(R u88 Z1125 88),(R (R (R Z4849 u32 32) u72 72) u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1881,(R Z5994 u30 30),Z1881,Z1881⟩,⟨(R u113 Z2551 113),(R Z7004 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z478,Z3690,Z478,Z478⟩,⟨Z1284,(R Z5057 u78 78),Z1284,Z1284⟩,⟨Z2046,(R (R Z6258 u16 16) u30 30),Z2046,Z2046⟩,⟨Z2731,(R Z7193 u30 30),Z2731,Z2731⟩⟩,⟨⟨(R u109 Z664 109),Z3880,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1421,Z5286,Z1421,Z1421⟩,⟨(R u107 Z2229 107),(R Z6594 u30 30),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2986,(R (R Z7356 u16 16) u92 92),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3339,(R Z7597 u30 30),(R u65 Z117 65)⟩,⟨Z997,(R (R Z4578 u32 32) u96 96),Z997,Z997⟩,⟨Z1754,(R (R Z5669 u32 32) u96 96),Z1754,Z1754⟩,⟨Z2435,Z6897,Z2435,Z2435⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3539,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1159,(R Z4880 u72 72),Z1159,Z1159⟩,⟨(R u109 Z1931 109),Z6050,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2603 113),(R Z7055 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3739,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1317,(R (R (R Z5128 u32 32) u78 78) u96 96),Z1317,Z1317⟩,⟨Z2076,Z6344,Z2076,Z2076⟩,⟨(R Z2810 u56 56),(R Z7259 u30 30),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z758,(R (R Z4084 u32 32) u96 96),Z758,Z758⟩,⟨Z1493,(R (R Z5379 u32 32) u96 96),Z1493,Z1493⟩,⟨(R u43 Z2246 43),Z6724,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3031 107),(R Z7381 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3099 u128 128),Z7440,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4190,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1567 u96 96) u126 126),(R (R Z5466 u32 32) u96 96),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u45 Z2305 45),(R Z6776 u16 16),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z176,Z3401,Z7728,Z176⟩,⟨Z1045,(R Z4750 u72 72),Z1045,Z1045⟩,⟨(R u107 Z1815 107),(R (R Z5765 u32 32) u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2507 113),Z6935,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z354,Z3610,Z354,Z354⟩,⟨(R u88 Z1183 88),Z4951,(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1982,Z6096,Z1982,Z1982⟩,⟨Z2662,(R Z7134 u92 92),Z2662,Z2662⟩⟩,⟨⟨Z581,Z3813,Z581,Z581⟩,⟨(R Z1357 u92 92),(R Z5171 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2170,Z6438,Z2170,Z2170⟩,⟨(R u120 (R u88 Z2873 88) 120),(R Z7305 u16 16),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u62 Z3169 62) 64),(R Z7491 u92 92),(R u1 Z36 1)⟩,⟨Z931,(R (R Z4382 u32 32) u96 96),Z931,Z931⟩,⟨(R Z1595 u32 32),(R (R Z5548 u32 32) u96 96),(R Z1595 u32 32),(R Z1595 u32 32)⟩,⟨(R u109 Z2324 109),(R Z6830 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3460,(R Z7771 u30 30),(R u65 Z225 65)⟩,⟨Z1093,(R Z4793 u72 72),Z1093,Z1093⟩,⟨Z1859,Z5836,Z1859,Z1859⟩,⟨(R u49 Z2523 49),Z6990,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3670,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1255,(R (R Z5014 u32 32) u96 96),Z1255,Z1255⟩,⟨Z2017,Z6214,Z2017,Z2017⟩,⟨(R u49 Z2694 49),(R Z7175 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z615 u92 92),Z3859,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1400,Z5234,Z1400,Z1400⟩,⟨(R u43 Z2211 43),(R Z6542 u92 92),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2950,(R Z7328 u16 16),Z2950,Z2950⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u64 (R u62 Z3276 62) 64),(R Z7535 u30 30),(R u65 Z68 65)⟩,⟨Z979,(R (R Z4556 u32 32) u96 96),Z979,Z979⟩,⟨(R Z1623 u96 96),(R (R Z5614 u32 32) u96 96),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u109 Z2356 109),Z6864,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z263,Z3505,(R Z7792 u30 30),Z263⟩,⟨Z1131,(R (R (R Z4861 u32 32) u72 72) u96 96),Z1131,Z1131⟩,⟨Z1885,Z6000,Z1885,Z1885⟩,⟨(R u113 Z2555 113),Z7010,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z488,Z3710,Z488,Z488⟩,⟨Z1293,(R Z5065 u78 78),Z1293,Z1293⟩,⟨Z2050,(R Z6278 u16 16),Z2050,Z2050⟩,⟨(R Z2757 u56 56),(R Z7218 u30 30),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z3978 u72 72) u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1428,Z5331,Z1428,Z1428⟩,⟨(R u107 Z2234 107),Z6630,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z2993 u126 126),(R (R Z7362 u16 16) u30 30),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3357,(R Z7601 u30 30),(R u65 Z127 65)⟩,⟨Z1004,(R (R Z4587 u32 32) u96 96),Z1004,Z1004⟩,⟨Z1769,(R (R Z5709 u32 32) u96 96),Z1769,Z1769⟩,⟨Z2479,(R Z6908 u30 30),Z2479,Z2479⟩⟩,⟨⟨Z310,Z3557,Z310,Z310⟩,⟨Z1163,(R Z4897 u72 72),Z1163,Z1163⟩,⟨Z1944,(R Z6061 u92 92),Z1944,Z1944⟩,⟨(R u113 Z2613 113),(R Z7065 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3759,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1327,(R Z5132 u78 78),Z1327,Z1327⟩,⟨(R u120 Z2081 120),(R Z6368 u30 30),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2818 120),(R Z7263 u30 30),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z775,(R Z4122 u78 78),Z775,Z775⟩,⟨Z1497,Z5385,Z1497,Z1497⟩,⟨(R u43 Z2251 43),Z6742,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3041 107),(R Z7388 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3103 u92 92) u128 128),(R Z7448 u92 92),(R u65 Z23 65)⟩,⟨Z905,Z4208,Z905,Z905⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R Z5472 u32 32) u96 96),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2311 45),Z6787,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R Z188 u72 72),Z3432,(R (R Z7735 u30 30) u92 92),(R Z188 u72 72)⟩,⟨Z1063,(R (R (R (R Z4758 u32 32) u72 72) u78 78) u96 96),Z1063,Z1063⟩,⟨(R u107 Z1828 107),(R (R Z5771 u32 32) u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2511 113),Z6944,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3633,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1187,(R (R Z4981 u32 32) u96 96),Z1187,Z1187⟩,⟨Z1987,(R Z6129 u92 92),Z1987,Z1987⟩,⟨(R u120 Z2667 120),(R Z7140 u30 30),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z589,Z3820,Z589,Z589⟩,⟨Z1361,Z5196,Z1361,Z1361⟩,⟨Z2178,(R Z6497 u30 30),Z2178,Z2178⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R Z7311 u16 16) u30 30),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 Z3220 64),(R Z7513 u30 30),(R u1 Z40 1)⟩,⟨Z936,(R (R Z4432 u32 32) u96 96),Z936,Z936⟩,⟨Z1611,Z5580,Z1611,Z1611⟩,⟨(R u109 Z2328 109),(R Z6842 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3465,(R Z7777 u30 30),(R u65 Z232 65)⟩,⟨Z1102,(R (R (R Z4803 u32 32) u72 72) u96 96),Z1102,Z1102⟩,⟨Z1864,Z5953,Z1864,Z1864⟩,⟨(R u49 Z2527 49),(R Z6995 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z463,Z3675,Z463,Z463⟩,⟨Z1267,(R (R Z5020 u32 32) u96 96),Z1267,Z1267⟩,⟨Z2022,(R Z6234 u16 16),Z2022,Z2022⟩,⟨(R u113 Z2712 113),(R Z7180 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u45 Z625 45),Z3866,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1408 u92 92),Z5267,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2218 43),(R Z6562 u92 92),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u62 Z2959 62),(R (R Z7344 u16 16) u30 30),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩⟩,⟨⟨⟨Z88,Z3320,(R Z7578 u92 92),Z88⟩,⟨Z984,(R (R Z4564 u32 32) u96 96),Z984,Z984⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5640,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6872,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z270,Z3519,Z270,Z270⟩,⟨(R u88 Z1135 88),(R (R (R Z4867 u32 32) u72 72) u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1889,Z6016,Z1889,Z1889⟩,⟨Z2574,Z7024,Z2574,Z2574⟩⟩,⟨⟨Z500,Z3718,Z500,Z500⟩,⟨Z1305,(R (R (R Z5078 u32 32) u78 78) u96 96),Z1305,Z1305⟩,⟨Z2056,Z6308,Z2056,Z2056⟩,⟨(R u120 Z2773 120),Z7246,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (R Z4011 u32 32) u72 72) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1435 u32 32),Z5356,(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u107 Z2238 107),Z6674,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2997 u126 126),(R (R Z7366 u16 16) u30 30),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨Z141,Z3375,(R (R Z7688 u30 30) u92 92),Z141⟩,⟨(R u88 Z1016 88),Z4626,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1774,(R (R Z5714 u32 32) u96 96),Z1774,Z1774⟩,⟨(R Z2485 u128 128),(R Z6919 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z322,Z3572,Z322,Z322⟩,⟨Z1167,(R Z4913 u78 78),Z1167,Z1167⟩,⟨Z1955,(R Z6066 u30 30),Z1955,Z1955⟩,⟨Z2626,(R Z7086 u30 30),Z2626,Z2626⟩⟩,⟨⟨(R u107 Z547 107),Z3763,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1339,(R (R (R Z5148 u32 32) u78 78) u96 96),Z1339,Z1339⟩,⟨(R u120 Z2089 120),Z6388,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2822 120),Z7288,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4142 u78 78),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1506,Z5394,Z1506,Z1506⟩,⟨(R u107 Z2271 107),Z6757,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3047,(R Z7401 u92 92),Z3047,Z3047⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u62 (R u45 Z3115 45) 62),(R Z7454 u30 30),(R u65 Z27 65)⟩,⟨Z920,Z4220,Z920,Z920⟩,⟨Z1585,Z5526,Z1585,Z1585⟩,⟨(R u109 Z2315 109),Z6800,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3437,(R (R Z7739 u30 30) u92 92),(R Z192 u72 72)⟩,⟨Z1068,(R (R Z4765 u72 72) u78 78),Z1068,Z1068⟩,⟨Z1841,(R (R Z5778 u32 32) u96 96),Z1841,Z1841⟩,⟨(R u113 Z2515 113),Z6953,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3641,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1193,Z4986,Z1193,Z1193⟩,⟨Z1991,Z6140,Z1991,Z1991⟩,⟨(R u120 Z2672 120),Z7145,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z593,Z3824,Z593,Z593⟩,⟨Z1371,Z5201,Z1371,Z1371⟩,⟨Z2199,Z6518,Z2199,Z2199⟩,⟨(R u49 Z2902 49),(R Z7318 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3258 u128 128),(R Z7525 u92 92),(R u1 Z44 1)⟩,⟨Z957,(R (R Z4476 u32 32) u96 96),Z957,Z957⟩,⟨Z1615,Z5590,Z1615,Z1615⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z6849 u30 30),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨Z244,Z3491,(R Z7782 u30 30),Z244⟩,⟨(R (R Z1119 u24 24) u30 30),(R Z4825 u72 72),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z1875,Z5978,Z1875,Z1875⟩,⟨(R u49 Z2531 49),(R Z6999 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z471,Z3682,Z471,Z471⟩,⟨Z1278,Z5026,Z1278,Z1278⟩,⟨Z2038,(R Z6244 u16 16),Z2038,Z2038⟩,⟨(R u113 Z2719 113),(R Z7184 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 Z657 109),Z3875,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1412,(R (R Z5271 u32 32) u96 96),Z1412,Z1412⟩,⟨(R u43 Z2225 43),(R Z6586 u30 30),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2970,(R Z7351 u16 16),Z2970,Z2970⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3325,(R Z7590 u92 92),(R u1 Z92 1)⟩,⟨Z989,(R (R Z4568 u32 32) u96 96),Z989,Z989⟩,⟨Z1731,(R (R Z5664 u32 32) u96 96),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6892 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3525,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1140,(R Z4873 u72 72),Z1140,Z1140⟩,⟨(R u109 Z1918 109),Z6036,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2588 49),(R Z7044 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z507 u78 78),Z3724,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1310,(R (R (R Z5105 u32 32) u78 78) u96 96),Z1310,Z1310⟩,⟨Z2064,(R Z6314 u30 30),Z2064,Z2064⟩,⟨Z2806,(R Z7253 u92 92),Z2806,Z2806⟩⟩,⟨⟨Z750,Z4072,Z750,Z750⟩,⟨Z1466,(R (R Z5374 u32 32) u96 96),Z1466,Z1466⟩,⟨Z2242,Z6696,Z2242,Z2242⟩,⟨(R u43 Z3011 43),(R Z7375 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨Z161,Z3385,(R Z7697 u30 30),Z161⟩,⟨Z1025,Z4708,Z1025,Z1025⟩,⟨Z1779,(R (R Z5754 u32 32) u96 96),Z1779,Z1779⟩,⟨(R u49 Z2492 49),(R Z6924 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z343,Z3581,Z343,Z343⟩,⟨(R u88 Z1175 88),Z4938,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1964,Z6074,Z1964,Z1964⟩,⟨(R Z2650 u56 56),Z7101,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u107 Z556 107),Z3773,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1343,(R (R (R Z5152 u32 32) u78 78) u96 96),Z1343,Z1343⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6416 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2830,(R (R Z7297 u16 16) u92 92),Z2830,Z2830⟩⟩,⟨⟨(R (R (R Z829 u72 72) u78 78) u96 96),(R Z4154 u78 78),(R (R (R Z829 u72 72) u78 78) u96 96),(R (R (R Z829 u72 72) u78 78) u96 96)⟩,⟨Z1513,Z5418,Z1513,Z1513⟩,⟨(R u107 Z2275 107),(R Z6766 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 Z3065 64),Z7406,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43814 ok43814)
