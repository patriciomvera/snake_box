import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s32924 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 32827965) (lf 7330466055086116) (lf 3589)) (node (lf 15143559836812) (lf 27431598156) (lf 15143559836812) (lf 15143559836812)) (node (lf 5660817894048289818) (lf 16517668307002) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 126615) (lf 6626087655197704) (lf 126615) (lf 126615))) (node (node (lf 9293625259201028) (lf 211225) (lf 8316591358901290) (lf 9293625259201028)) (node (lf 48587401) (lf 14175572106256) (lf 48587401) (lf 48587401)) (node (lf 8740698673) (lf 17481623715912) (lf 8740698673) (lf 8740698673)) (node (lf 54887) (lf 6626088192068620) (lf 54887) (lf 54887))) (node (node (lf 14177456430730) (lf 209221) (lf 8390126299830352) (lf 14177456430730)) (node (lf 8316454742345868) (lf 14589757515806) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 105037) (lf 16795909023756) (lf 105037) (lf 105037)) (node (lf 28628523) (lf 8316450161850382) (lf 28628523) (lf 28628523))) (node (node (lf 41759383) (lf 26212352024) (lf 41759383) (lf 41759383)) (node (lf 15719492147) (lf 26876088366) (lf 15719492147) (lf 15719492147)) (node (lf 10891858449) (lf 16795916888106) (lf 10891858449) (lf 10891858449)) (node (lf 63299249) (lf 12941315307556) (lf 63299249) (lf 63299249)))) (node (node (node (lf 75403) (lf 33356409) (lf 6909078220601380) (lf 75403)) (node (lf 7824008820896918) (lf 42793056) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 6697975103968410) (lf 17479744682042) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 65385161) (lf 6909074462504968) (lf 65385161) (lf 65385161))) (node (node (lf 11278859) (lf 207141) (lf 7331292299425840) (lf 11278859)) (node (lf 31586604683) (lf 8736602387921944) (lf 31586604683) (lf 31586604683)) (node (lf 5840188786643076100) (lf 17482160601164) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124611) (lf 6626912825795596) (lf 124611) (lf 124611))) (node (node (lf 19499129481) (lf 210263) (lf 19499129481) (lf 19499129481)) (node (lf 14910510607) (lf 17475986554910) (lf 14910510607) (lf 14910510607)) (node (lf 28105345677) (lf 14525081352212) (lf 28105345677) (lf 28105345677)) (node (lf 16805829165) (lf 6274108103346196) (lf 16805829165) (lf 16805829165))) (node (node (lf 9857679021582344) (lf 51167278) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 5552520258781471764) (lf 24444431412) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 28105347729) (lf 16797529598002) (lf 28105347729) (lf 28105347729)) (node (lf 16807945781) (lf 14316510158890) (lf 16807945781) (lf 16807945781)))) (node (node (node (lf 18106885) (lf 31777377) (lf 7331016079339558) (lf 18106885)) (node (lf 91811) (lf 19352542224) (lf 91811) (lf 91811)) (node (lf 16793233965) (lf 27674057792) (lf 16793233965) (lf 16793233965)) (node (lf 113307) (lf 6624438924614668) (lf 113307) (lf 113307))) (node (node (lf 9434640309819914) (lf 201009) (lf 7331292567861298) (lf 9434640309819914)) (node (lf 14645746219) (lf 12527378394136) (lf 14645746219) (lf 14645746219)) (node (lf 60661447) (lf 17070916956244) (lf 60661447) (lf 60661447)) (node (lf 64342725) (lf 11015017736206) (lf 64342725) (lf 64342725))) (node (node (lf 28097987217) (lf 199021) (lf 28097987217) (lf 28097987217)) (node (lf 15179471377) (lf 23110638636) (lf 15179471377) (lf 15179471377)) (node (lf 6020685853485732934) (lf 14522669618212) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16524543891628) (lf 8596688995374100) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 7612490269927560) (lf 13770116599866) (lf 7612490269927560) (lf 7612490269927560)) (node (lf 25683650199) (lf 27412961332) (lf 25683650199) (lf 25683650199)) (node (lf 6128983214411523140) (lf 5005819820644360) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 31780407) (lf 16791485081650) (lf 31780407) (lf 31780407)))) (node (node (node (lf 43848327) (lf 201993) (lf 8315629286219818) (lf 43848327)) (node (lf 60649127) (lf 19352551440) (lf 60649127) (lf 60649127)) (node (lf 8471211567) (lf 17486992433216) (lf 8471211567) (lf 8471211567)) (node (lf 32815693) (lf 12253578421260) (lf 32815693) (lf 32815693))) (node (node (lf 73231) (lf 212283) (lf 8601229312710712) (lf 73231)) (node (lf 23264578189) (lf 16513104920600) (lf 23264578189) (lf 23264578189)) (node (lf 28104297097) (lf 15352396292104) (lf 28104297097) (lf 28104297097)) (node (lf 65392329) (lf 8314938333350926) (lf 65392329) (lf 65392329))) (node (node (lf 9714463336047620) (lf 199555) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 5516420955310679586) (lf 32532526) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8389164252632206) (lf 14522670142502) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17487022116046) (lf 8597651068055572) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 40708749) (lf 33328787520) (lf 40708749) (lf 40708749)) (node (lf 16257413685) (lf 17066889347126) (lf 16257413685) (lf 16257413685)) (node (lf 60999) (lf 6624850704607240) (lf 60999) (lf 60999)) (node (lf 65399513) (lf 16795511613520) (lf 65399513) (lf 65399513))))) (node (node (node (node (lf 9735) (lf 6849877879488034876) (lf 6626916047021092) (lf 9735)) (node (lf 10069194215795726) (lf 27700033614) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25416263339) (lf 13768892387386) (lf 25416263339) (lf 25416263339)) (node (lf 23374409) (lf 6696731277808648) (lf 23374409) (lf 23374409))) (node (node (lf 40178311) (lf 218393) (lf 6626917657633840) (lf 40178311)) (node (lf 12668049639560) (lf 16512031178768) (lf 12668049639560) (lf 12668049639560)) (node (lf 17071665) (lf 17481623730248) (lf 17071665) (lf 17071665)) (node (lf 118501) (lf 6626363069977612) (lf 118501) (lf 118501))) (node (node (lf 2285640201) (lf 211277) (lf 2285640201) (lf 2285640201)) (node (lf 14911036971) (lf 12528167971870) (lf 14911036971) (lf 14911036971)) (node (lf 14649952781) (lf 14522663851022) (lf 14649952781) (lf 14649952781)) (node (lf 62248651) (lf 8390117441460238) (lf 62248651) (lf 62248651))) (node (node (lf 48049811) (lf 26213899294) (lf 48049811) (lf 48049811)) (node (lf 8202250789) (lf 27681397806) (lf 8202250789) (lf 8202250789)) (node (lf 15192072777) (lf 15349722413104) (lf 15192072777) (lf 15192072777)) (node (lf 32408707761) (lf 16239850215460) (lf 32408707761) (lf 32408707761)))) (node (node (node (lf 99987) (lf 33354353) (lf 8597928093448228) (lf 99987)) (node (lf 42286745) (lf 32263436400) (lf 42286745) (lf 42286745)) (node (lf 8809037429298330) (lf 16519547359296) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 47691) (lf 8597924335351816) (lf 47691) (lf 47691))) (node (node (lf 44898955) (lf 202023) (lf 8316592164207664) (lf 44898955)) (node (lf 16103487915146) (lf 16513104895000) (lf 16103487915146) (lf 16103487915146)) (node (lf 28641168005) (lf 27681407054) (lf 28641168005) (lf 28641168005)) (node (lf 117349) (lf 7331012589678604) (lf 117349) (lf 117349))) (node (node (lf 21647138441) (lf 210267) (lf 21647138441) (lf 21647138441)) (node (lf 14914706959) (lf 14040012199966) (lf 14914706959) (lf 14914706959)) (node (lf 31867640517) (lf 28364587050) (lf 31867640517) (lf 31867640517)) (node (lf 6561611630827837484) (lf 6907426805663764) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 24872563351) (lf 34142485550) (lf 24872563351) (lf 24872563351)) (node (lf 8470687271) (lf 24981304372) (lf 8470687271) (lf 8470687271)) (node (lf 14390073069712) (lf 16246164740152) (lf 14390073069712) (lf 14390073069712)) (node (lf 16807938613) (lf 12255731147824) (lf 16807938613) (lf 16807938613)))) (node (node (node (lf 51712645) (lf 197891) (lf 6909078489036838) (lf 51712645)) (node (lf 10280714512909316) (lf 19344156688) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 49640620) (lf 17482429013056) (lf 49640620) (lf 49640620)) (node (lf 128723) (lf 5991532539160588) (lf 128723) (lf 128723))) (node (node (lf 23257750155) (lf 211253) (lf 8598067411450930) (lf 23257750155)) (node (lf 14642600485) (lf 20426293272) (lf 14642600485) (lf 14642600485)) (node (lf 102985) (lf 32244818016) (lf 102985) (lf 102985)) (node (lf 29150759) (lf 11428945218574) (lf 29150759) (lf 29150759))) (node (node (lf 7330465535302796) (lf 207213) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 10703752285149200) (lf 17065547169836) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 6020685853350202382) (lf 14523743364132) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 6597710796861000750) (lf 7330463907602452) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 81563) (lf 25007290426) (lf 81563) (lf 81563)) (node (lf 8668436978558102) (lf 32241664052) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 29181184661) (lf 7327988395808776) (lf 29181184661) (lf 29181184661)) (node (lf 65400563) (lf 16242534570040) (lf 65400563) (lf 65400563)))) (node (node (node (lf 52240007) (lf 199949) (lf 8315766725174314) (lf 52240007)) (node (lf 48582309) (lf 17474107506704) (lf 48582309) (lf 48582309)) (node (lf 17062196767) (lf 7262026287585352) (lf 17062196767) (lf 17062196767)) (node (lf 49759) (lf 16239308101644) (lf 49759) (lf 49759))) (node (node (lf 10615537167) (lf 198973) (lf 7331843665856572) (lf 10615537167)) (node (lf 31855040141) (lf 16513108074520) (lf 31855040141) (lf 31855040141)) (node (lf 54891145) (lf 14521858017292) (lf 54891145) (lf 54891145)) (node (lf 63294153) (lf 6626775655276558) (lf 63294153) (lf 63294153))) (node (node (lf 40184467) (lf 219517) (lf 40184467) (lf 40184467)) (node (lf 32664020627) (lf 24981304366) (lf 32664020627) (lf 32664020627)) (node (lf 10892384841) (lf 14523476500522) (lf 10892384841) (lf 10892384841)) (node (lf 15195757137) (lf 8386819711858708) (lf 15195757137) (lf 15195757137))) (node (node (lf 49627797) (lf 32540224) (lf 49627797) (lf 49627797)) (node (lf 10985779033828404) (lf 14180672379958) (lf 10985779033828404) (lf 10985779033828404)) (node (lf 111315) (lf 11703821554696) (lf 111315) (lf 111315)) (node (lf 17144231342264) (lf 6204153822991396) (lf 17144231342264) (lf 17144231342264))))) (node (node (node (node (lf 71301) (lf 34291445439) (lf 8386134664569892) (lf 71301)) (node (lf 5155429569463331854) (lf 28505339988) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 33738290859) (lf 8951424037201978) (lf 33738290859) (lf 33738290859)) (node (lf 31769177) (lf 6697143594672136) (lf 31769177) (lf 31769177))) (node (node (lf 40178309) (lf 215327) (lf 6627329974497328) (lf 40178309)) (node (lf 14376787499) (lf 8742236311314448) (lf 14376787499) (lf 14376787499)) (node (lf 17068593) (lf 14595934693452) (lf 17068593) (lf 17068593)) (node (lf 117411) (lf 8596687921632268) (lf 117411) (lf 117411))) (node (node (lf 10876100105) (lf 215375) (lf 10876100105) (lf 10876100105)) (node (lf 8468585999) (lf 8949633572697118) (lf 8468585999) (lf 8468585999)) (node (lf 28105348805) (lf 16795909548046) (lf 28105348805) (lf 28105348805)) (node (lf 62772907) (lf 12116141563924) (lf 62772907) (lf 62772907))) (node (node (lf 6414433838244998) (lf 26213924894) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 15718443557) (lf 33317503022) (lf 15718443557) (lf 15718443557)) (node (lf 6056784125626454032) (lf 16247773255728) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 30729779) (lf 12666705834022) (lf 30729779) (lf 30729779)))) (node (node (node (lf 5509637) (lf 33350209) (lf 8317827504185380) (lf 5509637)) (node (lf 21650550928) (lf 34142485628) (lf 21650550928) (lf 21650550928)) (node (lf 8740173357) (lf 14183613110336) (lf 8740173357) (lf 8740173357)) (node (lf 42523) (lf 8317823746088968) (lf 42523) (lf 42523))) (node (node (lf 53288587) (lf 199979) (lf 8317829114798128) (lf 53288587)) (node (lf 6588487205) (lf 14039194298392) (lf 6588487205) (lf 6588487205)) (node (lf 7473132551373956) (lf 8953900622737486) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 26511909) (lf 6909074999375884) (lf 26511909) (lf 26511909))) (node (node (lf 21647137417) (lf 213345) (lf 21647137417) (lf 21647137417)) (node (lf 8737021485) (lf 8740314044999710) (lf 8737021485) (lf 8737021485)) (node (lf 8318658068976836) (lf 29977296946) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 32408718029) (lf 6626089265810452) (lf 32408718029) (lf 32408718029))) (node (node (lf 24870464137) (lf 51167284) (lf 24870464137) (lf 24870464137)) (node (lf 5588619561984085014) (lf 27669332020) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 16520779501712) (lf 14527776202812) (lf 16520779501712) (lf 16520779501712)) (node (lf 33484564181) (lf 13492681738288) (lf 33484564181) (lf 33484564181)))) (node (node (node (lf 43330181) (lf 205711) (lf 8597928361883686) (lf 43330181)) (node (lf 15691169481860) (lf 17061789067280) (lf 15691169481860) (lf 15691169481860)) (node (lf 8740697631) (lf 28486707264) (lf 8740697631) (lf 8740697631)) (node (lf 128667) (lf 6624851241478156) (lf 128667) (lf 128667))) (node (node (lf 38083205) (lf 220469) (lf 6909080904955960) (lf 38083205)) (node (lf 8199096845) (lf 17475181248536) (lf 8199096845) (lf 8199096845)) (node (lf 5911824443228325896) (lf 34124396640) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 118439) (lf 12665895809038) (lf 118439) (lf 118439))) (node (node (lf 13380115) (lf 205711) (lf 13380115) (lf 13380115)) (node (lf 63267501) (lf 16515789275180) (lf 63267501) (lf 63267501)) (node (lf 28105870991) (lf 14525085546532) (lf 28105870991) (lf 28105870991)) (node (lf 34288819943) (lf 6626913899537428) (lf 34288819943) (lf 34288819943))) (node (node (lf 41760403) (lf 27431573568) (lf 41760403) (lf 41760403)) (node (lf 94777) (lf 32244817972) (lf 94777) (lf 94777)) (node (lf 8600134121530564) (lf 5991119685426184) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 66973427) (lf 14318926078012) (lf 66973427) (lf 66973427)))) (node (node (node (lf 70153) (lf 197903) (lf 8316179042037802) (lf 70153)) (node (lf 90791) (lf 8458012553416720) (lf 90791) (lf 90791)) (node (lf 25684700831) (lf 14045649344584) (lf 25684700831) (lf 25684700831)) (node (lf 114383) (lf 6274107029604364) (lf 114383) (lf 114383))) (node (node (lf 21378702983) (lf 213313) (lf 8317830725410876) (lf 21378702983)) (node (lf 25412586125) (lf 12803044301854) (lf 25412586125) (lf 25412586125)) (node (lf 20747787) (lf 14523468636172) (lf 20747787) (lf 20747787)) (node (lf 117449) (lf 6626913094231054) (lf 117449) (lf 117449))) (node (node (lf 28628560517) (lf 26210229264) (lf 28628560517) (lf 28628560517)) (node (lf 16655124874386) (lf 28476211246) (lf 16655124874386) (lf 16655124874386)) (node (lf 13040393801) (lf 14525087119402) (lf 13040393801) (lf 13040393801)) (node (lf 29678161) (lf 8317825356701716) (lf 29678161) (lf 29678161))) (node (node (lf 58030753) (lf 14183106911304) (lf 58030753) (lf 58030753)) (node (lf 33468804761) (lf 17479207796790) (lf 33468804761) (lf 33468804761)) (node (lf 111255) (lf 12940772145160) (lf 111255) (lf 111255)) (node (lf 33355323) (lf 6696735035905060) (lf 33355323) (lf 33355323))))) (node (node (node (node (lf 71303) (lf 17557085600958) (lf 8316178236731428) (lf 71303)) (node (lf 25677872783) (lf 32241664067) (lf 25677872783) (lf 25677872783)) (node (lf 25684694683) (lf 17479744667706) (lf 25684694683) (lf 25684694683)) (node (lf 31765017) (lf 8597237140579336) (lf 31765017) (lf 31765017))) (node (node (lf 52769417) (lf 198949) (lf 8386548592046128) (lf 52769417)) (node (lf 5372024290913567754) (lf 8953892301238288) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 102083) (lf 27412971596) (lf 102083) (lf 102083)) (node (lf 118435) (lf 7330462833860620) (lf 118435) (lf 118435))) (node (node (lf 10884489741) (lf 211285) (lf 10884489741) (lf 10884489741)) (node (lf 6319525391) (lf 21231599646) (lf 6319525391) (lf 6319525391)) (node (lf 27567950477) (lf 15346493835284) (lf 27567950477) (lf 27567950477)) (node (lf 121453) (lf 16239310198804) (lf 121453) (lf 121453))) (node (node (lf 9857674860046344) (lf 26220194862) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 15719492117) (lf 32244817966) (lf 15719492117) (lf 15719492117)) (node (lf 32401366729) (lf 14525089216562) (lf 32401366729) (lf 32401366729)) (node (lf 64874163) (lf 12117486886954) (lf 64874163) (lf 64874163)))) (node (node (node (lf 9705989) (lf 32830017) (lf 6626778876502054) (lf 9705989)) (node (lf 26147) (lf 8736601314180112) (lf 26147) (lf 26147)) (node (lf 16793237037) (lf 17069842143296) (lf 16793237037) (lf 16793237037)) (node (lf 6237280849675981850) (lf 11014211902476) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 72205) (lf 210223) (lf 7331017689952306) (lf 72205)) (node (lf 8199099941) (lf 17062862809112) (lf 8199099941) (lf 8199099941)) (node (lf 101959) (lf 28486713428) (lf 101959) (lf 101959)) (node (lf 117413) (lf 8597924872222732) (lf 117413) (lf 117413))) (node (node (lf 28093784717) (lf 220075) (lf 28093784717) (lf 28093784717)) (node (lf 15183667759) (lf 21238956062) (lf 15183667759) (lf 15183667759)) (node (lf 8318657665534092) (lf 29979918396) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 16524545476812) (lf 6485626654315540) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 7610840062175368) (lf 26220216374) (lf 7610840062175368) (lf 7610840062175368)) (node (lf 33200369331) (lf 33317486644) (lf 33200369331) (lf 33200369331)) (node (lf 124627) (lf 16385215355964) (lf 124627) (lf 124627)) (node (lf 17075377129684) (lf 16791216646192) (lf 17075377129684) (lf 17075377129684)))) (node (node (node (lf 3936775) (lf 209815) (lf 6486041923969066) (lf 3936775)) (node (lf 10351222040579618) (lf 12801182561296) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 17062723127) (lf 32555072) (lf 17062723127) (lf 17062723127)) (node (lf 25475661) (lf 8595176093132812) (lf 25475661) (lf 25475661))) (node (node (lf 27560059533) (lf 219447) (lf 8597930777802808) (lf 27560059533)) (node (lf 25413638827) (lf 14176645848088) (lf 25413638827) (lf 25413638827)) (node (lf 27030030985) (lf 17488066181240) (lf 27030030985) (lf 27030030985)) (node (lf 60657319) (lf 16376747580430) (lf 60657319) (lf 60657319))) (node (node (lf 47003283) (lf 205173) (lf 47003283) (lf 47003283)) (node (lf 91699) (lf 17065548247084) (lf 91699) (lf 91699)) (node (lf 32132404879) (lf 16246159497252) (lf 32132404879) (lf 32132404879)) (node (lf 34288291535) (lf 8597238751192084) (lf 34288291535) (lf 34288291535))) (node (node (lf 49100427) (lf 42778688) (lf 49100427) (lf 49100427)) (node (lf 8739122713) (lf 13768341880886) (lf 8739122713) (lf 8739122713)) (node (lf 45639) (lf 6694807132445704) (lf 45639) (lf 45639)) (node (lf 64868023) (lf 13494560786494) (lf 64868023) (lf 64868023)))) (node (node (node (lf 9290325648739332) (lf 220433) (lf 7331291494119466) (lf 9290325648739332)) (node (lf 90789) (lf 14038133151760) (lf 90789) (lf 90789)) (node (lf 25684438174) (lf 14595405162568) (lf 25684438174) (lf 25684438174)) (node (lf 12391577405141072) (lf 6907425731921932) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 27824823943) (lf 222127) (lf 8601229849581628) (lf 27824823943)) (node (lf 8316454742348964) (lf 21238930462) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 61710027) (lf 14525079255052) (lf 61710027) (lf 61710027)) (node (lf 127689) (lf 8597650262749198) (lf 127689) (lf 127689))) (node (node (lf 8139287) (lf 26210269200) (lf 8139287) (lf 8139287)) (node (lf 7664330261) (lf 32538670) (lf 7664330261) (lf 7664330261)) (node (lf 13040393745) (lf 14527771484202) (lf 13040393745) (lf 13040393745)) (node (lf 63299309) (lf 11704364717092) (lf 63299309) (lf 63299309))) (node (node (lf 58030733) (lf 26894727240) (lf 58030733) (lf 58030733)) (node (lf 8202774059) (lf 13768878751802) (lf 8202774059) (lf 8202774059)) (node (lf 126687) (lf 16789062871048) (lf 126687) (lf 126687)) (node (lf 65922747) (lf 6274934884556836) (lf 65922747) (lf 65922747)))))) (node (node (node (node (node (lf 5637) (lf 32823869) (lf 8315628480913444) (lf 5637)) (node (lf 15143558260876) (lf 17482178690124) (lf 15143558260876) (lf 15143558260876)) (node (lf 25685227187) (lf 17067426218042) (lf 25685227187) (lf 25685227187)) (node (lf 8670640303869078) (lf 7329775102217224) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 20573393543) (lf 213273) (lf 8317828309491754) (lf 20573393543)) (node (lf 94897) (lf 14587881629712) (lf 94897) (lf 94897)) (node (lf 17071677) (lf 16519550525512) (lf 17071677) (lf 17071677)) (node (lf 58983) (lf 6204150601765900) (lf 58983) (lf 58983))) (node (node (lf 14177456430726) (lf 213321) (lf 8601232533936208) (lf 14177456430726)) (node (lf 6589011495) (lf 17063668115486) (lf 6589011495) (lf 6589011495)) (node (lf 14651005509) (lf 28361956366) (lf 14651005509) (lf 14651005509)) (node (lf 29152811) (lf 8386818906552334) (lf 29152811) (lf 29152811))) (node (node (lf 40185479) (lf 21917399064) (lf 40185479) (lf 40185479)) (node (lf 7126927893) (lf 16520084232238) (lf 7126927893) (lf 7126927893)) (node (lf 15192072781) (lf 15348380230704) (lf 15192072781) (lf 15192072781)) (node (lf 32409232049) (lf 13078754262052) (lf 32409232049) (lf 32409232049)))) (node (node (node (lf 83595) (lf 33356401) (lf 7331290688813092) (lf 83595)) (node (lf 7824008820896910) (lf 51181664) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 8809175004832938) (lf 14183076237376) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 56988313) (lf 7331286930716680) (lf 56988313) (lf 56988313))) (node (node (lf 11279883) (lf 208165) (lf 8316454725253168) (lf 11279883)) (node (lf 31590274699) (lf 10878110940184) (lf 31590274699) (lf 31590274699)) (node (lf 5840189336398889988) (lf 14596210468942) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124579) (lf 8315762698642444) (lf 124579) (lf 124579))) (node (node (lf 21647138445) (lf 214359) (lf 21647138445) (lf 21647138445)) (node (lf 8468057615) (lf 7262020650440734) (lf 8468057615) (lf 8468057615)) (node (lf 31867642573) (lf 16247765915668) (lf 31867642573) (lf 31867642573)) (node (lf 6561611630829422636) (lf 6485214337452052) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 21649239701) (lf 32263430190) (lf 21649239701) (lf 21649239701)) (node (lf 5552520258781464596) (lf 14043220831284) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 32401365649) (lf 14525090789432) (lf 32401365649) (lf 32401365649)) (node (lf 16808995413) (lf 16240655521834) (lf 16808995413) (lf 16808995413)))) (node (node (node (lf 37032581) (lf 31777345) (lf 8316178505166886) (lf 37032581)) (node (lf 84517) (lf 16512031153168) (lf 84517) (lf 84517)) (node (lf 11122667829094444) (lf 16520352668736) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 114379) (lf 7328126371634188) (lf 114379) (lf 114379))) (node (node (lf 9434640309031940) (lf 203057) (lf 8316454993688626) (lf 9434640309031940)) (node (lf 14641550861) (lf 12802256303128) (lf 14641550861) (lf 14641550861)) (node (lf 54365831) (lf 8953901428043860) (lf 54365831) (lf 54365831)) (node (lf 64342693) (lf 6624851509913614) (lf 64342693) (lf 64342693))) (node (node (lf 6203464102779016) (lf 200045) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 15183667729) (lf 12530044397612) (lf 15183667729) (lf 15183667729)) (node (lf 6020121941324106766) (lf 15347303339044) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 122479) (lf 6274932737073172) (lf 122479) (lf 122479))) (node (node (lf 79387) (lf 14044994508858) (lf 79387) (lf 79387)) (node (lf 33201942195) (lf 28479367220) (lf 33201942195) (lf 33201942195)) (node (lf 6128138514200037396) (lf 11013942417416) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 31254071) (lf 12943999662136) (lf 31254071) (lf 31254071)))) (node (node (node (lf 52236935) (lf 206089) (lf 8597104265027626) (lf 52236935)) (node (lf 31052353159) (lf 16512031162384) (lf 31052353159) (lf 31052353159)) (node (lf 8471211551) (lf 33318563904) (lf 8471211551) (lf 8471211551)) (node (lf 58043085) (lf 12665895284748) (lf 58043085) (lf 58043085))) (node (node (lf 6316368399) (lf 215355) (lf 7331431348993084) (lf 6316368399)) (node (lf 31855040165) (lf 17062862831640) (lf 31855040165) (lf 31855040165)) (node (lf 56988357) (lf 14519710525452) (lf 56988357) (lf 56988357)) (node (lf 127719) (lf 6626363338413070) (lf 127719) (lf 127719))) (node (node (lf 4974933052512019460) (lf 201607) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5516420680164066322) (lf 12806265531438) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 8389164252630158) (lf 14525086070822) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17486886587598) (lf 6909076073117716) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 49624725) (lf 33337176128) (lf 49624725) (lf 49624725)) (node (lf 16255314457) (lf 24460165174) (lf 16255314457) (lf 16255314457)) (node (lf 36375) (lf 7328538151626760) (lf 36375) (lf 36375)) (node (lf 65399481) (lf 16799269709932) (lf 65399481) (lf 65399481))))) (node (node (node (node (lf 9739) (lf 130687) (lf 6697284791723044) (lf 9739)) (node (lf 10069198377858070) (lf 28505325652) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 25416263323) (lf 8950599403475002) (lf 25416263323) (lf 25416263323)) (node (lf 31765077) (lf 7330049980126216) (lf 31765077) (lf 31765077))) (node (node (lf 27017941639) (lf 220441) (lf 7330605104653360) (lf 27017941639)) (node (lf 87595) (lf 17061789089808) (lf 87595) (lf 87595)) (node (lf 8740172337) (lf 14183617829964) (lf 8740172337) (lf 8740172337)) (node (lf 120549) (lf 6696731814679564) (lf 120549) (lf 120549))) (node (node (lf 6581132813) (lf 212301) (lf 6581132813) (lf 6581132813)) (node (lf 8468586023) (lf 12528183700510) (lf 8468586023) (lf 8468586023)) (node (lf 5984586550283113540) (lf 14525079779342) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62248619) (lf 8601223675566094) (lf 62248619) (lf 62248619))) (node (node (lf 41758343) (lf 26213908510) (lf 41758343) (lf 41758343)) (node (lf 8202250773) (lf 16521157978158) (lf 8202250773) (lf 8202250773)) (node (lf 13040390673) (lf 14526162438192) (lf 13040390673) (lf 13040390673)) (node (lf 63283889) (lf 16789606033444) (lf 63283889) (lf 63283889)))) (node (node (node (lf 6836920372497540) (lf 33354337) (lf 8316590553594916) (lf 6836920372497540)) (node (lf 42286737) (lf 17487010528368) (lf 42286737) (lf 42286737)) (node (lf 8809174868251802) (lf 17069305270336) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 63069) (lf 6909211901459464) (lf 63069) (lf 63069))) (node (node (lf 53287563) (lf 207143) (lf 8598067143015472) (lf 53287563)) (node (lf 8245948021818506) (lf 20433624088) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 30791801541) (lf 16520355831886) (lf 30791801541) (lf 30791801541)) (node (lf 28625477) (lf 8316175015505932) (lf 28625477) (lf 28625477))) (node (node (lf 23798817423) (lf 212315) (lf 23798817423) (lf 23798817423)) (node (lf 5444222897855681550) (lf 14177443814430) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 29715958413) (lf 29975199786) (lf 29715958413) (lf 29715958413)) (node (lf 32408721101) (lf 7329639273875476) (lf 32408721101) (lf 32408721101))) (node (node (lf 21649238665) (lf 24470383668) (lf 21649238665) (lf 21649238665)) (node (lf 5586648824694721558) (lf 16517668303924) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 8458639374389392) (lf 16795920558136) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 16807930421) (lf 12668048011312) (lf 16807930421) (lf 16807930421)))) (node (node (node (lf 39131781) (lf 199555) (lf 7331290957248550) (lf 39131781)) (node (lf 10280715586651140) (lf 13763241601040) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 97855) (lf 28479367232) (lf 97855) (lf 97855)) (node (lf 108187) (lf 6202638773266444) (lf 108187) (lf 108187))) (node (node (lf 27552717451) (lf 212277) (lf 8317829383233586) (lf 27552717451)) (node (lf 8200149517) (lf 16513104904216) (lf 8200149517) (lf 8200149517)) (node (lf 10890808841) (lf 17486992433248) (lf 10890808841) (lf 10890808841)) (node (lf 122599) (lf 11703823127566) (lf 122599) (lf 122599))) (node (node (lf 7330465535302792) (lf 209261) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 10703754299202576) (lf 23117987884) (lf 10703754299202576) (lf 10703754299202576)) (node (lf 32132931275) (lf 15348377084964) (lf 32132931275) (lf 32132931275)) (node (lf 6597218146260130862) (lf 8315626333429780) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 79507) (lf 26221279290) (lf 79507) (lf 79507)) (node (lf 8668024526163094) (lf 33317503028) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 32940337813) (lf 5217063493704712) (lf 32940337813) (lf 32940337813)) (node (lf 66974455) (lf 16379973524536) (lf 66974455) (lf 66974455)))) (node (node (node (lf 43855495) (lf 203021) (lf 8597241703982122) (lf 43855495)) (node (lf 43862665) (lf 7191375148781584) (lf 43862665) (lf 43862665)) (node (lf 8470158879) (lf 14045642004552) (lf 8470158879) (lf 8470158879)) (node (lf 48719) (lf 16789063919628) (lf 48719) (lf 48719))) (node (node (lf 4866635141830415366) (lf 205117) (lf 8317006091683900) (lf 4866635141830415366)) (node (lf 25413638797) (lf 17062863892504) (lf 25413638797) (lf 25413638797)) (node (lf 7614145052117128) (lf 15346491738124) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 123621) (lf 7330463102296078) (lf 123621) (lf 123621))) (node (node (lf 55913107) (lf 210303) (lf 55913107) (lf 55913107)) (node (lf 12806297306258) (lf 24997033006) (lf 12806297306258) (lf 12806297306258)) (node (lf 13040393805) (lf 15348110221354) (lf 13040393805) (lf 13040393805)) (node (lf 15195757105) (lf 8597925945964564) (lf 15195757105) (lf 15195757105))) (node (node (lf 58016405) (lf 51181632) (lf 58016405) (lf 58016405)) (node (lf 10985779033828376) (lf 16517131452470) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 114393) (lf 12116138418184) (lf 114393) (lf 114393)) (node (lf 128635) (lf 6274522567693348) (lf 128635) (lf 128635))))) (node (node (node (node (lf 75397) (lf 34291441343) (lf 8597240898675748) (lf 75397)) (node (lf 21650814607) (lf 17483252431956) (lf 21650814607) (lf 21650814607)) (node (lf 25684698795) (lf 16517668323386) (lf 25684698795) (lf 25684698795)) (node (lf 25473561) (lf 7330462296989704) (lf 25473561) (lf 25473561))) (node (node (lf 40182409) (lf 217375) (lf 6697698719199280) (lf 40182409)) (node (lf 5370334616419582986) (lf 16512034332688) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 11263474171670576) (lf 14595942033484) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 120551) (lf 6274931663331340) (lf 120551) (lf 120551))) (node (node (lf 10884489743) (lf 216399) (lf 10884489743) (lf 10884489743)) (node (lf 14914708015) (lf 13765120655390) (lf 14914708015) (lf 14914708015)) (node (lf 31864494795) (lf 28361959444) (lf 31864494795) (lf 31864494795)) (node (lf 65918635) (lf 12253580518420) (lf 65918635) (lf 65918635))) (node (node (lf 78361) (lf 21918971934) (lf 78361) (lf 78361)) (node (lf 15718443541) (lf 32555054) (lf 15718443541) (lf 15718443541)) (node (lf 28105874121) (lf 16795918460976) (lf 28105874121) (lf 28105874121)) (node (lf 64875251) (lf 12941583743014) (lf 64875251) (lf 64875251)))) (node (node (node (lf 9703941) (lf 33342017) (lf 8599302482993188) (lf 9703941)) (node (lf 18979) (lf 10877018323984) (lf 18979) (lf 18979)) (node (lf 16794286651) (lf 14595931543616) (lf 16794286651) (lf 16794286651)) (node (lf 63051) (lf 8388192490790920) (lf 63051) (lf 63051))) (node (node (lf 44906123) (lf 203051) (lf 8601228238968880) (lf 44906123)) (node (lf 8200149547) (lf 14588952209432) (lf 8200149547) (lf 8200149547)) (node (lf 8036082504795268) (lf 17482429036622) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 121573) (lf 7331287467587596) (lf 121573) (lf 121573))) (node (node (lf 23794621065) (lf 215393) (lf 23794621065) (lf 23794621065)) (node (lf 6589012497) (lf 14589768017950) (lf 6589012497) (lf 6589012497)) (node (lf 7754883078391948) (lf 24738047544) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 32408717997) (lf 8314939138657300) (lf 32408717997) (lf 32408717997))) (node (node (lf 24872563337) (lf 51181620) (lf 24872563337) (lf 24872563337)) (node (lf 25684176563) (lf 28476211252) (lf 25684176563) (lf 25684176563)) (node (lf 43603) (lf 16246165788732) (lf 43603) (lf 43603)) (node (lf 33484557013) (lf 14317315465264) (lf 33484557013) (lf 33484557013)))) (node (node (node (lf 51718789) (lf 206083) (lf 8317827772620838) (lf 51718789)) (node (lf 85543) (lf 19359885328) (lf 85543) (lf 85543)) (node (lf 17062723131) (lf 17483234322496) (lf 17062723131) (lf 17062723131)) (node (lf 8811378329097370) (lf 6695219986180108) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 23257750149) (lf 210231) (lf 7331293373167672) (lf 23257750149)) (node (lf 14645746213) (lf 13764321644568) (lf 14645746213) (lf 14645746213)) (node (lf 11546532115680264) (lf 17074675052656) (lf 11546532115680264) (lf 11546532115680264)) (node (lf 62770887) (lf 12940773718030) (lf 62770887) (lf 62770887))) (node (node (lf 39660179) (lf 209263) (lf 39660179) (lf 39660179)) (node (lf 32392960657) (lf 17065547186220) (lf 32392960657) (lf 32392960657)) (node (lf 32132931215) (lf 15349719267364) (lf 32132931215) (lf 32132931215)) (node (lf 32409243343) (lf 6697282644239380) (lf 32409243343) (lf 32409243343))) (node (node (lf 41760395) (lf 27700010048) (lf 41760395) (lf 41760395)) (node (lf 8739122741) (lf 33318563892) (lf 8739122741) (lf 8739122741)) (node (lf 7755433910044820) (lf 6202225919532040) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 64874167) (lf 16243071440956) (lf 64874167) (lf 64874167)))) (node (node (node (lf 3359904263) (lf 211217) (lf 8597654020845610) (lf 3359904263)) (node (lf 94887) (lf 7262018771392528) (lf 94887) (lf 94887)) (node (lf 34275686071) (lf 14183080959048) (lf 34275686071) (lf 34275686071)) (node (lf 130783) (lf 6485213263710220) (lf 130783) (lf 130783))) (node (node (lf 27821153927) (lf 215361) (lf 8388199470112828) (lf 27821153927)) (node (lf 31859235493) (lf 21223201822) (lf 31859235493) (lf 31859235493)) (node (lf 54368971) (lf 15348102357004) (lf 54368971) (lf 54368971)) (node (lf 65397449) (lf 6627325411094542) (lf 65397449) (lf 65397449))) (node (node (lf 55913093) (lf 26210238480) (lf 55913093) (lf 55913093)) (node (lf 8527424342803602) (lf 25198638) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 15187877449) (lf 15349720840234) (lf 15187877449) (lf 15187877449)) (node (lf 29678129) (lf 8599300335509524) (lf 29678129) (lf 29678129))) (node (node (lf 49621645) (lf 14595423774792) (lf 49621645) (lf 49621645)) (node (lf 65368729) (lf 16517134606390) (lf 65368729) (lf 65368729)) (node (lf 108231) (lf 13490527963144) (lf 108231) (lf 108231)) (node (lf 66975475) (lf 7330053738222628) (lf 66975475) (lf 66975475))))) (node (node (node (node (lf 75399) (lf 17557083503806) (lf 8386546981433380) (lf 75399)) (node (lf 25677346447) (lf 32263430240) (lf 25677346447) (lf 25677346447)) (node (lf 33738815147) (lf 16517671477306) (lf 33738815147) (lf 33738815147)) (node (lf 56994505) (lf 6627324605788168) (lf 56994505) (lf 56994505))) (node (node (lf 7047339141565572) (lf 199973) (lf 8597654826151984) (lf 7047339141565572)) (node (lf 5372024291182003210) (lf 17474107537424) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 104131) (lf 17482160586828) (lf 104131) (lf 104131)) (node (lf 124651) (lf 8315625259687948) (lf 124651) (lf 124651))) (node (node (lf 10884489737) (lf 212309) (lf 10884489737) (lf 10884489737)) (node (lf 14910510631) (lf 16513910210590) (lf 14910510631) (lf 14910510631)) (node (lf 31863445133) (lf 14522665423892) (lf 31863445133) (lf 31863445133)) (node (lf 16806894157) (lf 16789066016788) (lf 16806894157) (lf 16806894157))) (node (node (lf 9857679021583380) (lf 51150894) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 15717386773) (lf 33318563886) (lf 15717386773) (lf 15717386773)) (node (lf 28105872017) (lf 15352407302194) (lf 28105872017) (lf 28105872017)) (node (lf 65922739) (lf 12667242704938) (lf 65922739) (lf 65922739)))) (node (node (node (lf 18094597) (lf 32825953) (lf 7330466323521574) (lf 18094597)) (node (lf 84643) (lf 10877037198352) (lf 84643) (lf 84643)) (node (lf 8740170285) (lf 27412961344) (lf 8740170285) (lf 8740170285)) (node (lf 113363) (lf 5780013988191244) (lf 113363) (lf 113363))) (node (node (lf 10346570253) (lf 216367) (lf 8316180115779634) (lf 10346570253)) (node (lf 6051088909) (lf 20433627160) (lf 6051088909) (lf 6051088909)) (node (lf 20746823) (lf 17483234328660) (lf 20746823) (lf 20746823)) (node (lf 64346853) (lf 8316587332369420) (lf 64346853) (lf 64346853))) (node (node (lf 28097979021) (lf 221537) (lf 28097979021) (lf 28097979021)) (node (lf 15179472401) (lf 16513913380894) (lf 15179472401) (lf 15179472401)) (node (lf 8318658068973708) (lf 28374548560) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 16524545476780) (lf 6626364143719444) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 7612490269928596) (lf 26220230710) (lf 7612490269928596) (lf 7612490269928596)) (node (lf 25684176551) (lf 32538676) (lf 25684176551) (lf 25684176551)) (node (lf 108179) (lf 16797532219452) (lf 108179) (lf 108179)) (node (lf 32946899156) (lf 12668316446770) (lf 32946899156) (lf 32946899156)))) (node (node (node (lf 10228231) (lf 222127) (lf 6626779413372970) (lf 10228231)) (node (lf 10351220965000198) (lf 13763241607184) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 8740691487) (lf 34124382272) (lf 8740691487) (lf 8740691487)) (node (lf 32817757) (lf 11291505739788) (lf 32817757) (lf 32817757))) (node (node (lf 45423237) (lf 198969) (lf 7331430812122168) (lf 45423237)) (node (lf 23801976461) (lf 14588955371544) (lf 23801976461) (lf 23801976461)) (node (lf 54891207) (lf 14522662278152) (lf 54891207) (lf 54891207)) (node (lf 65397479) (lf 16789064443918) (lf 65397479) (lf 65397479))) (node (node (lf 7400970914441363) (lf 207221) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7933291059) (lf 16803886) (lf 7933291059) (lf 7933291059)) (node (lf 32132402831) (lf 16247770109988) (lf 32132402831) (lf 32132402831)) (node (lf 17487022118118) (lf 6627326216400916) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 42284693) (lf 51167296) (lf 42284693) (lf 42284693)) (node (lf 16257413687) (lf 14180660314166) (lf 16257413687) (lf 16257413687)) (node (lf 61017) (lf 7328125834763272) (lf 61017) (lf 61017)) (node (lf 127609) (lf 14319999819844) (lf 127609) (lf 127609)))) (node (node (node (lf 9293624183622660) (lf 198933) (lf 8316453919946794) (lf 9293624183622660)) (node (lf 48581257) (lf 14175564766224) (lf 48581257) (lf 48581257)) (node (lf 34141467830) (lf 16519547371592) (lf 34141467830) (lf 34141467830)) (node (lf 52837) (lf 7329638200133644) (lf 52837) (lf 52837))) (node (node (lf 10877042234502) (lf 200005) (lf 8601367288536124) (lf 10877042234502)) (node (lf 8315629705185420) (lf 17475986545694) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 54367883) (lf 15349712975884) (lf 54367883) (lf 54367883)) (node (lf 17074702895304) (lf 6697969033705486) (lf 17074702895304) (lf 17074702895304))) (node (node (lf 14430743) (lf 21917368344) (lf 14430743) (lf 14430743)) (node (lf 15718443571) (lf 34124365870) (lf 15718443571) (lf 15718443571)) (node (lf 15187877393) (lf 16246161070122) (lf 15187877393) (lf 15187877393)) (node (lf 32409246417) (lf 12116681580580) (lf 32409246417) (lf 32409246417))) (node (node (lf 12940776908940) (lf 17481641819208) (lf 12940776908940) (lf 12940776908940)) (node (lf 5658706694147429402) (lf 14181197185082) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 114327) (lf 6274106492733448) (lf 114327) (lf 114327)) (node (lf 65918651) (lf 6486041118662692) (lf 65918651) (lf 65918651)))))) (node (node (node (node (node (lf 34309) (lf 32815677) (lf 8597103459721252) (lf 34309)) (node (lf 15143559833740) (lf 27700019278) (lf 15143559833740) (lf 15143559833740)) (node (lf 25685227179) (lf 24997036090) (lf 25685227179) (lf 25685227179)) (node (lf 111193) (lf 6204150064894984) (lf 111193) (lf 111193))) (node (node (lf 38081159) (lf 214297) (lf 8601227433662506) (lf 38081159)) (node (lf 90761) (lf 8740312165951504) (lf 90761) (lf 90761)) (node (lf 8740696625) (lf 17069306343496) (lf 8740696625) (lf 8740696625)) (node (lf 58987) (lf 6274519346467852) (lf 58987) (lf 58987))) (node (node (lf 14177456166022) (lf 214345) (lf 14177456166022) (lf 14177456166022)) (node (lf 8468586027) (lf 21238933534) (lf 8468586027) (lf 8468586027)) (node (lf 10891856397) (lf 29972569102) (lf 10891856397) (lf 10891856397)) (node (lf 62773995) (lf 8597925140658190) (lf 62773995) (lf 62773995))) (node (node (lf 48050839) (lf 26212366360) (lf 48050839) (lf 48050839)) (node (lf 15717393957) (lf 27674057774) (lf 15717393957) (lf 15717393957)) (node (lf 13040392721) (lf 15349185540144) (lf 13040392721) (lf 13040392721)) (node (lf 63298257) (lf 13491071125540) (lf 63298257) (lf 63298257)))) (node (node (node (lf 99979) (lf 33356385) (lf 8316453114640420) (lf 99979)) (node (lf 7824008820894862) (lf 34142485600) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8809175004832922) (lf 14595394670656) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 65385113) (lf 8316449356544008) (lf 65385113) (lf 65385113))) (node (node (lf 37558923) (lf 197927) (lf 8386823469955120) (lf 37558923)) (node (lf 12804953031818) (lf 11840164747288) (lf 12804953031818) (lf 12804953031818)) (node (lf 28642218693) (lf 16520352677966) (lf 28642218693) (lf 28642218693)) (node (lf 100003) (lf 8597237677450252) (lf 100003) (lf 100003))) (node (node (lf 23794622093) (lf 217431) (lf 23794622093) (lf 23794622093)) (node (lf 14914706983) (lf 14040004859934) (lf 14914706983) (lf 14914706983)) (node (lf 29717011085) (lf 28363014180) (lf 29717011085) (lf 29717011085)) (node (lf 6561189211801688108) (lf 6625951826855956) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 20574972553) (lf 42793006) (lf 20574972553) (lf 20574972553)) (node (lf 93751) (lf 17066889342004) (lf 93751) (lf 93751)) (node (lf 32401363601) (lf 15349724510264) (lf 32401363601) (lf 32401363601)) (node (lf 16808995381) (lf 16378094476330) (lf 16808995381) (lf 16808995381)))) (node (node (node (lf 39129733) (lf 31769153) (lf 8597653483974694) (lf 39129733)) (node (lf 10277415978025988) (lf 17061789064208) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 5696917197384345644) (lf 17070110579776) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 114331) (lf 5780426305054732) (lf 114331) (lf 114331))) (node (node (lf 9434640309819908) (lf 208177) (lf 8386823738390578) (lf 9434640309819908)) (node (lf 8200149541) (lf 13764315349016) (lf 8200149541) (lf 8200149541)) (node (lf 60657287) (lf 17483234342996) (lf 60657287) (lf 60657287)) (node (lf 60132005) (lf 8313701382760462) (lf 60132005) (lf 60132005))) (node (node (lf 7329364009621640) (lf 203117) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 10700453750265872) (lf 23110647852) (lf 10700453750265872) (lf 10700453750265872)) (node (lf 6020685853485732878) (lf 14523474927652) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 15195741743) (lf 6486038971179028) (lf 15195741743) (lf 15195741743))) (node (node (lf 15482395) (lf 25007276090) (lf 15482395) (lf 15482395)) (node (lf 25683644055) (lf 16521157978164) (lf 25683644055) (lf 25683644055)) (node (lf 6128983214411523092) (lf 6202088480577544) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33353271) (lf 13081438616632) (lf 33353271) (lf 33353271)))) (node (node (node (lf 39657095) (lf 208137) (lf 6486179362923562) (lf 39657095)) (node (lf 15829951136902) (lf 17061789073424) (lf 15829951136902) (lf 15829951136902)) (node (lf 8471207455) (lf 17488066179136) (lf 8471207455) (lf 8471207455)) (node (lf 113365) (lf 12940773193740) (lf 113365) (lf 113365))) (node (node (lf 10611335695) (lf 219451) (lf 8316593774820412) (lf 10611335695)) (node (lf 25412589197) (lf 20433649688) (lf 25412589197) (lf 25412589197)) (node (lf 52791945) (lf 15344344246284) (lf 52791945) (lf 52791945)) (node (lf 118473) (lf 6274931931766798) (lf 118473) (lf 118473))) (node (node (lf 9716666117399556) (lf 212349) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 32664022707) (lf 24444431406) (lf 32664022707) (lf 32664022707)) (node (lf 8389164117101710) (lf 15349719791654) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 123505) (lf 7331288541329428) (lf 123505) (lf 123505))) (node (node (lf 49624717) (lf 32538659) (lf 49624717) (lf 49624717)) (node (lf 16257413657) (lf 17479207780406) (lf 16257413657) (lf 16257413657)) (node (lf 60951) (lf 8595175556261896) (lf 60951) (lf 60951)) (node (lf 33484550841) (lf 6626091413294116) (lf 33484550841) (lf 33484550841))))) (node (node (node (node (lf 4650039322884967428) (lf 33349183) (lf 7330603494040612) (lf 4650039322884967428)) (node (lf 10069198377858062) (lf 16521179750484) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 33738290867) (lf 14181209250874) (lf 33738290867) (lf 33738290867)) (node (lf 23374361) (lf 6486037360566280) (lf 23374361) (lf 23374361))) (node (node (lf 20573393541) (lf 210207) (lf 8315767530480688) (lf 20573393541)) (node (lf 7931189803) (lf 19359907856) (lf 7931189803) (lf 7931189803)) (node (lf 17070649) (lf 8458432923343948) (lf 17070649) (lf 17070649)) (node (lf 124645) (lf 7330050516997132) (lf 124645) (lf 124645))) (node (node (lf 10876100109) (lf 215373) (lf 10876100109) (lf 10876100109)) (node (lf 6589009423) (lf 12803045880862) (lf 6589009423) (lf 6589009423)) (node (lf 5984022775292528652) (lf 15349713500174) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65920747) (lf 11291507836948) (lf 65920747) (lf 65920747))) (node (node (lf 48053911) (lf 13770109259806) (lf 48053911) (lf 48053911)) (node (lf 15719494197) (lf 28486707246) (lf 15719494197) (lf 15719494197)) (node (lf 15187874321) (lf 14527773057072) (lf 15187874321) (lf 15187874321)) (node (lf 16593399685296) (lf 11704633152550) (lf 16593399685296) (lf 16593399685296)))) (node (node (node (lf 68101) (lf 33354305) (lf 8598065532402724) (lf 68101)) (node (lf 21650813585) (lf 33328789624) (lf 21650813585) (lf 21650813585)) (node (lf 96829) (lf 26876088384) (lf 96829) (lf 96829)) (node (lf 47643) (lf 7331424369671176) (lf 47643) (lf 47643))) (node (node (lf 40705675) (lf 208167) (lf 7331842055243824) (lf 40705675)) (node (lf 16105366963338) (lf 12527360043032) (lf 16105366963338) (lf 16105366963338)) (node (lf 28642216581) (lf 8953350866919502) (lf 28642216581) (lf 28642216581)) (node (lf 28625445) (lf 8597649994313740) (lf 28625445) (lf 28625445))) (node (node (lf 28093784719) (lf 207763) (lf 28093784719) (lf 28093784719)) (node (lf 5444222897855679502) (lf 8739901728136222) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 31863442061) (lf 29976772656) (lf 31863442061) (lf 31863442061)) (node (lf 32408721069) (lf 8314801699702804) (lf 32408721069) (lf 32408721069))) (node (node (lf 24872563349) (lf 51150900) (lf 24872563349) (lf 24872563349)) (node (lf 5588619561984091174) (lf 26862452788) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 16520780028048) (lf 16797531170872) (lf 16520780028048) (lf 16520780028048)) (node (lf 6705727369736931380) (lf 12942925920304) (lf 6705727369736931380) (lf 6705727369736931380)))) (node (node (node (lf 43326085) (lf 201607) (lf 8316453383075878) (lf 43326085)) (node (lf 45435525) (lf 14038120556560) (lf 45435525) (lf 45435525)) (node (lf 8740697655) (lf 16521157978176) (lf 8740697655) (lf 8740697655)) (node (lf 128715) (lf 6273007517968396) (lf 128715) (lf 128715))) (node (node (lf 45423243) (lf 214325) (lf 8599304362041394) (lf 45423243)) (node (lf 14645748269) (lf 17062862815256) (lf 14645748269) (lf 14645748269)) (node (lf 10890807817) (lf 33318563936) (lf 10890807817) (lf 10890807817)) (node (lf 126695) (lf 12116139991054) (lf 126695) (lf 126695))) (node (node (lf 7330465535301768) (lf 197999) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 10703754299201552) (lf 14041883908140) (lf 10703754299201552) (lf 10703754299201552)) (node (lf 28105873039) (lf 14524548673572) (lf 28105873039) (lf 28105873039)) (node (lf 34288819947) (lf 8597101312237588) (lf 34288819947) (lf 34288819947))) (node (node (lf 79499) (lf 26886312000) (lf 79499) (lf 79499)) (node (lf 8668436978551958) (lf 32555060) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 32941386389) (lf 11014210853896) (lf 32941386389) (lf 32941386389)) (node (lf 65400551) (lf 16792290388024) (lf 65400551) (lf 65400551)))) (node (node (node (lf 52252295) (lf 206093) (lf 6627329169190954) (lf 52252295)) (node (lf 85669) (lf 7261743893483536) (lf 85669) (lf 85669)) (node (lf 17062194719) (lf 8458294947518536) (lf 17062194719) (lf 17062194719)) (node (lf 65119) (lf 5992632050796556) (lf 65119) (lf 65119))) (node (node (lf 21378702987) (lf 209815) (lf 8387374836385852) (lf 21378702987)) (node (lf 31859237549) (lf 17475181279256) (lf 31859237549) (lf 31859237549)) (node (lf 104011) (lf 14522663326732) (lf 104011) (lf 104011)) (node (lf 65391305) (lf 8597100506931214) (lf 65391305) (lf 65391305))) (node (node (lf 40184453) (lf 211867) (lf 40184453) (lf 40184453)) (node (lf 16655125669538) (lf 17479744648238) (lf 16655125669538) (lf 16655125669538)) (node (lf 15187877453) (lf 14523744937002) (lf 15187877453) (lf 15187877453)) (node (lf 29679185) (lf 8316588406111252) (lf 29679185) (lf 29679185))) (node (node (lf 49627789) (lf 34142485568) (lf 49627789) (lf 49627789)) (node (lf 48590489) (lf 17066889363510) (lf 48590489) (lf 48590489)) (node (lf 111303) (lf 12253577372680) (lf 111303) (lf 111303)) (node (lf 33356411) (lf 6485628801799204) (lf 33356411) (lf 33356411))))) (node (node (node (node (lf 83589) (lf 34290392767) (lf 6627328363884580) (lf 83589)) (node (lf 25677872795) (lf 32241664035) (lf 25677872795) (lf 25677872795)) (node (lf 25684698779) (lf 17067426234426) (lf 25684698779) (lf 25684698779)) (node (lf 31765065) (lf 6626912288924680) (lf 31765065) (lf 31765065))) (node (node (lf 27017945737) (lf 218399) (lf 7331017421516848) (lf 27017945737)) (node (lf 5372024291182269986) (lf 8953342545420304) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 35395) (lf 16520084242508) (lf 35395) (lf 35395)) (node (lf 124647) (lf 6486037897437196) (lf 124647) (lf 124647))) (node (node (lf 6581131785) (lf 221519) (lf 6581131785) (lf 6581131785)) (node (lf 14911036943) (lf 14039999610910) (lf 14911036943) (lf 14911036943)) (node (lf 28105348749) (lf 29972572180) (lf 28105348749) (lf 28105348749)) (node (lf 61707947) (lf 12665897381908) (lf 61707947) (lf 61707947))) (node (node (lf 7656974857) (lf 26213939230) (lf 7656974857) (lf 7656974857)) (node (lf 8201194005) (lf 34124382254) (lf 8201194005) (lf 8201194005)) (node (lf 32401366733) (lf 14524552343602) (lf 32401366733) (lf 32401366733)) (node (lf 65923827) (lf 16240118650918) (lf 65923827) (lf 65923827)))) (node (node (node (lf 18092549) (lf 32830065) (lf 8601226628356132) (lf 18092549)) (node (lf 20003) (lf 10877021469712) (lf 20003) (lf 20003)) (node (lf 8202775085) (lf 27405621312) (lf 8202775085) (lf 8202775085)) (node (lf 38427) (lf 8599298724896776) (lf 38427) (lf 38427))) (node (node (lf 53302923) (lf 207147) (lf 6627330242932786) (lf 53302923)) (node (lf 6588487181) (lf 20426287128) (lf 6588487181) (lf 6588487181)) (node (lf 8036632260609156) (lf 16521157984340) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 125669) (lf 8316449893414924) (lf 125669) (lf 125669))) (node (node (lf 28089588361) (lf 217441) (lf 28089588361) (lf 28089588361)) (node (lf 15179472429) (lf 16513910226974) (lf 15179472429) (lf 15179472429)) (node (lf 8317833031813260) (lf 29978869816) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 32408705709) (lf 6204151675507732) (lf 32408705709) (lf 32408705709))) (node (node (lf 29173826201) (lf 34142485556) (lf 29173826201) (lf 29173826201)) (node (lf 24878343847) (lf 25198644) (lf 24878343847) (lf 24878343847)) (node (lf 109267) (lf 16247776401468) (lf 109267) (lf 109267)) (node (lf 33350345956) (lf 16241460828208) (lf 33350345956) (lf 33350345956)))) (node (node (node (lf 51726981) (lf 207763) (lf 8390120662685734) (lf 51726981)) (node (lf 7394315783) (lf 12801166832656) (lf 7394315783) (lf 7394315783)) (node (lf 8740695599) (lf 32241664064) (lf 8740695599) (lf 8740695599)) (node (lf 113245) (lf 6906326220285964) (lf 113245) (lf 113245))) (node (node (lf 45425293) (lf 213303) (lf 8316455798995000) (lf 45425293)) (node (lf 14641547789) (lf 13764328984600) (lf 14641547789) (lf 14641547789)) (node (lf 11546532115679240) (lf 8953905186140272) (lf 11546532115679240) (lf 11546532115679240)) (node (lf 62770855) (lf 14315163262990) (lf 62770855) (lf 62770855))) (node (node (lf 47000211) (lf 216433) (lf 47000211) (lf 47000211)) (node (lf 63267473) (lf 23118004268) (lf 63267473) (lf 63267473)) (node (lf 32132404935) (lf 14527769911332) (lf 32132404935) (lf 32132404935)) (node (lf 34288819919) (lf 7330601346556948) (lf 34288819919) (lf 34288819919))) (node (node (lf 49102491) (lf 28496930880) (lf 49102491) (lf 49102491)) (node (lf 7664855577) (lf 12806267106358) (lf 7664855577) (lf 7664855577)) (node (lf 8600134121530516) (lf 6272594664233992) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 66973415) (lf 16380510395452) (lf 66973415) (lf 66973415)))) (node (node (node (lf 3359904261) (lf 215313) (lf 6697972791801898) (lf 3359904261)) (node (lf 85641) (lf 14038125811728) (lf 85641) (lf 85641)) (node (lf 34275686047) (lf 8458432386473032) (lf 34275686047) (lf 34275686047)) (node (lf 114335) (lf 6625950753114124) (lf 114335) (lf 114335))) (node (node (lf 27824824975) (lf 219457) (lf 8599305704218684) (lf 27824824975)) (node (lf 31855037069) (lf 21231590430) (lf 31855037069) (lf 31855037069)) (node (lf 61709003) (lf 14523737072652) (lf 61709003) (lf 61709003)) (node (lf 127729) (lf 7331012858114062) (lf 127729) (lf 127729))) (node (node (lf 14588969297028) (lf 26210254864) (lf 14588969297028) (lf 14588969297028)) (node (lf 8202250803) (lf 32241647662) (lf 8202250803) (lf 8202250803)) (node (lf 10892382737) (lf 14525355555882) (lf 10892382737) (lf 10892382737)) (node (lf 29663793) (lf 8601224480872468) (lf 29663793) (lf 29663793))) (node (node (lf 58010253) (lf 26894712904) (lf 58010253) (lf 58010253)) (node (lf 33334586520) (lf 17066890424374) (lf 33334586520) (lf 33334586520)) (node (lf 126675) (lf 14315161690120) (lf 126675) (lf 126675)) (node (lf 66975467) (lf 8315216164049956) (lf 66975467) (lf 66975467))))) (node (node (node (node (lf 83591) (lf 17556546632894) (lf 8597653215539236) (lf 83591)) (node (lf 25677344399) (lf 33328787552) (lf 25677344399) (lf 25677344399)) (node (lf 25145726619) (lf 17067427295290) (lf 25145726619) (lf 25145726619)) (node (lf 65385173) (lf 7331012052807688) (lf 65385173) (lf 65385173))) (node (node (lf 71179) (lf 202021) (lf 6697973597108272) (lf 71179)) (node (lf 25144153739) (lf 10878092065816) (lf 25144153739) (lf 25144153739)) (node (lf 100933) (lf 16520087396428) (lf 100933) (lf 100933)) (node (lf 120515) (lf 8597100238495756) (lf 120515) (lf 120515))) (node (node (lf 9575653213215756) (lf 218453) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 8468059663) (lf 17063668121630) (lf 8468059663) (lf 8468059663)) (node (lf 29717011141) (lf 14523470733332) (lf 29717011141) (lf 29717011141)) (node (lf 16806894125) (lf 5992633124538388) (lf 16806894125) (lf 16806894125))) (node (node (lf 5047131659050690568) (lf 26894700590) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 5550549658663143444) (lf 17488066179118) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 32401366673) (lf 16247773780018) (lf 32401366673) (lf 32401366673)) (node (lf 8813030826419378) (lf 12942120613930) (lf 8813030826419378) (lf 8813030826419378)))) (node (node (node (lf 9710085) (lf 32825921) (lf 6486178826052646) (lf 9710085)) (node (lf 85667) (lf 19341007888) (lf 85667) (lf 85667)) (node (lf 16794286645) (lf 17482160576576) (lf 16794286645) (lf 16794286645)) (node (lf 113355) (lf 6202226456402956) (lf 113355) (lf 113355))) (node (node (lf 9432437527680004) (lf 219439) (lf 8386548860481586) (lf 9432437527680004)) (node (lf 14641550885) (lf 12527362665496) (lf 14641550885) (lf 14641550885)) (node (lf 54366919) (lf 8742245438120020) (lf 54366919) (lf 54366919)) (node (lf 62245573) (lf 8317824282959884) (lf 62245573) (lf 62245573))) (node (node (lf 23798817417) (lf 200035) (lf 23798817417) (lf 23798817417)) (node (lf 8737020433) (lf 17063669198878) (lf 8737020433) (lf 8737020433)) (node (lf 106063) (lf 31730778220) (lf 106063) (lf 106063)) (node (lf 16524545464492) (lf 7330051590738964) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 7612489329617032) (lf 25007259706) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 25684176535) (lf 34124365876) (lf 25684176535) (lf 25684176535)) (node (lf 109141) (lf 14527778299972) (lf 109141) (lf 109141)) (node (lf 33350338772) (lf 12943194355762) (lf 33350338772) (lf 33350338772)))) (node (node (node (lf 10231303) (lf 198921) (lf 6908254392180778) (lf 10231303)) (node (lf 10351222038742022) (lf 14175560040464) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 17062723119) (lf 17074673999936) (lf 17062723119) (lf 17062723119)) (node (lf 24422989) (lf 11703822603276) (lf 24422989) (lf 24422989))) (node (node (lf 53828237) (lf 205113) (lf 8317830188539960) (lf 53828237)) (node (lf 31856089771) (lf 8740313239693336) (lf 31856089771) (lf 31856089771)) (node (lf 52792969) (lf 14525078206472) (lf 52792969) (lf 52792969)) (node (lf 63295177) (lf 6625951021549582) (lf 63295177) (lf 63295177))) (node (node (lf 76309) (lf 203659) (lf 76309) (lf 76309)) (node (lf 7933290003) (lf 32241641518) (lf 7933290003) (lf 7933290003)) (node (lf 8389164252632262) (lf 16795915315236) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 16524813913294) (lf 7331013663420436) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 42284685) (lf 32255041600) (lf 42284685) (lf 42284685)) (node (lf 16255315481) (lf 24452825142) (lf 16255315481) (lf 16255315481)) (node (lf 45591) (lf 5780425768183816) (lf 45591) (lf 45591)) (node (lf 31779385) (lf 16244145182788) (lf 31779385) (lf 31779385)))) (node (node (node (lf 9293625257364484) (lf 205077) (lf 8386822664648746) (lf 9293625257364484)) (node (lf 94885) (lf 8458424870280208) (lf 94885) (lf 94885)) (node (lf 34141467806) (lf 17069305282632) (lf 34141467806) (lf 34141467806)) (node (lf 54885) (lf 8314800625960972) (lf 54885) (lf 54885))) (node (node (lf 7258857692533894) (lf 202053) (lf 7331843934292030) (lf 7258857692533894)) (node (lf 8316454742348940) (lf 21223204894) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 61707915) (lf 16246153205772) (lf 61707915) (lf 61707915)) (node (lf 120427) (lf 6909075267811342) (lf 120427) (lf 120427))) (node (node (lf 14433815) (lf 26212335640) (lf 14433815) (lf 14433815)) (node (lf 8201201189) (lf 14045636759598) (lf 8201201189) (lf 8201201189)) (node (lf 13040392777) (lf 16247771682858) (lf 13040392777) (lf 13040392777)) (node (lf 32409246385) (lf 12254120535076) (lf 32409246385) (lf 32409246385))) (node (node (lf 15139800164492) (lf 14183643782220) (lf 15139800164492) (lf 15139800164492)) (node (lf 5660817894048293930) (lf 14593515618362) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 126663) (lf 6625950216243208) (lf 126663) (lf 126663)) (node (lf 17488499299514) (lf 6626778608066596) (lf 17488499299514) (lf 17488499299514)))))) (node (node (node (node (node (lf 5639) (lf 16807942717) (lf 6486178557617188) (lf 5639)) (node (lf 81439) (lf 27691645006) (lf 81439) (lf 81439)) (node (lf 33738816187) (lf 17479744651322) (lf 33738816187) (lf 33738816187)) (node (lf 25473621) (lf 6626362533106696) (lf 25473621) (lf 25473621))) (node (node (lf 27015844487) (lf 217369) (lf 6486180168229936) (lf 27015844487)) (node (lf 94857) (lf 14587888969744) (lf 94857) (lf 94857)) (node (lf 17071673) (lf 8953899817431112) (lf 17071673) (lf 17071673)) (node (lf 6381115388755739682) (lf 6485625580573708) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 74257) (lf 216393) (lf 74257) (lf 74257)) (node (lf 6589011471) (lf 6556821374921758) (lf 6589011471) (lf 6589011471)) (node (lf 14651005453) (lf 15346492262414) (lf 14651005453) (lf 14651005453)) (node (lf 65919723) (lf 7331837491841038) (lf 65919723) (lf 65919723))) (node (node (lf 41758355) (lf 17480959458328) (lf 41758355) (lf 41758355)) (node (lf 15717393941) (lf 17070110579758) (lf 15717393941) (lf 15717393941)) (node (lf 15187876369) (lf 14525088692272) (lf 15187876369) (lf 15187876369)) (node (lf 63298225) (lf 14315704852516) (lf 63298225) (lf 63298225)))) (node (node (node (lf 83603) (lf 33356353) (lf 8386821859342372) (lf 83603)) (node (lf 7824008685366414) (lf 32255047792) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8809175004828826) (lf 26868748352) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 17071611154584) (lf 8386818101245960) (lf 17071611154584) (lf 17071611154584))) (node (node (lf 40704651) (lf 200999) (lf 8597929704060976) (lf 40704651)) (node (lf 16105367230114) (lf 20417895448) (lf 16105367230114) (lf 16105367230114)) (node (lf 30789702341) (lf 17070110589006) (lf 30789702341) (lf 30789702341)) (node (lf 8530729332999330) (lf 6627325142659084) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 28089589389) (lf 218455) (lf 28089589389) (lf 28089589389)) (node (lf 14910508559) (lf 8458289310373918) (lf 14910508559) (lf 14910508559)) (node (lf 31864494733) (lf 29973626916) (lf 31864494733) (lf 31864494733)) (node (lf 6561611630829410348) (lf 6696320571557908) (lf 6561611630829410348) (lf 6561611630829410348))) (node (node (lf 24870465173) (lf 51181614) (lf 24870465173) (lf 24870465173)) (node (lf 7664854567) (lf 24460160052) (lf 7664854567) (lf 7664854567)) (node (lf 16520780028104) (lf 15352408875064) (lf 16520780028104) (lf 16520780028104)) (node (lf 16271059509) (lf 16790411339818) (lf 16271059509) (lf 16271059509)))) (node (node (node (lf 43324037) (lf 29672001) (lf 6697972254930982) (lf 43324037)) (node (lf 10280715588487714) (lf 19359882256) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 49641133) (lf 27681397824) (lf 49641133) (lf 49641133)) (node (lf 108235) (lf 5850795049756684) (lf 108235) (lf 108235))) (node (node (lf 38083211) (lf 197939) (lf 8597929972496434) (lf 38083211)) (node (lf 6588484109) (lf 14176633782296) (lf 6588484109) (lf 6588484109)) (node (lf 8106588688450694) (lf 17074673999968) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 118375) (lf 11291506264078) (lf 118375) (lf 118375))) (node (node (lf 7330463521249416) (lf 204141) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 10703754299202604) (lf 16515789258796) (lf 10703754299202604) (lf 10703754299202604)) (node (lf 6020685853485730830) (lf 15348108648484) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 6597710796861000782) (lf 6626776460582932) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 15480339) (lf 26221264954) (lf 15480339) (lf 15480339)) (node (lf 33201942183) (lf 17070915889204) (lf 33201942183) (lf 33201942183)) (node (lf 32940337861) (lf 6624300948789256) (lf 32940337861) (lf 32940337861)) (node (lf 31247927) (lf 14318389207096) (lf 31247927) (lf 31247927)))) (node (node (node (lf 43851399) (lf 198925) (lf 7330604299346986) (lf 43851399)) (node (lf 46485157) (lf 19359891472) (lf 46485157) (lf 46485157)) (node (lf 17062196783) (lf 34124396608) (lf 17062196783) (lf 17062196783)) (node (lf 113357) (lf 14315162738700) (lf 113357) (lf 113357))) (node (node (lf 10615529999) (lf 220475) (lf 8386962519522364) (lf 10615529999)) (node (lf 31859235499) (lf 17475181264920) (lf 31859235499) (lf 31859235499)) (node (lf 56992457) (lf 29972568076) (lf 56992457) (lf 56992457)) (node (lf 65397477) (lf 6486038165872654) (lf 65397477) (lf 65397477))) (node (node (lf 9716666118187524) (lf 213919) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 32662972051) (lf 24460160046) (lf 32662972051) (lf 32662972051)) (node (lf 107089) (lf 16795915839526) (lf 107089) (lf 107089)) (node (lf 29679213) (lf 8316450967156756) (lf 29679213) (lf 29679213))) (node (node (lf 42281613) (lf 42793024) (lf 42281613) (lf 42281613)) (node (lf 10981929802819608) (lf 13768355516470) (lf 10981929802819608) (lf 10981929802819608)) (node (lf 6165082517612825622) (lf 11291504691208) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 65385145) (lf 7329778860313636) (lf 65385145) (lf 65385145))))) (node (node (node (node (lf 69253) (lf 6885977045520137278) (lf 8315765919867940) (lf 69253)) (node (lf 10069198377856014) (lf 28496951380) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25416259227) (lf 14593526114362) (lf 25416259227) (lf 25416259227)) (node (lf 25473609) (lf 6626774849970184) (lf 25473609) (lf 25473609))) (node (node (lf 38081157) (lf 213279) (lf 8597242509288496) (lf 38081157)) (node (lf 7931188747) (lf 17474107523088) (lf 7931188747) (lf 7931188747)) (node (lf 17070641) (lf 8739907902151756) (lf 17070641) (lf 17070641)) (node (lf 117443) (lf 8315212942824460) (lf 117443) (lf 117443))) (node (node (lf 6581132809) (lf 210255) (lf 6581132809) (lf 6581132809)) (node (lf 14911036967) (lf 12803061609502) (lf 14911036967) (lf 14911036967)) (node (lf 5984586550283113484) (lf 16247764342798) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62772939) (lf 11703824700436) (lf 62772939) (lf 62772939))) (node (node (lf 48049799) (lf 14044987168798) (lf 48049799) (lf 48049799)) (node (lf 7664323093) (lf 32241664046) (lf 7664323093) (lf 7664323093)) (node (lf 15192072721) (lf 16246162642992) (lf 15192072721) (lf 15192072721)) (node (lf 124531) (lf 12116950016038) (lf 124531) (lf 124531)))) (node (node (node (lf 3412485) (lf 33350241) (lf 8317002870458404) (lf 3412485)) (node (lf 42283665) (lf 33337178232) (lf 42283665) (lf 42283665)) (node (lf 8740173365) (lf 17481623703616) (lf 8740173365) (lf 8740173365)) (node (lf 42571) (lf 7331836686534664) (lf 42571) (lf 42571))) (node (node (lf 44899979) (lf 197931) (lf 8317004481071152) (lf 44899979)) (node (lf 88621) (lf 20417898520) (lf 88621) (lf 88621)) (node (lf 8036632798268098) (lf 17070111649870) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 30722597) (lf 6697968765270028) (lf 30722597) (lf 30722597))) (node (node (lf 28097979023) (lf 211297) (lf 28097979023) (lf 28097979023)) (node (lf 90673) (lf 14177451154462) (lf 90673) (lf 90673)) (node (lf 31867640461) (lf 28366684210) (lf 31867640461) (lf 31867640461)) (node (lf 31871310509) (lf 8596276678510612) (lf 31871310509) (lf 31871310509))) (node (node (lf 29167530645) (lf 26894700596) (lf 29167530645) (lf 29167530645)) (node (lf 5588619561984091158) (lf 27400372276) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 16520780026000) (lf 14526165583932) (lf 16520780026000) (lf 16520780026000)) (node (lf 6705727163172169780) (lf 13080364874800) (lf 6705727163172169780) (lf 6705727163172169780)))) (node (node (node (lf 51714693) (lf 203659) (lf 8386822127777830) (lf 51714693)) (node (lf 60119717) (lf 19352545296) (lf 60119717) (lf 60119717)) (node (lf 8740697647) (lf 17070915889216) (lf 8740697647) (lf 8740697647)) (node (lf 104091) (lf 6484113752074252) (lf 104091) (lf 104091))) (node (node (lf 53811851) (lf 219445) (lf 8601228507404338) (lf 53811851)) (node (lf 14642600461) (lf 20433633304) (lf 14642600461) (lf 14642600461)) (node (lf 11546532115680324) (lf 17488066179168) (lf 11546532115680324) (lf 11546532115680324)) (node (lf 118471) (lf 12253578945550) (lf 118471) (lf 118471))) (node (node (lf 75283) (lf 203119) (lf 75283) (lf 75283)) (node (lf 46488209) (lf 8458840945240108) (lf 46488209) (lf 46488209)) (node (lf 32132931271) (lf 15349182394404) (lf 32132931271) (lf 32132931271)) (node (lf 32409245391) (lf 6486176410133524) (lf 32409245391) (lf 32409245391))) (node (node (lf 95899) (lf 26894700608) (lf 95899) (lf 95899)) (node (lf 8668436843023510) (lf 17074673999924) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 32939281045) (lf 5780013451320328) (lf 32939281045) (lf 32939281045)) (node (lf 65400503) (lf 13494292351036) (lf 65400503) (lf 65400503)))) (node (node (node (lf 6977933276680327) (lf 208141) (lf 7331016616210474) (lf 6977933276680327)) (node (lf 48587431) (lf 13763247902736) (lf 48587431) (lf 48587431)) (node (lf 17062190623) (lf 8739769926326344) (lf 17062190623) (lf 17062190623)) (node (lf 48671) (lf 6203738284902412) (lf 48671) (lf 48671))) (node (node (lf 27821153931) (lf 211265) (lf 8598481070491708) (lf 27821153931)) (node (lf 31856089741) (lf 12528165346334) (lf 31856089741) (lf 31856089741)) (node (lf 20748875) (lf 15347297047564) (lf 20748875) (lf 20748875)) (node (lf 127717) (lf 6486175604827150) (lf 127717) (lf 127717))) (node (node (lf 55915157) (lf 219519) (lf 55915157) (lf 55915157)) (node (lf 16654588003474) (lf 27669332014) (lf 16654588003474) (lf 16654588003474)) (node (lf 10892384785) (lf 14524550246442) (lf 10892384785) (lf 10892384785)) (node (lf 29679153) (lf 8598063384919060) (lf 29679153) (lf 29679153))) (node (node (lf 58016397) (lf 14045667956808) (lf 58016397) (lf 58016397)) (node (lf 65368759) (lf 24460181558) (lf 65368759) (lf 65368759)) (node (lf 126681) (lf 12665894236168) (lf 126681) (lf 126681)) (node (lf 32831035) (lf 6626366291203108) (lf 32831035) (lf 32831035))))) (node (node (node (node (lf 99973) (lf 17557085609182) (lf 7331015810904100) (lf 99973)) (node (lf 25677872791) (lf 32255041632) (lf 25677872791) (lf 25677872791)) (node (lf 33738815155) (lf 24997052474) (lf 33738815155) (lf 33738815155)) (node (lf 23368217) (lf 7330599735944200) (lf 23368217) (lf 23368217))) (node (node (lf 52765321) (lf 220447) (lf 8316179847344176) (lf 52765321)) (node (lf 5372023466279846922) (lf 17061790150672) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 101059) (lf 17069842153548) (lf 101059) (lf 101059)) (node (lf 118467) (lf 6626775386841100) (lf 118467) (lf 118467))) (node (node (lf 10876099081) (lf 203089) (lf 10876099081) (lf 10876099081)) (node (lf 8468059687) (lf 14177439088670) (lf 8468059687) (lf 8468059687)) (node (lf 31863445189) (lf 14521860114452) (lf 31863445189) (lf 31863445189)) (node (lf 8812479994762410) (lf 12940775290900) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 9855475836790792) (lf 17480961031198) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 15719492133) (lf 17074673999918) (lf 15719492133) (lf 15719492133)) (node (lf 28105874065) (lf 15349186064434) (lf 28105874065) (lf 28105874065)) (node (lf 64349875) (lf 16377557605414) (lf 64349875) (lf 64349875)))) (node (node (node (lf 5511685) (lf 32830049) (lf 6626366559638566) (lf 5511685)) (node (lf 22051) (lf 10877029858320) (lf 22051) (lf 22051)) (node (lf 16793237045) (lf 16520084232256) (lf 16793237045) (lf 16793237045)) (node (lf 63003) (lf 5217064030575628) (lf 63003) (lf 63003))) (node (node (lf 7118946179815563) (lf 208171) (lf 6697698987634738) (lf 7118946179815563)) (node (lf 14642600491) (lf 16513104898072) (lf 14642600491) (lf 14642600491)) (node (lf 8036632797480068) (lf 17070915895380) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 117445) (lf 8386818638116876) (lf 117445) (lf 117445))) (node (node (lf 23798817421) (lf 218465) (lf 23798817421) (lf 23798817421)) (node (lf 8737021457) (lf 17063668138014) (lf 8737021457) (lf 8737021457)) (node (lf 8318658068976780) (lf 28369305660) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 31869737645) (lf 6274520420209684) (lf 31869737645) (lf 31869737645))) (node (node (lf 6484940155332744) (lf 26220199990) (lf 6484940155332744) (lf 6484940155332744)) (node (lf 24878343831) (lf 32241647668) (lf 24878343831) (lf 24878343831)) (node (lf 108227) (lf 16383604743228) (lf 108227) (lf 108227)) (node (lf 33350345940) (lf 16378899782704) (lf 33350345940) (lf 33350345940)))) (node (node (node (lf 69127) (lf 208131) (lf 6274935689863210) (lf 69127)) (node (lf 10347922430116870) (lf 8457050480735248) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 8740695583) (lf 33317503040) (lf 8740695583) (lf 8740695583)) (node (lf 25475669) (lf 8313701114325004) (lf 25475669) (lf 25475669))) (node (node (lf 53813901) (lf 214327) (lf 8386824543696952) (lf 53813901)) (node (lf 14645746189) (lf 14039206893592) (lf 14645746189) (lf 14645746189)) (node (lf 52793029) (lf 17486992439408) (lf 52793029) (lf 52793029)) (node (lf 64868007) (lf 16239308625934) (lf 64868007) (lf 64868007))) (node (node (lf 47001235) (lf 218023) (lf 47001235) (lf 47001235)) (node (lf 32258742416) (lf 16515792429100) (lf 32258742416) (lf 32258742416)) (node (lf 27836386959) (lf 15352403632164) (lf 27836386959) (lf 27836386959)) (node (lf 34288293583) (lf 8315763772384276) (lf 34288293583) (lf 34288293583))) (node (node (lf 49100435) (lf 28505319488) (lf 49100435) (lf 49100435)) (node (lf 16255315509) (lf 8949636793922614) (lf 16255315509) (lf 16255315509)) (node (lf 8600133718083732) (lf 6624438387743752) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 66973367) (lf 16792827258940) (lf 66973367) (lf 66973367)))) (node (node (node (lf 9804456457) (lf 216337) (lf 6909079025907754) (lf 9804456457)) (node (lf 48587429) (lf 8458287431325712) (lf 48587429) (lf 48587429)) (node (lf 34275683999) (lf 14183088299080) (lf 34275683999) (lf 34275683999)) (node (lf 25473617) (lf 6696319497816076) (lf 25473617) (lf 25473617))) (node (node (lf 27824823947) (lf 220481) (lf 8390123615475772) (lf 27824823947)) (node (lf 6626779844921484) (lf 17063668112414) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 53843595) (lf 15348370793484) (lf 53843595) (lf 53843595)) (node (lf 123593) (lf 8316175283941390) (lf 123593) (lf 123593))) (node (node (lf 77335) (lf 16518884679696) (lf 77335) (lf 77335)) (node (lf 7664330277) (lf 33317486638) (lf 7664330277) (lf 7664330277)) (node (lf 15192072783) (lf 14526160865322) (lf 15192072783) (lf 15192072783)) (node (lf 12955629021863984) (lf 11429486808100) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 58030741) (lf 16519569137736) (lf 58030741) (lf 58030741)) (node (lf 95803) (lf 17479207811126) (lf 95803) (lf 95803)) (node (lf 108183) (lf 16239307053064) (lf 108183) (lf 108183)) (node (lf 66975419) (lf 8596691142857764) (lf 66975419) (lf 66975419))))) (node (node (node (node (lf 99975) (lf 8989227831901374) (lf 6697971986495524) (lf 99975)) (node (lf 7821947101064334) (lf 33337176160) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 33737762475) (lf 8953897938382906) (lf 33737762475) (lf 33737762475)) (node (lf 56994457) (lf 6697968228399112) (lf 56994457) (lf 56994457))) (node (node (lf 3938827) (lf 204069) (lf 6909079831214128) (lf 3938827)) (node (lf 31590275755) (lf 10878103600152) (lf 31590275755) (lf 31590275755)) (node (lf 11428729413) (lf 17069843214412) (lf 11428729413) (lf 11428729413)) (node (lf 120483) (lf 6486175336391692) (lf 120483) (lf 120483))) (node (node (lf 9575653213215752) (lf 221525) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 14914706987) (lf 21238939678) (lf 14914706987) (lf 14914706987)) (node (lf 31864494789) (lf 15348104454164) (lf 31864494789) (lf 31864494789)) (node (lf 15195216429) (lf 6203739358644244) (lf 15195216429) (lf 15195216429))) (node (node (lf 9857679021583368) (lf 27431573550) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 5552520258781471780) (lf 34124396590) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 32401365705) (lf 16795918985266) (lf 32401365705) (lf 32401365705)) (node (lf 125557) (lf 13491876431914) (lf 125557) (lf 125557)))) (node (node (node (lf 18098693) (lf 32817729) (lf 6627328632320038) (lf 18098693)) (node (lf 87715) (lf 19344153616) (lf 87715) (lf 87715)) (node (lf 16794286637) (lf 14596199980096) (lf 16794286637) (lf 16794286637)) (node (lf 128733) (lf 6272595201104908) (lf 128733) (lf 128733))) (node (node (lf 4830535838627795972) (lf 198961) (lf 8597655094587442) (lf 4830535838627795972)) (node (lf 8199099917) (lf 8738251655375896) (lf 8199099917) (lf 8199099917)) (node (lf 52792967) (lf 16521161138260) (lf 52792967) (lf 52792967)) (node (lf 62245541) (lf 8601223407130636) (lf 62245541) (lf 62245541))) (node (node (lf 28093784713) (lf 209251) (lf 28093784713) (lf 28093784713)) (node (lf 15183667757) (lf 23099104300) (lf 15183667757) (lf 15183667757)) (node (lf 14919441935) (lf 31733923948) (lf 14919441935) (lf 14919441935)) (node (lf 16317982808236) (lf 8315214016566292) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 7612490269928584) (lf 26221248570) (lf 7612490269928584) (lf 7612490269928584)) (node (lf 25683650215) (lf 17069842143284) (lf 25683650215) (lf 25683650215)) (node (lf 15725791765) (lf 16799286225004) (lf 15725791765) (lf 15725791765)) (node (lf 126583) (lf 14317583900722) (lf 126583) (lf 126583)))) (node (node (node (lf 37556871) (lf 200969) (lf 7330466860392490) (lf 37556871)) (node (lf 48057991) (lf 14587878473744) (lf 48057991) (lf 48057991)) (node (lf 17062723103) (lf 32244817984) (lf 17062723103) (lf 17062723103)) (node (lf 32815701) (lf 12116139466764) (lf 32815701) (lf 32815701))) (node (node (lf 7189451020506244) (lf 210235) (lf 8599305167347768) (lf 7189451020506244)) (node (lf 25412589221) (lf 14588962711576) (lf 25412589221) (lf 25412589221)) (node (lf 54891205) (lf 14527762571272) (lf 54891205) (lf 54891205)) (node (lf 123623) (lf 6626088460504078) (lf 123623) (lf 123623))) (node (node (lf 11422413333) (lf 215971) (lf 11422413333) (lf 11422413333)) (node (lf 5514450355327091730) (lf 33317480494) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 7825252091006094) (lf 16797525927972) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 17487022118094) (lf 8316176089247764) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 49627803) (lf 32263430208) (lf 49627803) (lf 49627803)) (node (lf 8739121689) (lf 16517131436086) (lf 8739121689) (lf 8739121689)) (node (lf 42567) (lf 6273006981097480) (lf 42567) (lf 42567)) (node (lf 65400565) (lf 16245755795536) (lf 65400565) (lf 65400565)))) (node (node (node (lf 9293625259201030) (lf 206101) (lf 8597928898754602) (lf 9293625259201030)) (node (lf 84617) (lf 8739899849088016) (lf 84617) (lf 84617)) (node (lf 34141465758) (lf 26876100680) (lf 34141465758) (lf 34141465758)) (node (lf 58981) (lf 8596275604768780) (lf 58981) (lf 58981))) (node (node (lf 14175577117830) (lf 206149) (lf 8317831799152708) (lf 14175577117830)) (node (lf 8316454338906252) (lf 13765120649246) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 8247326714725514) (lf 16247763818508) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 29153899) (lf 7331287736023054) (lf 29153899) (lf 29153899))) (node (node (lf 40185491) (lf 13770107686936) (lf 40185491) (lf 40185491)) (node (lf 8201201173) (lf 17069305270318) (lf 8201201173) (lf 8201201173)) (node (lf 15187876425) (lf 16383600024618) (lf 15187876425) (lf 15187876425)) (node (lf 63299281) (lf 12666437398564) (lf 63299281) (lf 63299281))) (node (node (lf 15143559836820) (lf 27431583820) (lf 15143559836820) (lf 15143559836820)) (node (lf 5660817894048293914) (lf 24989696058) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 102039) (lf 8596275067897864) (lf 102039) (lf 102039)) (node (lf 32828013) (lf 6697147352768548) (lf 32828013) (lf 32828013)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a5490b24282aa8c69bc5242c4c601687ee11da2d68c945274b09149131c4f2709847611a846e11c9c067059c2e1349c3a149849e16f9c461c5871a2459bc671a82aa8b58f2e14e853e209883e20e84c5149c46a70184d270e847270b846e70584767049bc602882aa1288d1a36186e271a88121c69c45016c4f2709805a70b90ce13e9c3a1ba86f21bd890a1f59c466f19c6a705855e12685e217985266e49c6245791623809096426917e4a0914e2e691521a38e4a1e98cf612ca311454c4f23b99c253c7cf1e3dc509f427915149fcd0e42c927d46dc55e13c9c2611d802205484a26e48d7e1679c611f5c4761bc86f66f187d671a50cf0169c2e13c8a76136a2952e6ca02284a27a7174a778c7890b11d86ea1bc86f67119bc671a85be1f5c0a236184a11dcc9320348ab6369898d016c4760169bc60288a768c7a32a0169bc611d87728838f2e71a871a2239c451dce32a1dc9c16127855e0169bc60aa80a213c9c2666f99c21d286ca18285264579096433917e46d890a17985ea7119b921c689160509c6a1a38eca3da8fb61f583260ba8b9e2e6839e71780760618a028ccce728cbce0e3848ca5242c77270584f21828526457909645fa32a1579c26718a3327118806716890a8cb6333718855e13c9c26245a32f3b9868d149c55e13c8526709460b705860a709632b1dc9c16157805a6f182aa13c9c2611da2d61b59c6a13e9c3a1c69c4617885e66e49c620508e0214c9162426914e403860b8a5860a1df9c59403c2aa11d86e23cd8d421b580a2136874a66f99c270184ae02b80ba0159bb6058815a240c3ee32947730169bc60aa84f2709847616f85c67119c621dca2d61b59c6a1c6900e70e87667168902602477317185be711849e209883e20e853a14f87723cba32771a871a8c763231a38b9745292c245f477313c9c267119c5a2409c621319c6a1c6900e70e84d270186165bc44c711da20e71682aa02899be670877213189363298b9a3dd44c735380561318d4e0158fb20c787991dcc47688382aa02884f270999be67084d21db87721f69c060ba86162e593363018d4e2628055016c05a7059c1216f9c468c6c7168c762cb010853a1b85c1311d9c123458d1a3619c6a1cc9c4620486e20108555704c47612880220099c121b88d361555c1311d84a2026a2ca70e82ba204883a711873271aa3221f79c123328405016c05a1d2a31a8c89c6a1c9a31d8c8c4763618f2e12880261b7405b016a31b8c6a31f13e9c39149c52614a9b9238085ea718631b157851613c871671185e21799b92718814238085328c5d15e425917e136a2c3709a2963b989221a3405b13e9c3a1c58726711805a71a4527050856a149405b13c9c2611d8d863cb84a2009802e016809a02aa2d66e49c5e201814215a9c5a18285264579162425909a453a2c28c4c4da70162c312c8d8e364a2c23539c662848e0a718630f453a30b4b191618c1c2a21af630311d84a18bfc25607d62fb6e4809a12862f724b80aa36289658bccd3639d50ff24b80aa362896942ad0aa43f62ef4b0915d8bac47629dcd721284a6b29d8c7a29a62e727b8a6d8b8e26e10150db49690d98b7cc368b6ccca2ea51fb4ae91f98b5cf2e1b862d34a2913b4ae91398b3ce2a05a85558b2c7161bc87267119c2e71a88128b1cd863cb86e200984a18b0d0ce06162bf186861e6ed9c660578e83388855139ece7a3458e818aec46e02e863212d62b707298898accd2639c62af439a2a74b69119081d50a62f420308080320815c133cb8f71536d4da8a99c122bf8ad253e54db8ab9c125388ada53662af8ab98da2b798e98abcb0e2bd98d18aadc462469c39542d06a410907263054a3528950a3d5952d8a9cb1a2c08aea6465c1353994ee2b994d5702cdf613c8d6617f5bb30e69ba305a8ca5188dc0a1889c121839bb1188c6221829ba1702dc226e9863a70262a30588ca58a7c15e38585598a6c6a606a8291483d2ae48362977019c261819c156ffc03e0078d8225a5bcb078a2516eedbba6f287066ff5bbb1c3870a6ee62530e4843d271cce289449af27189ae30162933888eb98a3d02a3af628b38985518a1c8528a0cff63fc8d4d89fc3a6015627b24b8b9e360896d89dce1e3868ca589ccc460de626f0e5839a015626b311837d899d262898d2ce48d625f0e9816d286c9de286625b27d8ac9408cce630190223296257338897a2798b262af625325e8ac5893cfee40d624b3fb8f361b84ec338885593afcec23498ebd891ccde30c82f21f2841e890c33e88fd11a4b6910188ecfae23e62371f88c4a0df623315285520e78e260e0ce2a329436f0e08be20db4847207816615548432118ca2210622f0c383a2113622b35a8df5889c3aa11062231e9889a887c6b61d7621b1ad885e1d0574b049837155fc392110557355c974a5f087aa5dc5573566957e1e995715d2c7be1ec9749885dc667188ed6709414f0538156329621302884a1883c2aa1b7620b1198491) (ReplayFast.packedGroup 6 0x90ad1c244743a733a83a5238c8e20c68791909cb7e6c952d348792d15a3d0765a36423481899d078c1da0788055907d69641b96898d6ccde0bc8415482d2be482512b44aa35a249641b0c0845a04a8371905cce63aa902e40d8fae23c5c6b33a88ee71a641333a8eaa07a902e2fea3bd2e1cb662e1640f3d3a339902cf9e1f88fd1901cf963f450a7006925a42963ab0bc8335884cce6884523b25ea3a9487d27248e50f347c90f143ad10a43a50cf4b6921d0d0c47e433432f0d08bba0cb64038e7a31d8ffd10a4794ba32da8ba18a5cb6a8a552ab4ab92a98fecbe23008fd18fdcce63e590318fccb3227151774ab91758fbc9e632963eb0bca3398f9c2de0c28c3e0dd63e331f8c8221263df2d98f462e2635333aa3518f6caa608063d7046810601551ab0e291a98b7cb6a8b751ab1d787fe46a91c34b391c18f4cb6624f8b81469d2da4696357332a355490d2da4908bcd8f3cfa23ea8d4d8b6cb6a8b651ef47c91ed489d2ae48963cb03b833d887cf821eba21d889ccea23aa2258f1cb7232963c305380558efcb3a2b143332f183318eec0ee0cc63b73078b1633c512f47c912d8ecdf867eb87227c051af4af91ad8ebd266442d2be4424f9b3e68f9235363ab3aa8ab98d9c2f6231a3a58d8ccd20e28cf249792da0bc88ca8d8511b8d991198e9cc26334838a8e084158e8cfea3f98d4d8e7cb723f98f398e6c6428524bab2da8cc62ea63972da8ba92e8c94a2e8639306b8cce2cb89e6299638f7db9f3218d9f1d8e2c2fa8d1637b0c6a3798e1cb6a2e8526f49c926d1b5c2aa1b5638388f83358dfc2f28d1637b115957d8ddc97e301631f373a31d8dcce9a3a88d4d8dbcc4a0dd636b1ea875d8d9d2da497636344684158c6cc4a8c65bcb0c59bc90e9c3a6076843d48dc7be48d633b3068b668ce635f49ba35b49c91e948dcb6630682f20af833644091064b692ce44692361058c5a2e252d74b692d58d5c2de0ff6353238831a8896213239a2118d3c38a3f78cde0be86b623187fe47092ce44784158d2c2da0b480554b2d2ce4b2634733788a20e284158d0c6b61d0520748d92ce481633f1ad87fd8cecb8a0cda33748d92ce441632b0c083758c9cd9640b631f3e58ce636d8d4e3fa8e9a40b631b0c283758c5cb6a3d9a276353631349c91298bed11a4b691dd8b1cc3a3f462c33098cf1124c08212462bf30d8cca2e96297331894a2e9627b1f28c320cf4e830548e8136ccdb236b8c05885ce223ad62133fb9c6b3eb9031719cd3634f82b21b8511349c9111434cd824345c631578e75173c5ce2245c5f38581521748555128c4a244d50a336890a1716cd7639f5c3b3598e7570bc166329518f120918d709ce161535c170548549242c4822425c1338285fd458c4821b5514b02e8632119914a12d8cf6340848e6709bb5452c466452914e4b092c644c91621238cfa6ed5c070328c056f1c43211851d74a891d56edc14618c852d222d0062225b930578551670e2ee44c59bf1208f2e1b751ff49691fd59fcd6639c547b14991314adcd1a34d8e7d297ca362978ca54acc14205e529728c8ca54a3cd9a35351d325f805546dc4823498d3613280361b9518f00c80421328d2a1b95153356a209445cc36301448b1198489434cb9e3de50ab029a279016c4da01643af0ec83ae01550a303384c9016c4fa0164cff4b190d1016dc3a33f84f28a5805a70989225ad50934248019425c0ce1548d261324d0b189868d33fccfe445a31133fccfe05791528c44cff8c484f270984fa70e85be71189161719c6242a805a11d91b63b087ee4a58616716882670b90063b9888a47491d642590a2463928e1b08cfe3428e454a5c4fa70e85be71184f2709891601696b51b0c46a1d386c146dc4f2709805a719a2161878f1a5ae515f35f8e75454d1161709b9201684f27099bb60a382161869479445d0aa01684f270984768af967d433ce1615450b710e81f542ac4f2709847615790aa3458d7e718859e15b9b92705815215450ab15784f2709847642a9c46165a2f942ac55e13c9c2611d90aa718859e8be50b33898ca542ad0aa6e483da6fa496f24b8a5a25b50ab15784f2709847615a9c1638591b61544a5311da21128bca5228b8ca5426d2c2463500f42d911529dcc9a29b47f342a92b51f5c92e25b40db0368c05182cfba3d644c74a892b1128d2c6460405b131805a1fb847618284fa70e87d670b87f271a872612847f311da2c5128dbc602882aa1288d1a1b8460b8c787f270b84c601687ee11d860a71885e671187161c69bc671a890b0aaa2d5182c7f270b8a76705855e131805a1fb84f211d8e022429c461789b9205090b271a87266f182aa1b5860a14b9162426914e40350b329d9c1615787f270b890a71185e26e4814238084c601687ee13c84763cb86da182a31614b47f3131855e29d805a70587f271185e26e481421799c6213e9c3a13c84da7058e028a5852e457909645fa2c129dc5be711890a29d9c2d2e6d0b2)) (q (ReplayFast.packedGroup 6 0x982cb460a366070088135425c15e42540e719d823d006d27e0398019980cdf22d865ff3888551457ce1645765fb92b8a8d97dc7aa8ce65f30afa5ef1ea833597ac15215465e72ca8ac1978c93632965df32b8cf1976ceaa2ae65d724fa1d1974e2a693865cf365a3a1972cc0211365c723581c610765c38e8902d96fc38a96ec8ca10665b735fa5b3026a30196bcdca3788d4d96acd763828d4d969cfee21264db072a4da2a265a30728411967ccce329659b4809145965ceb23ab8d4d964cd7a259658f2638c05962cfde31c64eb93a8411961e2a61066583811a1ea1c8a1a595fcd6a88aa57b34a8f69257cd82257657727b8a7195ccf2a3da656f25e8ab995ac112959c3060dc65630448306943655f2d181ae29b655b3e48f39955d02e954cbde3008371953cc9e29b654b0278d8225a65470728419950c976709653f079805594eccce06ba392279a53725a8d7a29b653303384c994bd11a33c652b1f981260db65270c083a66f2a349948cf9640b651f1b28f39946cbda2ff8379945cdde35365132798ac9943cc4a1f98379942cd8a1f565072c28cf1940ce8640e64ff300837d93ed22649a64f70c0837d93be4ee2e264f32e1a4ef898926233c64eb2f18a85939cad670964e3231838a91d64df0c1a45d936cc6a104444323b8441935cb6a3298ba60fe809e28c920d934c09e25949a707ca2510ccc9aa2698b7e0cc64cf32f82be3d58b89932c31a3eb88ee1e464c73268a71930cdf2377896592fc0be04d64bb23aa4b73fb9031913c39e3fba44d92cd03240b88963a1841e2a2a4af48991258ddc0ca8dd63370afa3390cbe3360cb64ab27a8d4d483c14e06f4bcf2f3920e26964a727c8e9e2ae64a30ea844d927c08a04d52074818b81921c19e921649b44892224af64978f3902d924e2762ac89fd923c97a2af648b0bd87aa0cf648727b8a65920c9762a1647f35d8e750c4c31e0c4647b8a9841d913d02e2a58ca5908ccba24fa4222e16447068840990bc30e015641710f83aa23d641336089658efc9e62ae4f7b3a28a8d3dbcf7a3468f6d1a6e20a12886998edc9768d8c9de2a1631731a8a858c1c30e0ad62cb89d8eb988ccfae40c621b35b89655a4c0aa362a3014b1d2c65a45c272778a81705cc3a8e1a39637780a62595bb78cd8b855a2cd6e25752c737a92c65a2569702280922e9568f0c792db0318c054b3c9568e152c75a396950c4c31201552c33d8a3154afccd691152bb115a44d4abe41290552a711fa2314a8cc268d8523733792354a6c7a688652871cca42d48ecb3248e527b338a3bd49cccd28ed44933588491425c47e425525b16d9c15495c47e70951f311a9bb51b1c0468b2447311ca305106ccde10644af11a84ad1afc4721b1452f11c86bd12dc46a12d44b311a84b111bc46e14b453311b853114ac46e14a453711b8535250c92a250494724a8945123c4661234a873358a852e2cb662e24b832d98b81108ccde10844133378411107ccde107501f336901d2a4ccd62a44a8f3358a8d2a0ccd62a04a8b3358a89125c46612551cf47c91cd468d1f246850af49c90ad430d2ba4304d0f4b18d0d47dd2c647d51374b19135494d2c64a150ef4ab90ed491d2be491519b4af9199492d2ce49252174b39215465d2ce4654c734b68c7146fd2da46f51734b69171476d1da4a952034769201431d25a43151bb4a891b943ed2a243e50934b09091493d2c24a650e34b090e1343d27a3434c734948c71492d25631c4bcf4928bcd491d2462f350af4938bcd006d0ae00644bb11a84b991dc2fa105ccde10564733098cf33348cf191bc8261538d36152a46b01086e12e8cc363318ba1919c39211483021106327339a325906cc46906631b1f8a3191b5c4821b562bf2daa2bd428c47a4285b9311f9b913a0c47e3a05bcb33a9bc9894ccea894629f11fa29d8b5c4828b5628b11fa289893cce6893625b338a259892c4828924ec311f8ec1257c92e257496b24b89693cecb723ce484711f88450adcb760ad44cb11e84c9152c47e1524baf2da8bad2e9cb6a2e949ff24d89fd258c92e258496724b89652afcce22af498f24c898d156c47e156454f11f854d155c47e155455311f85512b0cce22b04abb3388ab92b1cce22b14acb3388ac940fcce640f502f339902d40dcce640d46e312086e11b9c4821b946df12086dd1b6c4821b6620f120a20d88dc30a88d444b33a844955fccea55f443f33a843d110ccea110444733a844540ccce640c503b33990398e7cfa28e75c5f11f9c5d8b3c47e8b3622f33aa22d918c45e068818e917c0568d282fe0dc645b0ae83f9915c1ae100444f33a844d914c3e20ef8ca5913ccea6f2818e09080560c3a251912ccce06b83f9911c41231a8a85910c0360ba62c33098cd20cfa3ae8b0641f2798a6d8e9c2f28e9637b33988ee8de63273eaa325903c2be9035693907969190fccca06882e60fe643b33283fe10082e60b5a437063805590ccce225e8c0590bc7261cda029) (ReplayFast.packedGroup 6 0x43180f1a02daa616b9ab5a01d9ae4199991a00ca7e53e5b4b6df8ce662c98ce41798bd6c2db0a6d267ff4f6a7fb4f5a7f741293b59fcd04e6675a0b0729a099fbc8d25ea67eb380846d9f9ccea57da7e623788ce58667e73398cea59088ca60367b7339a7e69ed99b241999999f9cce663398b241598c59efd0565cd55f79ef95f59e6c8de60354d3534904a5305b7f339a7e66dfa79a41f99956dfcce641e9b7d9f9d046413a7999f8d6de072947d9f7cdfe39255f73398cea57d96da22f95e157dcce633a88a222995f59f6d07e41397299f5d6e641296f56dfd07662d5b776df9b763ff9b696dfd0064009b7d9f4c21202c80f19f3d47a9e94f5b3578f223d65b0b246891e6c25b4b6d289226c467cb3398cea5b495e623496f59f1c0b69e567c3423906241e99a19efcce633a88ba22d889e58867bb02d84b99edcce6416a7b3422907266867af02f82099eacb0a2b78b0263967a702e864e9e567a336484b99e7c6369e5679b33998c262f904a62a679736484b59e4ce5e353678f0578ec19e2d25e977cc0e977678701c84892f2cce233a815e03382091d6c7161c7a0511d5c75a2f287559e0c066882677f38585ba6e4677b8b48e499ddce0a36a8ef62a98eb99dcc072882676f38186121a49c7211b676b18686922e584b59d9c1aa0fd676325d8ae22a1675f300902e40c8daa1e284c99d4e7527aea02e1c1a1719d6cd2a3d8a2299d0e7426368ae264667571c786f27fc67539d49eaa1c7a0199d4c6ee1bc9e559d3e74e1c786f2807674f80c870685d674b0ab87821b758d32c198d19d1cada2b998d5634caee2c498d19d0cad62be98e99cfce0a39c4ea73a989822ae673b33189e62ca8e622558a61897c1ee89749cb2728d6e02489699cdcbb22f18cf244684159ccccce06e84059cbcc3e04682e20dc672b0b78cca30f8ba68e58d8290f83fa912818e259812a93783719c9dd2e7fe85aa8516723153855a05486019c7c09235b89ca259671b0b78ba5286cafa28667179c5a04615d9d659c5c57e15c9cf59c4e0f274685a27f967039c4a702744857a73a6703161a7019c4dd6a812857683d670f9c3857e1689fe99c3dd1e15c9cf99c2c5868784427109815a07d615300e803e8f35fff7ffa152815859a80f615316285928725fff7ffa152169a13972ac07a020807272a64ef303a4ed9c1d0f249d661b303a6199c0c5aa7f751a3158856e15aa00e85d840a74f474748f91a21d166ff7fba06a15ba0099bedcfe81a859e80266f7388854d7f5dfd69bd857a15d9d459bde01e1619ce17f5e0d27f585aa74266f3865a0ce15ea0197a7de9e9bca0261c99e419bcc7221c79eb17a7e17e7a7873680366ef9bb9ce21589d259bbc57615a9ff19badd0a82b858e7f5653336aa5319b9ca8a9b8cc5233c66df0aea2959b6d03640e8faa8e841f307c81ee01566d702880aa2e966d33458eb99b3ccca8e166cb074841d9b1c8963a1a24d9a5cb2a9a566c332d8cb25e04c5f44992264488cde07289764918c5e2a166bf0e784019aecf2e9adcd763da66b31b68f363cc90319abcf6a3608ba59aac1b217b629730da2959a9c61a7cb66a341a9799911c0960278ba590eccca0b9a445078c30e078627f89ba439078c1e2112c30e11284460c5a27d9a7e3ce40e663b332957e0c383922f8831611183fa2e9814a0278055047c39a0e5811e0428055102c09a98e43f70fd8c82102669b05281fd9a5ceaa2798aba36f8dd62fea5c18b0cb168b052bb0a4829606892b99a4c39233383fd286c93e25d8cae286668f26181e62af668b34d8f719a1d11a91c634f21ba34d90ae42a1ff6437068a435966e59a25066832d282998c1c3a28c1430f0c3957d99fc58e16a9e9599ecaa62d6621f2778a8946ce21e46ca4e18cec2be8ce642f0c5a42d486ce8640b4a1b286921a482899d2f3ccd625d8bcd887c2fa88765f70afa5f599dc39627f8ca599cc39645851b38c491b197ee5fa108621f231a21d8ceccbe8ce666f74e8576831666b44e90d58d0c5ee8a78601487d21e8d057873d28f465e1665f997a66e99aa0b61689d0599bc562163858a744666b15c857674b665f9979ffa737857e7f4665f9979cda1659fdd999c562164858a83d666315c857a851665f15a856673a665b158858e7486443007a441995c0a2994cd868c0664f00880420ba63eb32ba3e956dcc2256d664b06e86018e0c2f28e0a359991c0a61f562c303ba2c156dcc1630c95b5990ccba2e2663f27389b63014d9b3678d9a301662b32b8b89569cc0e3068c1256955bb56e8c2665b66273618f717dee62a7de8702989663b35f85ea8c066370bd833598adfae98a9f8198cc93e2e154a73d394a598bcf2e88365f732fa5f598ac6fa7c566271cb9ef97dedf7a1c29f01988c5d20d0661f1d8864e407521f487919d8d0c86e8d05c738c291816e6dc726e6822a76662bf0e7a5a5254c9520b9a2bd986d11a97766172b5a61327781d292c65f70bd8f5697d660f36884c9))) (q (q (ReplayFast.packedGroup 6 0x3db9f995e2e9ca5e297a1474c9324746a0b1f187ba5d06a0733f90bda80c19a0c469ff8ab8239a7ecfae40b69f719a947d6e8dba24a969f33598df55a0e9f219c867e5a069f35c786625a869d731fa9d5a7bcc9e10169eb06a8e81a79c1aa49e8406079a279a3ecada074a8f9a78cec2a649c270e68ca531cc9de4338c722ef9c25a77cd223518f69a76c29a2a98285a75cca210169d33458e6615685f595ecd1295e497f0c4897da73e1b21caa039a72d78a3d3997d8accd128ac4d333488d3237d69c73478d2e37d69c324d89f68d269bf4288511a6ee8ea8d2688f34b893234e8936a2369b7052a9b302f81f59a0c12a9a0650b02aa509a6bcef640b69ab43a823da69c0a2a5569a305281f5a67c09e101699b0aa86e1a65e21260b43c30f08ca5a64c16a156497f25f9115a63e2ce329698b11d847e17b698727c8ca5a60c9be88663df305a3dda5fc0a20ba697b2f78be21e469773458d363da5bef7e49e320ca9beda5cc5b6a54696f0bca5a1a5ae74e7af9e5aa59c6ee7ab47871e1878230169633eb9039a57cf2ea49695b3468d3639c658b337a589a55cd7e8c0695305481bd94fc1de94f647b91e9101a53cccaa45e2dea45694b8a9a5c5925ceaa92569473328ca5a50cce225e9115a4fccca9abe6ae8b6693b362a5b1925d23a32689f2374a495a4dc8caa0469332be8b0a525692f3968d4da4acc9a40b641b949a419111cad662142a70e4957e111814a0a969273618f69a48cac22b2897a2d8691f3398fee6e8884d5e2cf463d29789a46cb622ae69178bd8bada44c11691854e32be94e1a32cc3ea32690f25f94f5a42c51a20069070b7a6fe5a58371a40c39e06a888e10057af22b88a25eb68ff27da37607d68fb3a2a21da3dc01e00881f5486cf7e48664af92b8a85903ccba903627b0b582e6015623f22882f2a04a23e89e68f336f8dd68e868ef801a6628305767a3b8f4a3d19765a3bd7763d398a1a3ac39a066840199dc9322db8c05069c0422dda675064c19206980559bfe71a30fa412a3264df2f8a4dd5d2cbde3009749990e6fe9908592158a109990e16615ea0c51d1c74699068e70bf82b5a38cc7e32883f9a37c39a27d816da36dcae722859272568d7120847a1e568d32fa8b721b8879553dc9d635b87d5481cc4604c8371267cb0e2c18ada53d410330a8cc224f8f46481899d03fc0fe0008101962c38a962672f9c6a8ca9cba411a33c30a04987da0df53274c9932a01541170c181160dc68cb0b7a2d99a2cd169a2648f2cda48d98ccfae3e886dd0c5ccba98c42a70c582a6015672b117a7298cecf568ce68b30578549949c456949649331ea4919f9cc1290867cb9f9a7c99d0d8d29d067472bba74593bccae93b475b1c98759998c56299855bb56d95b9971c2fa971655f333a55d9d7cce6a2c47fb36087f9035c0d69d7625f27da25d921ccce92144430c68441933cc1a933523b3399239124c466124525b11f9259a31c2be3098cae2e292328a9a35993ccc0e32ba4f16f2c4566f268c30e484520ff68bf3ea8fa28e8a37240d51172da91152a0cae225d8a81a2ecb6a332a8b7329a493058a4918cac4528ca40c703189b226340e703b80e5517c9de9d853c7517907e41b93c5517d3d6422945da2ccb6e24c8c4a3e58c05a2bd3ae41f94214ccc89e2269331a2ae1aa7538a1286868a7841a162159a1e1915ccce91568a3a28a8a61c6872e80c68a786aa1f21c8a049a28e1c281a871287c689f24b893633381ae2d18a65a26cc3a9b36897333a8959c6ccca9c6689724b893606b8a71a24de9e7b086ee797688f3ad8ac99c5cb4aa1e67139c5a711a22c4869c085a69c3483320c8ca5a21e72217c68830af9ec1a15cce62db8932951cfaea1553fb234a5454f8d3fa2b58afa4f853fb4fe8ae24f7671b30fa719a1fc392329687b24b893204a8c4627568772cea86da1cdd2a755856e743686f24d8932976684fa13a86b42390764f58d4da19cc3aa18ccca2e9685f30e8ba5a16cc4a2db89323e7a8570c28c05986e61a105684fa138d4da14c31a1e6684f4ed907a511684b789870a786603720186e1808e022a12a0361bea1ada12c6ee1baa04d808e02285e871286268474e8893e4eb684350193f624f9425a0fe73e39c8e0e40b47fb2e789691fdc7fa31b87f5945cdc6945682b057a5fd6b9e83ea0a9ae61629a85a0ac566a0a683f6c49a8e15c9ad56dadb6aa0f858a1699b21a0fda8e1669ab525bc09e35e896da0ec01e00882094d2d34a4d38d4da0dc1ca5c2680b073965d67de80a67d99d616999fd988c1529885a7369c9a7e1699a4da0cc48211f8851a0bcf3a353676b02ea769a0ac5626a95b6b6da9b121649aa5695da5669368270548549695da5a1589a55a08da4e69f85926965afb6be99de15e99fd6bec57616a9af9a07d9d66a185866ad681b0958201a05e81667999f616299d5a05e8166a385966a9681716385a26c468130e2a359286cc2a286680ba0285aa1689b69a03d142) (ReplayFast.packedGroup 6 0x2c798bda42cda63ae673b29c8a6a2798b5d9b9e1f283f856e853486b21a98099b8cb162c494c59b7c39e0f681ba3a0884d9b1c39ea9165e72798b2a29b4ea7279a5e5314cb6a33889e62ca8ea631463ef338a3ed256c95a2e95503074950128dca4e28d8ab99a5ccce32783ba29c64db9368bc62a3661733381ba39b86023628a71212c38a21265db2798b2695b65bb2798eb21d8650703b823d93ad1268a99226497a6e22a1640f3388ea61d863c7a52925d2a2d02e40c8e8622590f61068c5a31a8cf293e8a894f4caf232c8cf2497a2a643393d10b2d08a420906e0b298bd8d9ccb294142cb415908a41b82ca6334c539ceaa1d1d8cd4e8a0a3c51aecc5a33c42cb1aea2120b2908a41b8c223ed840e53384624f197c61d8987632c8b0a33c925e8a9a5c65bc47633fb8ce60e78cce1d8988e279aa7e2684763333a2125f182fa4f38fee339839e2bc81ca8d9925e1d88cf26288c522daa71a92c8ca6255ab118d9c1ca8a990ce107a6c693653d327781ca93a53cb433923b497a47143dd1268a99226497a6e5278c94e29849a32798b2a97646bb0b2908a41b8c2210394ce118980a0e286ba61d8b0a32c8cf2497a2a65bc884b071a5b91aec38a41b905642298ce3eda7b630886ba5f1830a3eb96f207188ca10691228a9920a49787626288b6a30fa71a0b7a296301893a61689722c589a2038aa411d8ccae97792722bc985a62389e648e46bb41b908a46c97750b2d056422908241b8fb6117a90a4f1959e9ed93ce62f98ce5f195821ee884a61d8cce06b8b460b2839e3fb86ba2da8ca627689e627a988e1d8a3ce398895629a476341b905642298ce3fb8c2292d88965bc81d2107a4b24488ae2442985a9b7a3a91aed06e42298a25dd97668fa42cb422906e42098be2d181ae5f18f8256787ba560905663393ca4f493ce3ed93c6308980a46ca4e2231a36644891260ae910a46b92260cf875e1d880e201886ba02da40e62882ca8a590f661690921aaa6960a3988e07089e29d8640f308906e422959e5f187ba560980a9389122442833e3e088c60e2908262f8cde2d9a61a491899637b9859212e90a41b845e560908a5f19056633908262f93ce3eda7b656793c6280a40eac3a6162f78fa2a4f83ce0f48fa22fe8b6a3fb8cca0e78ca6101a20e214884a38a816a40a89fea7992a5ac3ccb2602a4e28a9925eac3a471903e90a422906e5f1845e56787ba56098a29039775985cfee40b8eaa5bca6166236b1327aa3cda42c45e422908241b8c22ac4ab163eba21256798be60298765bc88caa04911e44891268a991c24429226497ab1ea4282ba8ea87c65dd690b60288ca06b8cce0e2a296616ab223f58c9a328a55e1018e6a216a90a4b16b2340b92ae3a1988e0748ae29b96b1f41ba212422980a5bc88ca0e298a25dd9766a3169efa7b8a65ac6c38aa316b17415908a41b98cd8fac2be8fa6b13415908a41b98ce32c845e422908241ba21256798be60296f24a8ab0f2be8ad6616988e4ab8c9a48e6afb2c4aaf9ac2caee61163c32fb83068f06b072608c05111cb061116b038e7a37193fcbde93f6a7704b869ea9d68bfa2f9031abfe89e4ef6afb2b89885abdc39ea0c6af315e9f39abbc0663568495064c1920a147fb02987f9abac5aa7da6ae73d392355b1c8ae5b16ae31448dd68c06adf4769159ab6cba6904a395031c0c6301653b2cba539446d11aa046ad70be88ae10757af22f97adab4c77640c6a772d0aa75ab3ce6a1a98601ab2cd7a35da385aabcae625d81d2aab6ac723c9031944ce869446ac323296f5887cad6074a21daafcd2639d6ab7049aab5aaee3ce3016ab71aa8299aaccc9e1006aaf2328e8a97e519b46691c5aaace32a1c8586167a0b13dec9763de6aa746f9101890c2f28908411701c0d27016aa302f8055aa7cb460a655830bc82fa560653794d8a65523d48e19b8672549548f52386865cc467b198867a5236a9b5c481ca52369ffa7f8419aa5c66e08f56c722d96c5aa4cb460a46a8f2798b2e29b53fb0e293f9aa2c14e27f6a8704b8299aa0c0ce07d65432b4a5418f7ccbe8f76a67252a719959c88ea99439b9ca8c3e0b7a71a0e6839625680568f5a565a9fcbe6329410f2528c36474810e2756a7b427a795a9dc1b20a66a732728a69a9bccc60b7a71a28c83f925fc95225fa279a9acccea99c1ba1006a6322d88ae5b36a5f224aa5b39a81ba29b658796191dda95cca689d89fd9fbca9e301555b1dc8c051edc7b61f087ca55663632b5a361236c8da9fb4c1724f8c1632e8b81a94e8e6015570b5c78eaa5c2699f9c6a6fe33282dea675787a8a97865e66a4f170a951a92d6960de6a472238405a90c30a1f68379a8bcc4611782de25481169c6892ea8b6a3f24fa1dda8ec7da7e66a371a9a6819d9c88e9d96a330c281321f6a271a8be26e9ca6a2b5e18f4e65c50d742790d5a89c9769f96a2338a89fda87e2823296a1b8748a127596a172fa902da84e12216da0d9a83cd123ae69cb)) (q (ReplayFast.packedGroup 6 0x661aa6664346d3627aa66615404f013845e25592be1b494ce278d08e54946d34af93060b289561b48cce0e78ce63fba5e25ec96e2279a3ee2da8b725ad908e553a2125f9944e5cc8cae965a5c6359a2a6497927297799062b389e15b8d2be4c182ca25586d23e58fee5ad8e865b893495ecd2be01382ca117930625586d23fb839e333a94a5ec988e8fb8b6a628a5de497a2a65bca5c65ede2125f157b33e58fee5ad8e865b856b73fba5214afd07e4af804e117895641d94c54afd07e32d93060b289561b48f96333839e3398fee9789076884a5225ef96ea4ee8e8697196e28a9988649789e63ab8eb249c87626148d662c989e11b4c6d241f9759255d306013845e0b292be37a8cce0e78fee5ad8ce6657952e63181ca2bc97b24bd925e97799828848b6aa32a71a25597ea3298f6a0be89da3e8a4b15ecc8b65cd52bf333839e4c18fee5ad8ce6978804e11782ca32d907e8848dea4af56e340c88960728af22a28bba2eca4b231aa5f94afd4ca62297c25bb8af20be88d68c592be497a5de62756b73aaaa094afc39e3338b7aa999dd64af98554c1d306630a40d560d982a999909503c97693a5307acf82ca5ec52f72bca31533bce6a2cf8a6d24ec39e223a731013c39e33382ca1038cee6448fee884958201395d64c184625678f9694881ae42395d255596e22d18ea23a695b2ac481d2276a4b22b88de656a404f0138c260bc99128848fee33b96b633382ca103846256281ae1b48f96948a4b6225940e5538cae0afa3aa8e091064428c6a89892662e1a47224e8ace8e48a664d289ea4bd8dc23ae554f65f908e628540f64482ca33b804e1b48fee9488ce60e78cce2da8ca689d89e68c98eb94d2d956423988d4bdd2f6423a6c94bdd7325ed99051b4d75a42399a5013d9128848fee33b96b60b2840e118958a01392f63e5a522379a4b62258e9a3aa8ea22d181ae30982f2333839e3fb8ce697886d2201954e32b82be8faa3aa3cf91024418f3a8a9a2621078b8624e8a6a398a3724d281d2503554f5c6994655398f30748a891b4ceaa2d181ae3098cce0e78fee339a5e2103a83210182ba993a4428eaa38208291064428c5a898926691c954e8fa8b863cf893a29a8e623bea3720a3a39e02286d20ba554f63c8ae265152f75628c260bc98c651699825cdaa625b882be553995d013d6b633b9912884958a103846230982f2333839e3fb8ce60b28b6a0138ca6a9889da2798dea30982f25cd995e074841e448912644292260cda7620ae92f5644ccee644a40facc906642399ad66ce84e51559130b28cee5eccdea55e56e3a278b460e78cce903558f6169066644558b1ef87aa5f1557b631906666c554f074a47a0cd52f78a5990933bd07641f8cee5658cee630a2123fb907e0e78cce0b2840e118957a4bd959a55381ae2d182fa3e5a5223a88eaa3a6ab1256389da074a4b22b88dee5624cef630a21233b907e41d96b65b8989a97d97bd5b8c2f2630a2123fb8cee41f96b60e78cce0b2840e11881ae2d1ab5e3e5a5223a88eaa3a68de68848fee5b889da94d802aac456e30bc97b21eaa33a61f96e261297b7074ab615ecd7b6ac297b2ad8cae292c6b5f62795728ce6b3f41f82caad74cef41f9076acfab625658ce6333839e2da8fee32989e6276a2120b2840e118957a566958e55382fa3e581d20138cee92c6b63acf904a41f95a14afcaf20728c1e49c8976497a4ea43392bdacfcb6a41f839e33382ca0bc8c266308ce63fb8ca627a89e6ac7804e5d68323948810f3658eb9013cce6333839e2da8fee32989ee978a2122de82ca2d1804e0f482e60b5a832015810e37aab61013cce62da8fee32989e69788b7a103a296ad88f969488c3a3a8ab3e00e804e0c8a58dad8ddd65f096ee61588d60748ae225da4ea10758c3412907e41d82ca630ab5f37aab25ad6cd863dd6b571679ce9a5fc2aaa5f6b5335c8a51ad3c8061e66b4b35d8f75ad1c93624b8a71775d3c26278c526225c87721822a7756a432dd8b721b756b75adaa42423ab4341f97a1acfd2c22ea6b133398fee9788a6e2998d7a1d86a435ad82ca41f8dea5e9655f074aa41903e392279ab129038d7a95756b75ad976e41d9775aced59e41d95959b2eb165bc575b631907662e56b75de82ca3fb977255796b694882f2309a6ca3a18eaa5d881d243d8ae23799759acdd8ca41798b9acceb3263390766306b33417904a62f577b5de904a5dd6b2f412959dacae4fa2a16b27632ab2341298c5ac7c40e11863c78f1a5ddac5caee0748e8a43d841d9b2cf963fba52292d8eaa225a6ca5d86b0b5b281d25ed6afbac2aafa6146b0b2c4ab092eacc3a2ea6b133fd8e9ea826b0f00f804a24c81f62af6317433a2a6072841e1068bc68c56a7f0bc841da82cce22798b2aa9fa3bd374ea0a55787ae55e4dbb3748db9a91c09aa936a4322d841da87c1aa9b157ab23297a9a79cf3ea32976536ecdba35365e32dba5e19b8e26e32954b79b894b62c79851a52d4ce) (ReplayFast.packedGroup 6 0x7c1863a7bc4b2329f8b21414c7061c39f15081d0629408206420905262d64173808531880d3c6863d3b6511907250f6027809a18e5c890725b9618f41f906e5bb60275cd972642296f17dbe7ce1255f1f90588fd76cdf1e7dba6a676c5f1f809862a1939f1d809dd9a1879d917accede3ba8ee688042c73ff82c5040c9760405e43790a18e7a8872e1be9eb1790de42809a0521c3a011809c6fe1cca025790de4279287027975ea38639ea21c29ed5863c7361ca870686367039c0a70e16b858273667633b5a7dd9cbced29f7407f01f807a0209ec501fde4a01fa0419c9cd5e1cd807a125644f1d3a44d45bd15a45ba70712d800e11b444f328844d98dc7b298d66e3074a6cb0be841d970ceaa8f3a5c18f2cc2e8f2662b32c8b0a91c64af02fa6993d7c392113432f0cb83153c8c1d222d841a9cda4ad1fccc3ea8b845e0e6a72d0b1c2a22df8f220b187f23d765fb1d9916196ec2a20b06537011802a06f651f360a4d1941cc422d864db35a8fbe3da59ab00d804207f506393699aa418908e66759ab663906666a4207081a50341690864229995936eb3662b64d70578559924e70608e647b23a83aa92da24e300a82a113644f149909a9ee8d061af64433cb86d98ced7a641f97718c5c1aeaa4595b33389e62caaa590e6c45e0e642a70f382a5251cd6244d91f62518495643d95a64362b7a2da5c985fce261555ec37b0a026863871285f5ec37b0a0521bba1b17b0c6ea1bea0397adc36e0df82da2fb8bf60c1a6e163acaf263a5e5333a83929785e471efa33973ccaba2b0898607d5cab3128fd1662cf76a178f6904fc13e05f406f72a806e722807e73c406f01b80767945963791870e80e595b6569962162858e75a59636569d36168a725656c5a616a859274b590f643995a73785ae9c9595b166ab55643e00673e85968124db336ca58d1edc7b655c58c3389854d624cb6a62458a790ca942624cb723dd40e72c680e561fcb16941585f2c2a52e971584b3eb903d60fe2123eb855a389902d608cbfe10f581b318842143dcaf24bd90f6605d25e1ae580f3fb902d251c2be25157f7009802220485be1558d361b856df2098ec15b5c5c6a55541f45886da00d8d2a13253fb08394b66138b1a62a53ab7ad9ec21cb9e454e6ce2a154505f3c0902d2eec2ca55e8deaacc49575bc90765ba47935ef90765f146d30c28f9e1e44413600907660240c71b480c62bc8b162c7841241f934a37998ed236c7a624944136118de662140c71b480c6104907e37a93491e4c7e2a35441310480c66308792497a5de23647938a9884a5b7441301380c6606804e031907e5fd40c71b487923e598c207280c6104838a228841a8c5940e43d925e3a1a5de41f908e40b8956a99a8ae5078dd9255cdea641441303181ca630804e255a316497a5de1ae907e5038411255c0c601388b641f96d5104d812a99981d031c1ca1b487923e598c2417838a031a316106925e50390f69778e8640b84124eb93aa3769849104ccce9c6aa664b3892e616939a41da3a236d9851031d05e0e281ca1b487923e598c201388962318956977903a3a190f61048bba33c8cb662880c65f1505f630804e255a5de5feaa66602990e5fc49571b487923e589564974ddb3768dc28e848db61faa66623990e61147931e486d223690664238dea65648db624905e37a98851e4c1ca63086d2013879297788da4fe86ba503958ea9997af5eb906641f99895ebd8a241298a5563d58e412907e61753fb23488a223198a603197c9236c79297781ca63086d201388da5eb86ba50393fa379aa66acc906660857af031982222f97f9236e5de072804e23686ba50393faa9998225fe904e60753fb605904a56346bb107841a2ee86b91e4d25e8a9a3161e4884a4fe88a25bd4793497a31622586d26308c4a01388da0c28f9e1f8879203195f73f4958335a970d031c7e23e788960c2879a3128b6a9c682de0de84c257d80c5236d7ae236980d43dd12643d92262ec8a8d255c1ca8a990ce8c5889640e8e8693646d30b286d22bc89551b4c2ca1b48957622907e65746d360f838a63082ca07289568c5841a497940e97786d241f9581255d83e25598c20b288a26318cb6658a5de49c86d1658c8a223197c23eb8896072925e8a990ce8ad8bc69408a8d60fc04e0b2980641f9839255d8c201382ca60f99622bc8955658c2ca622906665849570b2a44e910925e977940e25590661b4583f60f9066601557bac9907e55e6443072838a4fea442106644f8a993fa8c5a44322898c98adc38a104a3468ad52cf3d98c3a4b36423327a491903cc0e98a63eb3e9a51d0c5cc120c54117311811557dd5f69f251b738aa991463c77e209918e46d85590cccc2e0cc627f332a4d5775cae69085987338a44d317caea317595790ea27d63acb1e2c598e9644d0765cd590f32d9271503cc1e2c581ca50358c3083ab1d5ecc9ea38b570f3cb8f755b8cce696e530707281c65c352bf2bc92f69e24957)))) (q (q (q (ReplayFast.packedGroup 6 0x4238dea5ab52974b1907a41f8dea5a850cb32c8cf1418d3ca950481b3598ef239d45373828efa91f42cf5ba971e41f9731018c55e38c82ce6f4856e16190ca4a5abb66929a4e7ee9ef672d9f367c283f20f283e67868892018880e201920e7be826606b86f26f3836e0ca95623909575018ce320b3abb67ee855e22487ee6f4858672d929615b9ef67cd90ca7c283e678683ca0fc9a4e6928e025de881a483820e099824a6f39d8e41880b20ca8062051853645990c203c577b0b3abb67c18e327ee855e2249bd21619cb64a59f360f99e1a0f29efa21586f29f3890e5de97697bbca42a60556f0ca806203e52974329bd2161856e0b3855e55b9eed483c09e4a5920d55bc4ee7d8a93a72f50cb6f4858615b82ce15790ca7bb84ee55b9cbd7bbc5067bd50cb9139bd215b82ceaed9ef67cd9f4e43284e27bb50cb786832a1619cb615b9ef601a8d5602dabe67c3899a432a6a5af9cf1609dabbb15786ad7d3c2ceaed9bd21619cb60f99f4daeddbd21618e32af9aaef157956d913dbd215ba44e13f84f26f5644f0b39bd215b9ef61429bcd8bacc3e8e15f4f6f4856e16082ce38c9fba13c9f597cfc55e5a45e1f0a8a44d6f4c2ce7bc84f215782ce7bc8e32aeeabb655bc09a8ba42cf15e85927cc82ce1429bd1270c9c255aeba604d42cf15e85aa72e8e32abc956a0b39e1d55ac59215e85067cc42cf1219f361c7aaee45090c644f90fa0ae80e20db832a01e956eafb857a16a9cba38c85927cc807a1c7832aabb913e43e91427d382ce7cf90c6264abea2909f421389f1a02d956a2c580f1afac57a16a9cba886c09e88642cf2df82cd55bdf360ca871e0ae80e20dbaaee45090c647f807a15e85aa72e85927cc8d5a38c84e27c680b603e80f2afcabea9a99f423c5956e38e9575afcc9929478a427d08b1655a6bef03e80120b06beb7cf9f097cddefe15e9f35432d20243280f9af9c4f2aed5fbb7bc9f121609f017d3df4e15e9fc57cfdfba15e9f3dabcebe6169aaf1af9df4615c9fa5787c3e67876be334d8d762248f76332839e8cb6bdfaf79ef21689f39af7c57e15d9f01af6cd363dd6bd7361855e30ea302332a6d5af4c39eaf3c55e2246bcba5d8e7dad4c55ead46bc7af19cba1589cb5af1c58e15a9ef1af0c56a7ce6bbf732856672e4b8f294a6523dd998a2e3a6d5aeeebba16785867cc6bbb7d1856a7da6bb772f9cd215b9cb9aecc1269a46baf6f2a435aeae3fe2496b7b228838aade6ba79bf8961ae8ccca0fe401b03a8019927e49e04d80860fe6b9f90b8c05ae6c2de30f83799a4cc4a9a46b938ceab925da6b9725d8aea2a36b938ce979a41c907a5e58dea5e466931f9837d8cee33a9a4907e41d8dea5db64033e5a4019a4e33a5dd908e37a97a18dbc392333a6920fe81ba224633b8ce906e5dd908a5e9521b11483021f9a36d334ccd2939921a4916b8f3e5a4b5ae2cf9692e652f2128b0a94b6b87249a2fa8df6b8303ba3ca248823dadfc2ba8e96b7b1ef97e70afa3815efd7be5f957d738789fd5efd7be41f97d590ccc4290c6a538d2aa51063cc4a06381a293781068f5a34aaddc2fe8db64df937837dadcc1ae333839294983f9adbc39aa8ba6fd959ccce9596b6b333aab229c67070ea8fee23a884d003c016003874e1af8d0612e62bb3648e0618da70547cc5268bba2ba34091f1ad9c4528946b632bea5dd57dcf9e1f88c4a57d666b17b92c55d6d75a41b908262f56639d793d9269c306269418799a8185582d662582560357f893e5806b5f0dc85020dd6b572dc86e1acfc3921106b370c0843daccc6765bc65670e7a565ac9c1aa17d6abf5989605582eabe5826b1f3db9f71598eb1e59e8f565986b1f3d28f4e59956c772f82126f5560f34d86e5577d6c6ac7960e22795ddac7c89a22a95e1ac2c74e6066abf3d19601951cce695152db0c192d95b1c8a25b16a67aa28ca5529d4a67bd6a631619fd165ecd12aaf54a77cc857672f54a352894a648857675d998c66278f565dc578b5e299a65e78f5665e56cb5b495e623196c9a42cc0689da909a96c30a0c088f18f0c2fe8f054a73d194a5a82ceaa94869cf0e788366e8699388498c29bd902d48ae5423078cb248a6663a64a666998a0b5a64dffa812856e7f7681b41097254eacd96382a84d4a1d3aa4a1a9cd803c72e80367731c09ec185ae16a1bd8722804616b80a870a85a61b31d6928686c64fb10ca819606c0669ee947a882569f0e788226e8550f35685aa9dc55071878e952f3cc322f354bf3908e365a742a702582a5488d22252f522b93e8cf1488d50641f950d44bccde488922a491912e606694b22a89268bea6e1a0ccb7296565cb0bd87ba0cd503f972903d91dc7a644aa475a0ace6235367df5a5aad99f3cfee22467cb1a39186427a7a59e2cf9640e5e2f9e29e2e7eb87267e1678b9e29e2a1c69e359e2c7161cc9f99411eb3262a98b641198b19c3cd6e25a66a7281899a250650300582c1718cd667184b233b48b21418dd8e) (ReplayFast.packedGroup 6 0x4f9533b3a18de6950a21e4ce538341993f54cad3864e08c1e95090ce4fb51ef31c81fa4e99a0a4e591ee50996623a193a67ca8f9692d889643d93297cacd3a34b8ec5509d6625ad87414c4d3124ef907e514539731c8742ae2942607e9395509c1fa509907e4df5a0b68292e57a7e71a1185e5341f92e5682d07e4bc51ef07291ed50fd43e63c59634fc904a4fd58f307e96634df907e4e55457331a85d50fd36a1d0534f4cd907e4d3532b4ca907e4c55427ae287431d093d641293d9506df467ca86321819dae0929f694dacfee33989362db839e967531334e8d423528d2e347a86947bc1ce4c44a87311a5450cdcad22778976497927643391ee9508a8618a892507ec1fa31c81fa0cd908a8634c734f1943d188c1d296f444f0e2aaad0cdd3b607e93c508fc8ee71a831a11341fb1fb93a600b8d3a012803e0cd81fa31c820e4da941a2bc92fa4f58cb691c927643c933615681fe07392a24c5942608f865e5158df223b813618854574be94264db92fa91c92664428c269229359509c0ee37c939d506c3364ed533f63c933d502d30a03b93f14dad3a60cd81fa31c936a9fd83364f5536b4c3944a4da94622bc87ee34e8d4232d8ffa91c925e498a2a6898a4ce5098cca794932e0e2a96d4f9d41a37993e54a6c9762b8a4e9335e03a7a786f61c2996131cd40a0cd8d3a3508d4a34b8d1e4b993da4a683364ed93a232c93a6515939e2b881fa4be8cd64f58fde59893160e2a472497a2a631ca35a3a188969e25663515a37a37a83364db87ee0148d421b993d64e893a64ed939e2b88d3a34793be39c8b4e38da1961ad9359515c33634e8d423528d2e3478de6492540b0cda7f94fbd25e4324cc333094454f4d04a4c252134a5a88a9c04bbb7b08b82803a1692e0dec21c6a169240c3c624041fb07e8b820cd93a64ed92e62ee931648493d52eed3b62bc892e0e282fa231a61a9c693ad07ecb8231283364e98b6e24c804a00f93b64b9936e951a85a99d931607e8bba6824b830cd8b824e953331c79f752e0d3d634e8d423528d2e3478b824e8929ba13aafd492e84e4ef52130c0904a5984b8327793b62b5892e34e8d423528d2e347a71a4eb904aa1396624ef83029c593164e78cc22d9893e304a58a48492322858ffe2e043370cda49237a94353d7d04e5124bbf9ec94490cdcbbe41f932a0cd907e228838a419908e4928f5e98682ee9d78dea515524b4e98ace2b88af249293eea1e92ed3d7c92e9c694210cdd07e0cd93092efd07e0cd87424c288670c0a75d1d0d07e41994610cdc866419907e518886641f8c263508d4a3478d3a34b8bbea1394524928f5e4dd82f61ec8742a2ba5de499910a0cd82be4d947434dd87b224b8c3a4d9a89a502885e1ad8f3e0ae87422e9e07a98d48674e98bbe24b93d251194163f7886630ea89a332a6763cf8ba64d893324dc82ba1ef86b64a693420bd919246991be433875e1d587fe1fd8bc218c8c6a18d8a914f4d4462ef904e5128f5e4dca5f64d8524b4e98ae237993f12efd3d241f93224f4907a41f93a650d8bbe37993ea2ba8ad24baa89e4ff4bbf4f4907a41f93a650da37e44990ee4899122442911e0e28fde0c9804a00f8bbe4ffa89e07e92ea11881ca85b9daa2cf93e92efccd62778cc24928bbe2a181d24d053d34caa37e8a9925e0e288a234e8d423528d2e347a84e0c993a6012803e511945230990ca500a89e07e92f207293d1432cad643253d3511820e2bc93d24bd846250093f22cf9da9a24d0669ecd04e511616f0bc81caae04a6324b89362984f5f23b804a00f831a8de81fe3d754131ad889a85b540b24ba8614e9d3a6502907e504603b7a7a8921bc870680e5fbbabc9fb999dcf9e33a831a99d64933508d4a3478d3a34ba84d8b4cdfe3568e468b4a781743ce166e4599f7399d0e15e9d55633e49233c58b762d957a66758b79ec98ce41b98b5a4bce66a4b681b8cb9c399efcd865c366e310ca9b1983ce7a3828e763448d7a8e48eb997bccce1005b870bda5ed5cec2166e1572b74a9ce61589d0d49fd27e5caa81a5c8527f49f904a9ef527f5ce906e5cf446b11a8d9249f65cf9d39ebd968e60e1446587115a4558dac2f61ada36995bcc3a8b652470c0ab65317cc5e4918c62968644f1ef82be8ea63bb30ba3b9108c8eea5840e70bc81c603984218e0e6d6994635f1e9a9498abddd2605c4320804db30368db10e0c382215540f0529cf1196c79612986594bdc1ca50392f660562430bca2c181ed1964415f6303b9c35039e2ae0395f4f8b48491617ccb26175f37187a0797c2ce9a38b521f3d582be93387aa4875f07aeaa3c96f4c8d69b84a633338a612d0cb4229b577b3e5a78a97390315ace072774863282d56af0e2a3810cbc2be0cb4c533318c512cccb3295b56ab96189255a9c38a8905563306ab7946ac6b646a4bcf2ba80ee2f353cb03ba9aa8f252974b1929655893c955dc9268d7a5dd558d07e41c96a54f2d6aa42296b14a5d2c64a596aa)) (q (ReplayFast.packedGroup 6 0x5f550f879a0fa7139d6e050950242f91fa264899a964a1d9540d1368c2a78233e853148bd14e455913643184922a8a1e67139d6e87691fa264a5912a8e30a2a89c027038e0614a4aa344d84928c280669e0848a33e8d5e2a8853214a81427404aa383fa0ee42aa0da1c79e7514ac63614a42c747e822e2bf80f21ef94c501bc15a09584f2141850a1ab855e138a4fa10c85ba16d806e0b18aa246d8ab2209922e8269c4a86aa1ee861806636486ee1d3848a51ea7b948bcd5a5be950e5409132283852648b56fb7409b8e75b9d4e7508d92ac25503356807254391324509146149909a4368b9a48ba72e713a09e86ba18a808822e003817d48be1e6825a1a6711a182364874e9ee4aa30578a6e73c8d969e396de8858aa22399b326d89b666d199f26b186ee1d38a0e5d142c701b8432095815e07d80ca02b86ae16d950216e815a141850a157a4fa2a682c62c9922e29c42c7a6082c611854a388e88f10b1c3262d889920b1806603e90be44d8cff124915287542c77109c4a6e38a124e1406f10c825605781f60328506142a4fa31e806e73c846233383d689c8b6101bcc7610c825605781f603280d202b86ae16d950216e815a13c850a157a4fa338a3da36596de885902a301846233383d60c98c4a311aba637da22a01b8d527a8a20a44f914243e90c60b18cfe6f0a5ba70a4cff03e80f22c58b022c699290b1e1ea8789eca86082c68744aa33388ab220ca78d056c432095a4fa33886ae13c84e27f2850a6fe8aa24f7815a07d80ca007a04602d9aa214184620c994a233f9cea16d85de06e83ce0ee9fde812a272ae9972a8109716281899a81386365be572b3389cf23658ca689d90263ad4cff157822e01780f242f8cfe05e818a0508a0e7f785ba81254a3118ab9a8119bfa31e83de0f59cf273aa56289c8d9608ba22a528a051056daa2157804604e814a057815a0589fde17f8d6611ba04e3828d963ada3a23298cce9cf4aa36fe84e27f284328f68f1681386ae1578aa207d813a0579fde11bce0618d846d2a8cf16141a4fa2a68aa210c9aa2032972a37c89ce118a2720f583b640882055cac0ca0078f1614186ae10ca3da8139bfa1389fca48b97297c6cf9e3e588fd5cac55e2d88cce06ea73a73aa77e7f78e0618d814211be7c68c3846d48be70eae6846120cc83620c51fb017822e03d4b23682899a47e922e2c85503008801e8bf54a775ba04e16aa1ed4a3cfa64a35483520866e1a1971d520d48219c95114d3d72a4d39ff615a9fd94d3c58e15da0b14d1ebc6529534317686ad452ddfe83ca096452a0454cdc3aa96952efaa681c65404f474d39341305cf4630552e34b893be4cd86764b952e34b8934619b92ed4b8c6721a192e15b2d5de5b2494701e8945509ccca50953f725d93f54e1c0824e15f0b017a7d1784cc329725dd7057a6e1770cfea7c252f72ba92f576ccfaea645a0b355a6a53d6c70a3d650f707290f54f9cb764f9414715b8145457c5c64574cc332c8cc1206ce0a20649a711489a566cc242a6d590f3c9a4d94f7c9364f758f3a2381f95c5cc8e90856e305aaa214e6c16a4e652cf33192cd598e86e07e5553a1d81f94b1c66e19992c5517ceae5b8543f388a9e14aec4564ae542730fa9054fdcc1277553ef0eca91d4f9cbeea3453e306caacd4f7eb0e07e526b327aa6d43bc1aa11583f5439d0e643ba2a649a86b94f1cff28fa460364386014e9de6a15d9c95180c6024a54d0b2448d094e5c32a03e5387358a59a124414718381469fa42b320582b28b5535f5cc96ba5c5955297d97bd4d4c5921679cb5256ccc6256533f345abd94cede3e7229e5a16792954cccad653e532b7ef8a127ed531f7279cb21bd9c994c6cd5a9e053134c4a0aa18a9dc14c4c61e1869e114bfc7064cc52431c187361c7a10e910a1352e5cd922e5522b460868d2e5c68e2e584b147bd1ee7cb86127c651ef18786067d24c737c99f5a1879fa9106c1d222d841907ecc7207e8fb68634f5f300a4b93b1cf820bd924131cc1fa3ed93c507ecf5e3b18c7207e93a64e391ee512922a23993424c893720be81d24ed8fee3e5936a4ff89de9579126489a8fa50da4b22b48de64fa522b3b181fa4e38c7247bab8e51251ef3b193b63b1a7b1418c0627da4f5f4188ec607e938e31c9446ae28f5d418d3b63b1cc724e98d3a34b943e47b90624bf931263c931aae28ec648a84568d4522b34b803e1328456ae28cb22b58de64fd8c1e4d48d3a012922a33c925e433945e07086421939db27c686a6154531b63cab8a34e8d423528d2e34799b14c4d0161d052ff07e93864ceab8a50150634c481fa31c943e5098de64f881fa4e98e864ca90624c7922a4c6506337990624f78c1e4f893a64bf933b41993a14bfd4063e58fee4cf506337993e24e98e86379933a24b8cb29c68ccaa1782ba4bf939e41892f94bfccb24e5925e49990ce442a54293992fe4d78bb21efa3a94e5e47241f93094cececa4ce90ce49790ca9778c1e) (ReplayFast.packedGroup 6 0x3ada216704442709584328f693de93e8ab201b83b60f583ce13c85061ab8ce223c88fa528a78e14c902617fa8d63298d66a0c406f0958506142843201b8bd22fb837a118413b2da960251995fe2c09b7901bc13a01b820504ec256141850a10c846294684f21aba4fa3778df2958842607da732052815e0588b6217fa73e2ae406f10c825611884f2141850a1ab806e378a272300aa5a032893a07d814a057a83e17f406f09585061428432118a51a13c86ae93e865e22581c201b839e24e8fee2d8813a214851605785b607d84060328c7a32aa57e0de8aba7908c0a3a1817a11bd75e5e090725df417b056a93233c925e45c86565b096be41a96b9056d7929a8979504ec06e3fb82561ab893a0e7a4fa338882604e8d96a2d83de702413b09586ae24e8b6210ca8f61188fee34ca9c6141850a946a4fa3388aba31ea6c68f0837a2f7980d01bc256141850a10c8462946a4fa04e806e31e8ccea46406f04e8432095a8f6528a4fa01b815a05e42c79ce8b6105ec6ae9cc8b62a4a9cf104ec2561aba4fa3388d969e3902670281ba0ee83dea2d40af4a1875a1c4871a797406f00c8046012814a8b8401702b82c693e825610c813a005940e14a401701b80ae10c80161fb88fa0b1a4fa3388d96409817a329406f11b80ae01b825613c86ae0f78cce17fa73e14a417b095850610c80161fb88f223e853202b806e13c850a1ab84260ee83b603485fe05ea9f289c846114cc30a118413b02b80161fb82561aba4fa33884328f6852a05281ba07d80ca04e446f02b843200587ee23c82c601b825613c86ae93e8ce23478d2235985fe05281b606e83ba0f7972a0c4813902bc43200587ee23c850613893e5005c06e095850a1ab855e138801602b9ac66b8846e66e40af0058e8602b852b01b825613c86ae17f8d660b18506142a4fa3388432056852a14c8aba18283d68cc460b35984622d8967ea56a2b2311837a34f8d3aa96a74a8a14533338a3320f5a51a118452b0b1806e09584f21ab85fe0568d6693e8ce210c8cce397a7328fb818624c898203481f601187628e888f9061e5da1ab8ce2118835e0d18c063669f1a702415b10c8ca20e78aa102bc0163a182c601b815a09584f2141850a1ab855e138a4fa338843205281f673c801e00e803e02b80ca06e83ba0f78ca67bb83ce01f813a20b8fee3fc8ff623fa51696ba57e1d287967a8928e1228d5244c913e149a2ee43e81869e89c01061c18681b8e0648b4187364981904ec8f223e8fae98f8b61005c2c609586ae93e843206188fa04e814a06e83ba0f781f603480ca005972a40889ce2d8401709586ae04e85de1429b6600599b904ec18610c88f21d288fa01b815a09584f2141850a1ab855e138a4fa17f8d6614a8ab6365813a66e817a37d8a86118417b1188c4a951413b8f6813a744a0f208b94ae52a907a52c413b019a3da1d2813a33e8d029e0981a450a09674090da08b92b104ec0668f68fae1d2860a33d8d62357813a5408532453916a9ee90da8259d0208b817904ee3da4f78d96338813a05081f667c9d6275c803a03289ae6ffa22a3d8a595182e3da4f78fae1d2a78244c913e8bb84c614c813a05081f67409d4e00e80ca606a5961e58d063cb9d721c8860a5d5907a5d4452b83e9c4e8279d6e0509502453a7ba33d8d029e099c214c4187142818666e9c4e09584328f693de0b1806e13c86ae93e8ce20e7852a17f814a0f7972914ac39e3658d663828eb63fbaaf63298d4e333a959061c2c601b815a09584f214186ae157a4fa338806614a85fe359839e3728e023338e5e0618eb64da8feeabd945d380c2561ab806e14a84f217f843293e855e05682c601984620c984e2380899239ca0fa8279d6e05080b654090be03e4e73359a73d380c6ae157850613c85fe1188d661428b629cf839e33881862ae83d69464dcb3598ce23658d9e37281862ae8a462d8418783e9b6e75b8142329a32e20ba02239c848a280818514ac2c609586ae93e843205285de0f780166d9a1ee8f683ba5ca40170f3815a01982561ab855e454913e43e91328bb843205283de0b1806e141a4fa0ee852a005a4166b8a0fa8f6972914ac066380a3da5ca9b4614a9a41380c06686b9ed214ac71e0ca82c10b1c06e056825613c850614286ae15784e293e843232689e62a689f62ac81f600780ae0b18e3235685fe0f38aa21fb852a83e9c4e86b9ed238080669e0871e0ca913244fa2ee43ea50214c452b37f950e7009c0e14a8636a9e9165543cdfe35680669e0913244f914245185268bb90fa4318b9a48ba2ba836a0f279da72e0ca93962c080f148bc06681ba07e79885321c7832a94042c713c850614286ae0b187ee2a8c8f2a7e88f90b1c55e0b185de83da09a712a1ee11bce0618d852a8c3a7c50b1c55e17f922e5438aa242f82c6700a79e70342c70b19d0274486369f142c70b1a0f247e8992266a59283b42c70198e06050853211b916645aa09681f913a436822e9e182c6))) (q (q (ReplayFast.packedGroup 6 0x879af26b48f061ab855e177888a6bd44734158d5104fcb6e2dda435004c00e67687520249aee02091424319132426852614b84a61e8848604f9ae200499b602da7ba12b8d926bf84b2684861a6b485d63c086ae083827611c44b366d9aee12c86be6b485d63c086ad1afc65e14444b3083824e11cc0f62669af1004c50a6b4847212c84ae341801202e86be6849ada120916511cc61a68499b210c9a5104fda5200399da1d4913e46e9132149891a1f383ce68d90e60ca99b64599a1202e84ae186850a6b4400f14b875244c852642691420249aee020813e119800e21681723258b6a2dd8c76101840202283560ba42a30228b6e2da8b7631d93560ba96860d58112a6e400f6b89a5224a83d268d896212987a22fa8bee1e59ada1d3800e0a8847242987ee02e9a1210c88f1258cb722dda03504fc7520249aee020914243190da14b84a61e899b602d922e41580f668d9a520f499b62669af248b80821218b6a6b885a214482820059222684893e04f409345090c6436852e2da916a676807202491726b885a24ac99b602d922e03d89922588a0206252b32da89c945cd16a6768b6a45c852e02d922e415928f68d92870f49a5148bc21248b409314b809202999b668d80b60ca90567c2922f08a9a1269480166b4516b45090c62da809e272a70e66d899201980b64e58d5345a9a3528fc09e7bb475348b8d5235798926c0452f12987a22da8bea2fb879a6ba87521b0852e45391364a18d623569aee6bd896e676a786157858e6b48f0e5ef8e7a2068a3e6bf8eda6bc528714b914e44d8bea1e88bee129879a1b0922f125807a01c9a36676916b0f39a5114bcbea1e88bee129879a1b09aea1d48b6a14b909a44c916a12e8cf612580820199aee45cc9ca66d516b2da800202d849666d8d622729aed1b0c6eea909ad914bc52e6ba87522fa87a22fb84a61e68d0645a9ada1af86c200484ae227974145acbea1e88bee129879aa90452f6ba87522fa87a22fb84a61e68b722dd84b212e801214b86de6b6452f6ba87522fa87a22fb84a61e68c9214b88ce22790325f251670218b6e2dd814aaa8488b2468889439c7a22fa8bee120847aa359ada6b0874e4d55057019871e0caa80e1254b230888a062c8502b364a7a6ab78e953eac56675a4a53157856e2949c9139cce723ea9d061609d2d3eac5ae161a0b539cdd36830857e8514e03aaaa87215aa0e1372eaaa84b4d3334c858e167856a7fa4d333489cfa1589d1d348c56e1649cd9340c58e1679ab133ccd766244bbb2c58b1e6364b332daa9452a1c03e01281f5109cfb662d84264158a852accc128f44aaf59b907e59e49af10989ad2a1d04262c49af632ab2262b483761398560b296251d8d90a41f98f91d6c75a2c38b06537475b5358b1e635460b2fe902a2ae423b05d8239176cfaa3e8a92d14ccce22f98aae329442762d9066416904e666404754b904e54c401710c80163c0825693e8f0e3c58426011452b0b2908a41b963d08ecb0a439823911bd92e64c907261a44272799cf205283473338a6d011c34601140af4a180ae1d69e4a1c89ed50d7d85a24f98a10d1e8f63388b6a118a6fea328c462cc990ea3f418714aa16a7b0406f61c986a41b9875011d3de37a8dbe3758f6e01b88f223ea9fa326a8f20119cf101bd3de06181f673c803a27c806d061c04605781628a08e2e01be5c235393c623f401709586ae005888e01b417b2c38afe525415b056979e5e9907a5dc413b00d804207d406f09586ae00585d6176850614284e210ca8f693e806e04e415b056977641a976d056d08641c97a104ec8fa23c8ce211883be0f483e2946aa5aa8cab9a4f9a70e3298a72409a91901bc43223e88f293e8c9a2aca9f9005c25613c85061ab84e293e843201b83ce04e801623c88fa05685fe05e8c9aa7e417b35994a223e88f233884620ed83d60d783464f9a856a358ca6366a3a1056c15e60f401701b83b60f5801609585061ab84e210ca4fa338817a23f818611f815e20d882614f81f697880ca1e58bea4a38ca62a68159061c43205e88fe04e806e0ed83d60f3825613c85061ab84e293e8ce217f8d6610984620d1846e329a33220b81862fe879511bcbea2f9a8d62ae846e2d88df2081446f2dc8b6e397a516081442710c88fe0ed825693e8ce23238c9a2ab88521e1835e118417b04e806e0f3825613c86ae93e842617f817a27989f259f417b3fb83b60f58ce205e442710c825605781f603280d21ab853e2098feeabda4fa338806e0f583b6978813a00584263238a9a118835eaae815b27984f21418dde35b8d6a3789e9e14a846e056a93214ca1be246975914cd78a423976514ae7722ee44273388fee05ecca62fa980d04ec06e0ed83d60f3801609584f214186ae93e8ce2197843222581c23a1a3da2ac8d964f7842614a90263ab8ca6abdab121d88dde3598d6e35a8de217f851605796de04e8b822ee86fa6a6413b2da846e056813a9b082ca05e8c0e5e3452b) (ReplayFast.packedGroup 6 0x15b821e183814671c8691426d5ba56d8c0e30695c5415dfa63ff9fad3dcc0aea6681853d6dc523ff9c49363cfe63faa3729a74d5f39a81b229b4d538d397bd341ce3662a4cf741b989d2f4c6b65ee491730e891526bc93207e95522a18eaa2b2496f41d97fd258cd6a8fe491735b8d6a8e1488b6518eaa65f48873088c0e660484f2fe90391f3c6a64a546d333986d2a1685bd1d4e3d60dc470341e96691bacc3e9ab46e741c97d91b0c632190a09d17bc5ee1afe65e4a5468b307990917dc5f29989295179d08e5ef45bf3f98fea945452f2ddab55131cc4a90244af18a8691122cffe391447316f929502ecb722dba5a901ccc92a8540131799295003c00e6a084fe0039a82004847100ad2024378189004d9b60039a8200a87a202e9a3601c99da136801102ecb6a2dd8bee2f480a20ba83d20df40136b080b601780126b4822a1e8802a0ca80f242e80ba6b686f278740bb2dc8b762fa8bee1b8ab4e1b740730039a8235c802a02685e28c0402b6b880126b4800e6a08c963248b722da8b762fb8bd200a884e21486de1d2877e1d99ac26b7891612299da12b82ba13180a20ba99b60df845e08a852e488871a01c94c26bba4ee26680b9131cc962da8b7631d808e0ba835610044af6b88b762dc8c92325802a21486de213876617d848b0039a8213f800e6a0809a0049ad26b789162da8b7666d848a0ba9a360ca8716557448b2fb8bd20de83ce0df402b2dc8b761b8802a0039a822fa8bee12282a3136879500acb722dd86e26b69ae20039a822da802a676809a0a886ea1bf87026b79a3612b9b010a8cb722dd86e26b6802a676800e6a084726b8800e6a0840a6bd84da6b0874e401974d00acb722dd86e26b69ae20039a8200a99b613584f66b09ade1d386ea00481726b49ae21658c9631d82a2101402b2dc8b761b89ada6b8800e6a0802a6b084c6134852d17dcc76101452f0049ad208a80e205c9ae20039a823258c766b789161018b6a2dd8bee2f480a20ba837e1179491131c00e6a086ea1349add00adae22dc8b761b89ada00a874e1229add12bc2ea1f9a625122c00e13e9a8100ac00e6a0802a11cc4fa6b740bb0049ad208a805e02d800e6a0847603d90ba42f852647d84ba1098d8e33d9afe25084ae11c4073004800e6a084762dc8b6e2daa50a43f969296b8e5e17e402b0049ad224586ea5d0401300384f26a0400f004800e1439add004c01202e9ad1004d9b6019800e6b7807244c8526004848a6bf401366d84c66bc8236019807245090c62da8d9600484ae11e802a6b080b603d8992266a70e6bb401366d84c66bc806601c914247f865e00484862da8be62f49af617d9a0a6bb8d6e027896a06e94f5131d9b6019807244d918244f84c61b9899214b8efe1d49a12087868a1af9ac11a2c012157861a1a286921b08d960039adea7c84ae3ed8fc6120907a6c08f5a6b647531b9852e3bf89922a987522d746e766d806601c9142431865e004848612c9a121b999da17d822a03d80b66b0a77614b46e766d806601c914243184b2684824e1b9852e3bfa67914bd9b614b9afd1b9c01215786e51d4c25a69446e72808a424e19aed1b0cee66bd46bf00384e66b7452f019807244c85260039ade122c4261399ac1109c61e9f14073004855e0039ade8828d5e01c9b0104fcd9612b40bb00385066b7409310989ad004c00e6b7850600440732dc8b6a35a8fc63dc40136b4929616399da02e9ae21629295003c4860039ac211e80120249ae214b9ad2245858a368807244f913646e918204f868a1229a1218a9afe1b084af2dc8b6e1af448b6b89ad224590a21d284ea1f399b60ca9a3669483ce99a413f6949ad204f9a120339ae2245848904fc21e04f448b36884ca13a874a66d87ce08a832a12b99d901cc52e6b480926b8858a004848a12380723569af51b0c5f24a540732da808201c9aee25b99d91afce0a3598d4d177cefa3828eb914bc00e1389ac112cc0b208780f512bc3ce68d44732849af5024c00e6b0809204fc4ea66d40ff17d9295024d28668d80120039ac211e87a22dc8b6e2da8bee2f480e20ca837a55980926c0a7262df91426bb90c636884e235b9ad204f8d4e11c99da08a858e03f954a2648e5e5a244736b484866bd859217d954904fcb6a027a70e7bb89926bc823603f409302499da02ec3da694409333c9af60039ac2121817216a929613885f5004c7121c7928e6b8400f1e884a614b800e1c486ee1b093e66b888066b6400f14b8b6a1d49142431800e3588d5a3579aee6bd9b0225b89ca67699b601c80b648b80f603c89920ca87fa68d400f14b800e004801669440131d480121d39ada14b8b721d28b761b988066b887ee44f91d6024400f1d4852e004874e6b68b721d28b761b988066b887ee44f91d600380936b489161628885003c50a1d480926bb80826849f6e6bf80ba14b80121d39ada2dc874a2dd86e62019ae21fb848200399da44f91d61298be62fb99b6037813e11c8222)) (q (ReplayFast.packedGroup 6 0x1e88b81411dcde41143ab3fb83a94cac4564ca494328489416e6c2527755a0b01a9a095c5cc865c551ab3a88e9a3aa81fa353425f097a3d9231c8c646a57e730697e5063c45e063569f223969d4eacd664ea4ec7186a7c930ccc323b14b8f3618b8d5cecd76af2560b3ed96095b1c452adc553b6e696c608797391f2c7c21f295397cbc1caa7f46eb3cb86e97caca7e19390297a0d2267a0512f44b9e81596cfa2ab155ef4c195ee07396595aac1c65aa5f1b8c187517c2cb468b9529b30792993a7ce9e14f99b53eccce23ecab057bbd07e64f5ed727ca5c1176ceaa2ce980e1768f197a0c9de7a047530c0845a0e98751772d1a646f87561fd86321469dca7b0c69e4a5586724c89366195ea32528a69064c69e0645d0722ba4750c7c31e12f879554dd07e4199535547dd065475e9f07e8b3a2ae4d5f2d18d5d7a0cad2920597725e89d552fd4be4a557af5eb997579dd9aa88b49e341f89e15ebd04e5eb997165dd7ae65d5e63798908e41f9939798d92a41e9931797d54e65a907a65c4abf2af81f95e6d07a5e65ac36b09825787e32e39d560739a9295550d6061ef954175cc6624185d3716a9cc9747c6a24a55d074139519650d07e54d59372c099315fbd7ee413906664c57ef64d907e65057e341397e1576d5da41390665f757e341995c9576d7ee41f97e1573d5da41f95cd22cc8b22365ceb0c181060df494f29a8a6e253a4a9738cb166415cdf9f0a80641f904e6655cdb3d599993c8c9de2b58f2171cceaa8fc5c2b4239999704ce6e9e45c0b0ae95016ffc9762b4a7e56ded07e5454f7b2b98f796d1cfae23ba8516ccd07a6665b03774a39a82d5aff23aa24d215e4ba23a8c0292843ab23a83aa2155af700d82fe9635aef6bb9f855d5c5f25d55af334c80fd6bbc9227d65aeb41f93012a2cae22a2529b074929a10649af24d89ad6b8d07e5515adf9c885f5690cd2a69046d31b4a5216b6e3a29485ad341e95196b0d07a60b5a931d586061fd5a838c98c923665a4334d8eb91c0da421c055d3423907e5745a5341e95c9690d08e41f96751c0c70259c5a37423907e60d5a135ef99db423907a5f759c333d98953a2ce8a073ab9566dc9f238b599f0c1837d651ce3e4a554bf52f8e3e65f59273e58d66a0f5923a488b59363cd8ea2f5913630a521636c22a7d558cb23b8d8e71a4f7b0748f7962dce56a0a58672b281f933dd86641f8cf5619d98242298a1553d54e41f907662658230e288ca90aa93536ccdb26194f5f3d7a225480cfee0ea8cea23aa4ba480a24d36cd92241f99251e3d6e220c478b1e2878e36c4ac32b097a9568d5a2acb9591606d7ae62557f77a2a1361c3a10d2b0ceaa1158ac1488d222838999e15da0315eacdea02457a737a87e92b0c1ea2ce8ac249e8c9e60857a332088515e7c736847578f7389ff2167a01d068c1a204a8c46918aa2ea43578b9bba6e9589ce02589578309c9f015dfe0fa18a9dc53eac9363ea575f7c09f3a1589f592aec93224d8aba07e57574a5974f998974e5d585661669fe95d5e0061609fd15d3e66299985a6a3b4e7339c92955d1d7465d39d2a1669d555d3c5ae165a12d5d1e122753859e86a4ab332e8ab15becd963c64fab24c96fa07e4e7339c97465d3856a3ea574f5d1a0f61659d1d5d1c59a167856e74455bb56e9e3d5d0c61a81b572b1c99f155becb3a2af56ef13a87955b2c0627e4535301896c24d49f695b0c0627d153531589f114a3d28e4d49f121639cd14a3def6aba9cbd34ccd324a356bf152a8b2059843d5aec56a7a19e9a1bd9e895a1c59e82b566f59b9e72839870e832566f59b9e821bca0d559bc7261bd9e6d589de7e79a859e72456138319d22167a109580c56e75f4e03380856a1619e95380dc9615b9cad155c5565fda301372ce0237255ff8e0a3854a3d28e57f85aaa9855ff737857a74155df73f856a7fb55bb52b856e79655b7a59a5cd559dab61679a8d557e17e329554b552955e7a28706843555f1c786ee7a1554b7fda75678f55331bd9a91155cd16346a46a155550f361a5b1540c93e2bea4f153dc57a7a554af79f9e6a1649e3952ac65e08d821e72154971458655519c1ee89654138ec94121cb871a7bf54137e687127c5540f7c39f8e1bb9f7d4f9c11a0db53c732690262b253973318c3a8e151cf473923d4d5ccc695d53371b6a4423cc9ca94cac39290f52b33fb88554a3cd32801a0c215d9d354a1c7a650443b3154939a15383b232948472028846a63522f57796ca48b88c2235961948bd7aa5845223667858616a9fd9480cbea8ad51fb23a9335250cd5601d894105fc17ea8191f93afcce63388ebd47dc24a9a650df25590de5b951d711f96dea0b508342096e65c790865c851730189cd27d185767c4516b331a3ed439cc3a30150b703290b5420d0825ba908a5cb50834209911437d71e41e972542fd0be421906a5bc50bf5bb907a5cd49d731089d542ed32a7334957255907e4239731429e10675e85768184147) (ReplayFast.packedGroup 6 0x4a59b6a0119ffa84fa1468528ece37f8616774a7a6193902a453915629e90c607e96e2358a2ea019a9522d580962649e8e25180f9358c15236f8dd603c9b0e1299f59185c5f6093a952185a826a3d89136bf9045185c24ea548deaa09a8f66bf8091129c3de0ee8ca503cc47e8a0a17d011cede4a580e2129851228f90c20118dea37c8fc603c9e0287ba04a875a1f20198d627db87368ad40f3164861629e97822d540474a580b61298046780931287ba04a875821e9e9806635891561499f6e431917e03c86960c989121fa9ffe7e987660f3a1861c19ecd011d296164a04e76e8dfe3648426187821e4568526476917e3a48696405905a7c0827201150c317d815209390c229e8b5237b8b59430d29617d861687b84ae37e8551185c59281384a337f84ad01dc0b628f85f615780767fe9b126c3a14a0198cfe44c85269e9a796774864a84ea07a7d6407715790c23b9855e430861601d9e06813861a88b80661288cfd01dc426453852644d917e4c6807676e50c387ba04a109806651e8cfd185c55e185a0428138d5637f8d92109861e453915a1499252476917e3b5ce46194ce92413868d185c55e17d806633f913244d852646084266dc9b6e185a1ce81e9fa9185c912185868d125ced64a5918e6da865228f85f613990968b9806b3b78496810a04e76ea02a01a90c1125d296125a2b1425c152425518f89c9fc9425e25a4254ed715786526a9918e81ca09a8278ed688e518f28f85f6139918e7fea04a8138ed6792518f28f901a84f9dd2851a14a3b39a1a02c8a3e84fa2162648b61406cede0198cfe44f90fa40696f6779a2264639de21bb9da66b283ce7615acb0caa5b96a9c65217d9aca6a99aa27fea04a8139fca3b584e680a89225ba862680fa07a7c05acb157865228f85f60198cfe44d91828bca0728269ac66b2a09e3b5a1958bcc5f68bbc152428a25b60f90453b7cee63b7a1ed194c6528bb9fca28fa04201aa04e7fe8eca17da25a1399dba80a90c302c821e18a892243086958bbc6524a5a2724a59b6a3b28a3e17d84e6896a2b2125a2e58bac2727d662e76c381528aedf5a0f792a5125c0664a5821e164a1aa87ba1d6248862a3588696461913a125871e8addece0f39fa58acddd21649e0189ce072164a099896cdea054a18e425623b81c9fca826a09e76f931a128807588bc21e1a4622777e9dd27819df612484a2342448b851a14a8538dfe12262171249142431806612ca22e03e6197342a08e7c9a07b09398162a683de0ee883217c46531578eca03885f636f8dee37a8dd6194a0727f2a09a82785124c6a2d244d8ffe460a0a201d8d0a76fa08e7c9824e11f8432a3d83de882846281ea689194cdd637a8dee36f855e3b28a3e139a1961949e4b7fea042813a02a76e821e01a807602c90c346190c203c832a79283ce7c046531578eca4068652686c20e09c9da68899f595bdc21e889501b019a1d6868a13e77e8d5a2489019194d6f617d8e2614f8d3a157849244d918245090c635880663b2847e68680b21948aa288580f2889a22f848832a7d683ce7a3622712491364608d6201980761a6a21f248a1ad885ccea17d853e0879b0e7d6842a0f785f1194c0663b28d8e1945a1b17d8e2638a853e1579a1a7749e067808d0a8b48ffe77d9e0a7698aa29a2842a2cc56f724385f5406c21e1a6490f11fa209194c65201d821e87389121a64653848a14a84e901a194890e5bd620b2d48092880a5c1865cdea17d8152428a18f60f8091862ce22541c5b697a54e31648d5a9cb861e4a0928a149913a9e5800245454d726fa2f54e1ca064e153335358bbb2c28bb9250d33253b44af109aade541407708784ad00ac0761678a1200a8941535d4d62c194e1535d4ee2c494d5550cf6e47547cb1f2954185bcc1a91360af2a9a291651d86a625893e61358e7389a4d55a8e7466398afe645569b2bf94e951ad46a9f881c607494b951ad46a58b81ce5794bd32f497fd068cb4a068a68158ad62a38d963d17cc5f2a2190b346d90b156ed5ba664994664c4d07341986956ee0ae5a88e365a654f7346a2f13fece263fe54af56e94ae15894f585ac06278c60ef0189fa5835c58e7c05d377e99d367c060c3753a02a16aa1a982bce3a3909929787eaca78760ab30f96928e0a2e981ecc3e0d68deeab6605373e870a751603b80e8e3a38f987580ed8be390986d3e9d85224f986d1bacc3e1baa395238c6a606caa911b2cfa61b288e1196c6b219660375db8f5662660237ea86367ce600f41ca9960246007707a142266a13d7facbfa49e5fdf12792955c2c1c607297095aac66e5aa5fdb41c96717f4c1fa07a8faa63c5fb770782127744e0738180b6364863612dc4b6ab78e917ebc55e158856a7c0a5b67325f8742190726645f4b88480917d1c6a606caa9d175c5d64a5441b10681d27a0de824495f0b198a949777c1ce7775dd732ca52d541cd92541560b582aabd065c1967c24b2301a8b21348c59e3484b83))))) (q (ReplayFast.packedGroup 6 0x8269e0236482269da406b0a9a71e37f806a01ea0927ca9df90a9cd5a0a9a09636487d2124a71e87440971808f1a3b78242025a1ee87981d60a7e71e87641d7281938653b8b1664a409718085f60908f1a3b784ea9c78095020c0825c14097025a1d612491364608d0a8729b9a7e9409701a807a824a1d2187808101ecd5a1248a06125a095002d4c661b8b0a62a40030198ede0119c467129c4e0029bae18a822629f8692461917e44e90e2454800200181d5002c0463b780667119c4a713800a700860201e85f5020d4862c2971d01ecf1a8bb400b3568dfe1198d9218794e21f48a06454848e7108002002807a9e59bc245390aa4948d0e7148f423914067180806617d8152020855e6da80966a880f5025db6a157860217d81521649b6603d408318084b2019406b01a92824a2852644e8492454a092000861e9e540673b780461808066813809671380827818a3e13aa1da82784921869136460868e248850e86b408318080460199c4e09a81fe011806671380be180826a17d81520218096813847e28f89d2876a4be36f8dea375850e02084920c9a6fe44f90fa2438d3a015a34a0a79ed29a2a1b20b040670118602019827209a9be1019c04617d860201980b34a5a952021807f6fe859271240673b78046157807e6fe806676e84ea7f28ec6248850e80a406701f9aa23b785f602c80661949fc902cc04601f9bfa8128dfe1578ede17d809e2749fca1438d92187a02a2d4892229e868e3a591da462407f1578ede011860202c807d0a9c61e18a9dbd01fca3e0a984e601f9e0287585f39e9947a124407f1878d9228f8d5a1f48492454807e0f39f9d139dc028249dbe124862a44d91821a38922143a07d0a9ca3e13a9c426eb849218a9136460868e24884e670d40b33b7804602c9c4a0a984ea194a0990a9c046712855e3b7860217d809e28fa09a875850e187849286a9136248922902cc04602c85f63b7847e180869a019855e0a983ea17c8b61194c61e0b345f33568a3e274807e7008cfe125cd9218787d10a9c5f63b7847e180869a01981523568dfe06d855e28f8652124913245191364938b9a4608e461259c0207fc9d22d8406718081522f2aa8203381fe2a680660a98c7e411983e40b8dae13242a70e4847e17c83fe20c92e20a9469b45999b902ccede011860217d809e1a680b11f4cdfe44c914644d924e2e691823b5469b28f8d5a37f855e33283ea01f8cfe44c914644d924e2e691823918ffe125a0a21a5cdea3db40b31808a3e06d85f6054847e02c8653710a092a6c89d202f861e92f8f468d2a8c102ccd5a37f855e124913245191364938b9a4608e4634280b2125cd92187865102cc60206d85f6054847e700a08ea6c89d202f9b9a0e4a4be0ff8dea880a349027c60205490a237aa18d011c04602784962809ffa851a14a8508ed237f80b21579b0e6c485f603ec0fa18044b306e9295125c4b26a885f6180804606e84964a544b3180804606e92961649b6617d84976da80fb05480f733392a5027c6020118a4a0278a027fea1468528dfe3b380b21579b0e6c480f502ccd5a9de9319027c04602780b21808a4a6a880fa4a540b31808a4a02c40fb6da80f717d860205492a502cd2966da85f618081521649b664a9409f992804501acd5a9d840671298912639404717d8602054804601a809e4a59b6a0199b0e8ae4067180804601a809e4a580b63c68ede025842645590c602ca1e2812823601980f6264899a886a1d502cc426149917e45691da1878d924a5859237fa0463a482364059cde1a5409f02d8f1a18085f6145855e027a1427fea1468528ed2019931a37f8d5a8b48d9244c91424518ffe49391fe4318b9a8539a0a9cba13e88690aa2649e8e03d956e2c28adea848e8e3f19042663409f02d8ede027a1ee879a04e08d80664c6914247f90c668280f68768992886409f109861e453852644d917e1a48236811931a878406b18080463c680e217d806a8509ffa6c4a146852a07236880b21579096774809e2c8a13d03cca0684f40b3019a14a8508ed2054931a8b4913e4508ffe46e91fe431a14e682a13e88690aa2649e8e03c9dd202c822203d40f342884e61d2983e8489cde542871e1f4406b18080463c685f603e9296463909636892966da80e218085f602784e601a409f2ae815235b809e88687d603ca9522718b6a0a596e212940fb3b78602011855e03ea23a12ca1ee81384e612544b3157860206a84e612c461708d821e77f44b33b786020118f1a17d84b24068496886a1e278089c608da80112cddba811822218a9485125cede18085f6019901a356931a886914226490c612c9de677f892208d869903ec55e3b7860201180fa87ba1e6813a09e3568236019869a139a21d03ec6020118f1a17d855e3b78aba11f81aa8bb9fca826a0960198d5a8b482363ff869a53ba0a241390722818d6a54a95223efa0929348dda40b409787b859281340773638091011c49602d8a3e17d8076) (ReplayFast.packedGroup 5 0x2a713e84da35c8dee36f8dea0a9421f087822a72042a70a9849a4a5974624883250a9c4760a9432702092c680942a73c6aae20a985f90b0d76651a9e090a9e20a88080922d48e2614f8e2a363902e2a8a0262fe8aca10c8c7101ec07a13f800101ec07a0008d720a7c1aa96c426b86ba1aa81f9de68698dfe7ca41ff5d698a902cd8b263198a2616988e286987501ec07a000809aa9380b20118ede13e806624896ea026aa4e02c804637aa025075d526544906e548414708d9fa103ec14662f40b313e814a02c40c33719ad902cc09aa9381be15780b23b7892270da1ae86aa07e8368e0637f861e364842645b904e12b85262e68e4645f8e4e35586922b7a1a2a60a1a502cc09a35caa4e3b7847603094c65248f1a37b8dbe37a94ca53380b23d290423d6a0a287d8e0683f40c302681be157aa4e03e8ede5db8d7202698be0308df2930985205181d656580ee7039c4e70d9c0218187aa2e541d79bf8f764118f2a9484147a26989a80d8fa687740c33b798be35c98ba030950a643a57240b40fb02681be35c855e3c68dee36f8dea28f809a11d80b203098c65dd985a03e959e1f19f6103ed85a61da6fea79aa3e62840c33b78f5a41583ce0f7a9165d9a0a287d8426187a32102ce976882409f025952e4229519025d0726de408353394ca41b94c101fe7d65bc407b136800101ac39e8a1406770d9de686a814683640475df86121839e05000c5f6180815201180026c49b0e707806615780f6180808617da9520989f59019c0020119c1e18092960198f1a85081ba851a14a3b38dfe7fe860201a9dd27ca84ea81c406b3b38242075a71e84f406718080460009c1e851a14a3b38dfe7fe806a0199dd228f84ea84f85f281c406b3568a022908e4a7d3a13d019c0460009c1e02f860209a8086851a14a3b39ffa35689c284f84924518b9a12281fe00080467078602021826a02f85f6270a13e24a9ffa8518d5a8528dfe02789d235aa07292f8dea11aa6fe3c7400317d8002019807a6a8806901ec06617d80021649b6601adb6a15780f9019c60212c800301185f6180800215780b201f82627c085927e940030198f1a3b7804618085f64a580028129bfa06a80868138dfe811806a76e822629f9f2a53b94fa7f28a0627180c255aa04101ae046020862680f9b9a7c040030198f1a3b78602000809601aa1ee8799e0601e82627ea407b08994ee281829d01ac06600080963b784ea01aa1e2)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,8390123632805948),(2,8458287431328320),(3,55399466),(4,31859231276),(5,25682068111),(6,141381939357200257403511378953),(10,3840053633884173),(17,4294053208595128879),(19,14112633700895),(22,14315832778760),(24,22859012653),(25,571502491924792533385769009),(26,2125489690049352651938),(27,33339512896),(28,66968787),(29,8742316324519074),(30,2199421133374501451825),(31,66617390),(32,33323778064),(36,130296),(37,17061790384656),(39,33323778576),(43,8597930790430773),(44,2291222579650294218764),(46,8636626986706594),(48,8989158036047010),(49,7262089777528337),(53,34291142295),(54,4439367835572841607),(57,1043558275920834343441),(60,1811173826094121121840),(61,7825389253645962),(62,603199532881182032213868604),(63,8315629300946988),(64,2256062974621686345),(67,32275027150),(69,13834129844359),(71,13353362465417),(78,21245010063),(79,32140273314),(81,3753620555107148297),(83,8811378329066123),(86,65134644),(94,7046785210292788),(95,196205547506252051950865412),(97,8597930794108981),(99,4492423663213421197),(100,917737665011197660434566),(101,8495681051632267),(104,1139975517999087875076753),(105,4511848055745124499),(117,17074680291344),(120,3501489495608205956),(124,3735817413582200452),(126,105667),(127,33348968512),(128,27690344591),(129,66711792),(135,3391712729411887625),(142,896056380995795689998),(143,34273574542),(151,16452052925583),(154,576565090481096659992344632),(167,30644970125),(168,8668024526162582),(169,153047098634938354288559004874801),(172,32932980379),(173,12252775786643),(176,600781423023139709246799932),(177,2217868441844509122700),(178,21640823327),(179,62971950),(195,25543392915),(196,6838365632402564),(197,23376050819604),(199,16929735402631),(200,8989228235085006),(203,1533938094008709640),(204,3030314182094467904008),(205,1667725404525515783565359),(208,31854777994),(209,16245767640204),(215,7472847441398336),(219,12665898739848),(224,1182763120097559780877466),(230,7508384828437137),(233,11016496292491),(234,17548612031647),(235,6838640511356036),(236,4511848055746156715),(240,4511425704497851021),(253,25274951820),(258,62212749),(260,16517664374842),(261,19662099985430),(262,1425851704158207514),(263,19662099983374),(264,34288004767),(265,20218437193225),(271,11016497343630),(272,17548070436506),(273,8458418553920064),(274,3501489495608204420),(275,2038411621419466262),(283,33339523148),(284,25412061740),(296,2021525599268654601),(297,8811376984801933),(300,53811756),(301,1164166402040032415238),(302,20217230544390),(305,33484271257),(306,30917873286),(330,21650535009),(331,55407795),(332,8811239142405263),(333,16868412056236),(338,25009673866),(339,31455795371),(340,31452124810),(341,6662652217611941),(342,31455794826),(367,17557220590754),(371,31859242155),(373,25413622316),(374,1206430021611775388370065),(375,16455824940209),(377,16517127504438),(379,12942928595084),(381,8316454741559356),(384,16243075664012),(386,8989016565060799),(389,3753619318156567049),(392,19664389037599),(406,374453553973451205657451585038),(414,9912264712749),(418,8739484847882841),(421,64348884),(430,6351137682297994766),(431,6626779710703756),(432,4294052922707957263),(433,16654183782027),(434,16723979890335),(436,17556949266073),(437,25012299413),(438,32529542323),(439,32528492178),(440,32529540754),(441,8738248025211446),(442,8740871198290580),(448,32253706782),(464,66684513),(465,548607702689322720577556),(468,1995748864086720455825),(469,10911423485731878),(470,7191375158485576),(472,17069305270337),(476,32130567823),(481,4006810751191576243),(482,2051487105161052909223),(483,2051559162755627710123),(484,16517127503926),(493,17066897736249),(498,8736602373517854),(499,32392946220),(501,15696548432516),(508,7507624616864913),(509,11052161512006698),(510,32935873173),(518,62773932),(524,4006951489216804523),(525,8739489823887424),(528,13081982624938),(529,1182753896725523060840619),(530,19661701529105),(531,34288012990),(533,34274623118),(537,17556937981593),(538,6552823029590573),(545,17070916944473),(546,4602095270048606286),(556,5769080413123013168),(561,577218151754089788358166),(566,5766898775895075376),(568,8493544427823758),(576,8811376984816277),(578,32932193941),(581,33480358101),(590,27563743892),(592,2217327442460668109328),(595,586236700529506369428604044),(596,55939717),(597,62964270),(598,14872049166469),(599,16864779538629),(600,33480339607),(601,15695473642116),(602,15696547383940),(603,12798629543994),(607,1163753587530411975191178),(611,15833181032070),(615,14175569224269),(616,17555867409094),(617,27824829063),(619,34288797342),(625,16383207117454),(626,55675529),(629,8775229331048584),(632,16512027230736),(639,16108059989642),(646,2183160955518882316),(651,4511953607518947994),(653,8390194910039181),(660,1078270508649607589013516),(663,4511953607518925965),(664,31730014915),(666,16245767637132),(669,8847524773337740),(672,11759152459977801),(673,26213949583),(674,1206513731101948584934926),(675,11759150178274318),(676,11759150042745870),(680,17211863168158),(683,17063668122142),(684,23380213668425),(686,62496963),(687,14320815146638),(688,32400817809),(689,16383207115918),(690,16383071587470),(716,17209721459866),(720,4259152724754768524),(736,8597929985077813),(737,11969020535539732),(738,11970670340647444),(739,16868810250405),(744,32805067465),(745,10878027027984916),(746,17143954774676),(747,16797136160916),(750,8458294943588881),(751,34142470209),(755,1118156606040701152273),(756,6556813054994995),(773,11971292707461705),(780,7444210364093853209),(788,2226677025043123094682),(791,1018473647945519507741355025),(816,51165773),(820,521981525497694307520242551830),(821,8597655107217461),(827,4349224717302192780),(828,64346835),(829,33341620820),(832,8318033647131149),(833,8458284880412736),(840,5992632068366893),(844,8315629300946989),(852,4329867802978314783),(855,8494579525966481),(867,8988606929140898),(870,15904052192406),(876,28507678796),(878,8531210899129506),(882,4257884090183741485),(884,12527377612857),(886,8989296944317602),(896,4257600687010240020),(897,4440942374047241),(924,8316454742086796),(926,32274487468),(928,32123213453),(930,11759356200902161),(935,4512095310435940013),(937,16593392081550),(943,63037151),(944,32126883466),(951,8390123616237617),(968,896327197103316811290),(974,17212950832818),(977,99886),(982,4403829685674604552),(983,34274623647),(987,65137364),(988,4404040798633543733),(990,11759356200902175),(998,8777913827689634),(1001,4330647013131848256),(1002,32397664910),(1004,8142461599575702),(1022,17488499274923),(1027,221977),(1031,13449173917031486),(1032,1206236493492571726492822),(1035,34291182830),(1036,34291182782),(1037,34291178686),(1038,34290130110),(1039,4602484093718705294),(1041,130288),(1044,8596278272615957),(1047,17557085610673),(1048,8315629299851309),(1056,65134638),(1060,7009925527627107332),(1062,33341648985),(1063,203559),(1064,47795855),(1065,2180468788219767463981),(1066,32936921749),(1067,7732335187937758230),(1068,4241209726851438234),(1069,13145724755594),(1070,4258729888161243213),(1071,65069614),(1074,24202298039885),(1075,211791),(1076,33350322837),(1077,151309),(1078,207629),(1079,122926),(1081,4494255868762229910),(1082,144145),(1083,12942523050129),(1084,221969),(1085,3876957338484241),(1087,28506688165),(1090,215833),(1092,219929),(1093,8670639898856598),(1094,24266312269337),(1098,10102389892739120),(1099,285722791715617888622357518),(1106,503802516827881653805279276),(1108,20080728492548),(1111,32274470565),(1112,25012299410),(1114,8810758510844570),(1116,8315216177731629),(1117,217903),(1125,213813),(1126,161589),(1128,3320915998990948907),(1129,211767),(1130,8988677405264034),(1131,215863),(1132,8322989976095),(1133,53310635),(1135,211771),(1136,213819),(1139,174907),(1140,7085755747341444),(1141,310080955790626680631388362378),(1147,8385585190298159),(1148,26737793322511),(1149,14180006304390),(1150,17548748612767),(1152,17553048041119),(1153,13834129845396),(1154,215881),(1155,1182643179879544151154829),(1156,8316454204688524),(1157,213837),(1158,33461973652),(1159,4403895599917593),(1160,4257883677061574701),(1161,217935),(1163,25012288575),(1165,2092665373828857369),(1166,28325467693081),(1168,1718868263838207199765),(1169,41759374),(1170,2236387737540332700736),(1173,31858448555),(1174,25010984589),(1178,14664816476313),(1179,220001),(1180,24202299085329),(1182,8495816743920270),(1183,66711598),(1185,3429221882072428085),(1187,8315628494592045),(1189,88108),(1190,1750181246073060890),(1192,1750639123141246489),(1193,7826077119501962),(1194,217969),(1195,8989227152667793),(1196,8985096728695962),(1197,32677140652),(1198,3753832774570418830),(1199,3418735867608593),(1200,603204246493442935081223322),(1201,23098318353),(1202,213885),(1203,33480354509),(1204,195413),(1205,211839),(1206,4439367835569164935),(1211,14175572082191),(1213,3418322745441809),(1215,6486178019953173),(1217,8739896604500495),(1222,20080728492553),(1223,2253823699325828737036),(1225,2851421384130754590),(1226,28630131333),(1228,8458294955917905),(1229,8773715216656025),(1230,2179892397837290326036),(1231,64345812),(1232,16524533654160),(1233,6204153852401709),(1234,16520355824206),(1235,3320853479591800877),(1236,8315629300957229),(1237,8318176627595403),(1239,8458842297917486),(1242,34279360187),(1248,8950600603832385),(1253,17143954774724),(1254,53303467),(1257,1626381143147302636052),(1258,16662253618289),(1265,8989291306385038),(1266,739186787666307326478),(1268,13420732400152),(1271,27968486544),(1272,8493546444507281),(1273,6484940154806917),(1275,4601426638418310795),(1277,3981685824983572),(1278,16519539228689),(1282,7050295149339145),(1283,3753481068557148213),(1284,8597930790436917),(1286,2179784100064720640047),(1287,25012299431),(1289,7508316913742486),(1295,4512023977606608043),(1301,17139791923348),(1303,617682920492156077883606170),(1305,16383070518923),(1306,14177456390159),(1312,16512026968625),(1315,16512034308657),(1317,5446372444967296526),(1320,33201943710),(1321,2199420568770440624173),(1322,7328126363509257),(1323,4257602202086955540),(1325,8458012549489216),(1327,8458840944453709),(1332,17474107244560),(1333,28105083557),(1334,8458432946446417),(1341,32677943980),(1344,6677217972756),(1345,31453435533),(1347,32928516749),(1351,17474099642896),(1356,3807312189445138980),(1357,17474099905040),(1358,6203463699599377),(1360,158763930080582709703574697105034),(1362,3320924260654934576),(1363,32267878996),(1364,34288797329),(1366,2273262788112289967247),(1367,1050398291188904394306698),(1368,2995146326294041),(1369,4259256279864985613),(1372,17066897764409),(1373,896201130673089572912),(1374,34156376161),(1375,25543392918),(1376,64334003),(1378,12523602733593),(1379,34143781448),(1384,34131181592),(1385,26883437141),(1389,1116178802755374251526676),(1390,16520099977824),(1395,17475181249048),(1396,16513100972568),(1398,34139046454),(1399,2253571004612508670500),(1403,8739901728104975),(1405,17139651929753),(1407,7755433906362533),(1408,2254759108830943270412),(1409,32408705580),(1410,17070925867550),(1411,16174089332370),(1412,2254760379191422638634),(1417,4257602199937374740),(1418,7188484778655774),(1430,8989227415596190),(1432,34288804035),(1435,4401999415700646442),(1439,32274502860),(1440,16515785065009),(1441,1644936745538219693069),(1442,28507738309),(1443,4439367835577029255),(1444,51730597),(1445,15147331818117),(1446,3680011623722160656),(1447,7826077123966635),(1448,7262026296770641),(1449,1587346799245663240),(1450,600638190020080710673),(1451,1587452561877381652),(1452,1737170469836129591343),(1453,34290916539),(1454,590826360340754685047351309),(1455,6556135951777430),(1456,16240655489578),(1457,7226149641728657),(1458,8316179055669293),(1461,31854512772),(1463,16449637537418),(1464,27702433451),(1467,8668024526154889),(1470,16593129939120),(1474,4602088394321568271),(1475,32943220915),(1477,32131618447),(1482,4401294476116772885),(1486,17075375806636),(1488,1737062235410834150415),(1489,4258025378233217069),(1490,16995225774225),(1491,8316454741559341),(1493,16243075667108),(1494,33348960832),(1495,3392911073634973741),(1497,33341631040),(1502,8989156684954786),(1505,28485937760),(1506,3212767088534905901),(1507,2179928567370700315172),(1510,15191802420),(1511,2253715536025596480021),(1512,8811305308611754),(1513,32395062424),(1514,130289),(1515,34146920513),(1516,8812479994763946),(1517,17548597821494),(1519,32260022326),(1525,16451657373322),(1528,20434420248),(1529,1533409159787852825),(1531,34144819265),(1533,2253823701251048630832),(1539,34290130107),(1541,14181890072719),(1542,34146920512),(1544,2199871741654482457),(1551,17555458446986),(1554,17557083487415),(1559,1750498178957590033),(1561,62490254),(1567,4903334301642531342),(1572,64342227),(1577,4440177901580423830),(1581,4367980190407951522),(1584,33737496747),(1586,4602166747718304927),(1587,896327513966534466572),(1588,7262026296771153),(1590,3320852777869253129),(1593,33737496207),(1594,8458432382542353),(1596,34154317454),(1603,126709),(1604,8989158025025707),(1608,4331843912636899470),(1609,17556949818060),(1613,7186146027409937),(1616,8946743052108304),(1617,7473132524833344),(1621,3843905591751811718),(1622,32400841389),(1624,17481641804360),(1629,8775230137141384),(1630,32274501292),(1633,4602342121977257659),(1634,8636831934548116),(1639,7612490269921415),(1642,27687461007),(1644,21243959945),(1645,8812479994764970),(1647,32931145362),(1648,33341614144),(1654,24457282102),(1661,8318861532272685),(1668,32259998262),(1677,16517664375354),(1680,32677945038),(1684,10460552266264),(1685,7858232463802413),(1692,8318861532282925),(1696,17554529169558),(1700,760669921259686640935789103),(1712,16517664113210),(1716,9910796452368),(1718,4602448914733434018),(1719,4259644135578880060),(1720,5569589186673688),(1721,7859057904404525),(1722,13420731859480),(1723,6627330000716348),(1724,16241463478412),(1725,1163827537165161588667027),(1726,8318859110013477),(1727,34288006815),(1728,2198555455842092605487),(1730,15349724569665),(1740,17058566029377),(1745,17548210687135),(1746,63028800),(1754,8318861535430701),(1757,16799286261885),(1759,63028861),(1761,9857678894707220),(1764,31452124815),(1768,4511425704489997978),(1772,8811378329081483),(1773,9893142582298644),(1774,4401293662086260232),(1777,13147069030543),(1778,41755271),(1780,19664387989023),(1787,4257882987718301721),(1791,5851778945556),(1793,8670640303840903),(1794,10252243475017),(1796,4367838968524921506),(1797,8777705786284232),(1801,8811378329097355),(1802,17059104744001),(1803,4511425704497862283),(1806,32274502828),(1814,16868142848172),(1815,31858448013),(1816,32274502701),(1817,31590016667),(1818,34291150495),(1820,17555867406990),(1825,1921636923615767436297),(1834,17144231325849),(1846,8733986343922229),(1847,66707521),(1848,4330501052966412817),(1850,7612490269926023),(1852,4294759446736347274),(1857,1173050752139017754),(1859,31854777999),(1863,63267372),(1869,4258024001696200749),(1884,4257602201528327725),(1900,34273581227),(1904,8988608013636778),(1906,261990553533758829917880745222191),(1909,1750498179494460945),(1911,1700312019333171142161),(1924,19257708261908),(1927,1135557902013352448186522),(1931,8597930789382197),(1936,8597929985124405),(1937,4403896404685334),(1940,13419658134032),(1943,32267872321),(1944,32265771073),(1949,14181755332240),(1952,19733113246222),(1959,32408962705),(1960,8318177032639116),(1964,16386965430833),(1965,605503826327652803201282696),(1968,46473772),(1973,2356309447540210500770),(1979,8739759182878785),(1985,345333391439504313953297),(1986,729819441732653963807),(1990,1995749427243638925457),(1991,8949980400266382),(1995,739295085164403106316),(1997,1700312865957124530735),(1999,51726893),(2001,8493544427823752),(2002,65107639),(2014,8597929985130549),(2017,32244023361),(2027,4276038111882140203),(2029,1737169482601117786637),(2030,8316453934678061),(2036,34142502545),(2037,4257672570829038637),(2038,10873942868510),(2039,60115500),(2042,8707133297992334),(2049,1921998832548505221168),(2051,8738316207817274),(2056,4294053211011046951),(2057,127022),(2062,16520083439661),(2068,2179928143505896008204),(2090,15146918431385),(2091,8460704181212815),(2096,2180108992830774472749),(2101,3392488159987390989),(2107,8316453933578285),(2132,17556679805063),(2138,8315215637666324),(2139,9857474078457369),(2143,17273598334602),(2146,32124524173),(2176,127171),(2179,32528492181),(2180,66942647),(2182,27432946317),(2184,5588619768545176086),(2186,17075376606408),(2188,34291154103),(2189,17135753573000),(2191,4261783715721736),(2192,1750638641698058769),(2193,2182033468607962120),(2194,34291410578),(2195,34288008379),(2196,21516594318),(2197,27836912270),(2199,14247790450827),(2200,213845),(2201,181077),(2202,7084724688596104),(2203,13353362459780),(2205,8425243860378778),(2206,7507624615810182),(2207,1182643107925783631964304),(2210,33733826186),(2211,17005985766591),(2212,16524812852395),(2213,28642218644),(2214,8493750586253966),(2215,31858448015),(2216,4511425704485265035),(2217,211743),(2218,3753622214583288328),(2219,974572552440638625308686),(2223,17549017314994),(2224,1750638641696484369),(2225,17144231340728),(2226,2217922837779799710874),(2227,27295045803),(2229,32932193938),(2230,32805857940),(2231,32805065364),(2232,2032643267233299106948),(2237,27432946341),(2238,164639),(2240,30646815364),(2241,23932512403),(2244,219935),(2245,8493544830476942),(2246,17135753573012),(2247,8989158576325794),(2249,66974951),(2250,14868144796308),(2251,8354875116201114),(2253,2092913038017704470),(2254,49716),(2255,2898338761752727808538),(2256,3393263330881773196),(2257,19662509981206),(2258,6836921314907270),(2259,8597867883039),(2261,14662523499673),(2262,19662099985433),(2263,729819441663666314783),(2264,11758256690334734),(2265,24202298038801),(2266,5588619562386745881),(2267,14112499252884),(2269,4439367835581750919),(2270,34273574545),(2271,19662509981209),(2274,19662509993503),(2275,4293630999377502255),(2276,27836909713),(2277,16797136956052),(2279,34289608370),(2280,8989294401258658),(2281,1749582148462719508),(2282,9857679023157780),(2283,181017),(2285,11757088459231758),(2286,9856644067895313),(2287,16383207119558),(2289,1750392831999753745),(2290,9856648229432337),(2291,8989020060222626),(2294,16452047937679),(2295,23381431069204),(2296,15212555105970),(2297,14661992661145),(2299,8811239547181722),(2301,34291184318),(2302,33484271767),(2303,164633),(2304,4602449328517768354),(2305,17556950855864),(2307,23380216818196),(2308,16863704746628),(2310,7085412153373329),(2311,8318658069502604),(2313,4402949244878872597),(2315,6836922120737924),(2316,8777841881485974),(2317,6836920374336134),(2318,14662523495045),(2320,32932195507),(2321,15147331820165),(2322,14109008013457),(2323,5047133657292357145),(2324,8811376984816289),(2325,14112767685777),(2326,15139800160277),(2327,1021823418447583900667012),(2329,49888921),(2331,25682598059),(2332,24202299088921),(2334,17548610459295),(2335,16868546303148),(2337,27971127435),(2338,9857678894707208),(2339,14252096430734),(2340,99953),(2341,8988604112405666),(2342,7568867561991580686),(2343,2032750367912719618694),(2345,16592989691590),(2347,14175577119369),(2348,1206513730503195102030862),(2349,34290105531),(2350,34290103967),(2352,33473792644),(2353,8847524772546700),(2354,17548210693279),(2355,23381421615641),(2357,31455794831),(2359,1021823814835202903576708),(2360,38401764895),(2361,11759152459979334),(2363,7984500744212),(2365,7612490271502984),(2367,16998448837256),(2369,8777430504675472),(2370,28507736741),(2371,17131724417160),(2372,14252498295919),(2373,17143691838626),(2375,16863704746637),(2376,34291184366),(2377,6836922121267857),(2378,17132664727697),(2380,32125832847),(2381,14041901506701),(2382,7473339381654148),(2383,3735817411837107844),(2384,22967089928777),(2385,8986886527348377),(2386,16864778488461),(2387,8318658068952716),(2388,16995225774216),(2389,4602484089690597512),(2390,17213353486002),(2392,33460398215),(2393,27563743904),(2394,14864921995399),(2395,33484286612),(2396,33753787108),(2397,8318657663932555),(2398,65137383),(2400,2254256399210906679349),(2401,14112767423633),(2405,4602202692574348450),(2408,6486455074492550),(2411,16661573108898),(2412,30646815373),(2415,19661701529102),(2416,2356309588417957430434),(2417,19661164658193),(2420,55447416351),(2421,1921998826287517700668),(2423,47270111824),(2425,8495681052187276),(2426,31452124813),(2427,14112767685772),(2428,5047133655950176790),(2429,8601357543961),(2430,13150433142418),(2431,32123213450),(2432,17143416854672),(2433,7047339142091398),(2434,4348694951190141064),(2435,16524814669969),(2436,1206513730503195508882966),(2437,8071335862427821),(2438,1750392832935080982),(2439,473643229883098932351881456655),(2440,62215821),(2442,24202295128593),(2443,32931145365),(2444,34290362002),(2445,9857680237408788),(2446,3843905729190772372),(2448,4403828865614538797),(2449,15696548432533),(2451,28494080651),(2452,32928516740),(2453,32928516757),(2454,4401504215877573157),(2459,2253679302109797833253),(2460,25012299419),(2462,8460701361315983),(2463,4257600674257446925),(2464,4348554215717937804),(2465,19735533101081),(2466,33350342356),(2467,14321487258247),(2468,17132664728712),(2469,16245362606747),(2470,14175577119366),(2474,3699578474288728209),(2475,8742383976032916),(2476,17549016788147),(2477,33350345965),(2478,33350343347),(2479,15143566917772),(2481,15143429023884),(2482,19662106279438),(2483,32805857988),(2484,16524812864206),(2485,15147331832453),(2486,8988400770710690),(2487,4512022805342929549),(2489,2254760801820231104557),(2492,2180469070110274905133),(2493,32126884011),(2494,2254760378779105778212),(2495,14664681468548),(2497,17548748608671),(2498,2180469415755275064845),(2499,28506688132),(2500,3753621256284446765),(2502,55937177),(2504,4259644135578883748),(2506,7507624617128593),(2508,14112771093652),(2509,1750639124755791386),(2510,2217868441569631215756),(2511,16524814698700),(2512,8458432946422353),(2515,4257884226808998421),(2516,3753481068554002485),(2518,16868949732040),(2519,17556937978518),(2521,12873803835537),(2523,2021521471535063050),(2527,31856088719),(2530,34290916542),(2531,32126883471),(2534,4582205921134403103),(2538,14183077026321),(2539,14177456166025),(2541,65126012),(2543,32939009701),(2547,34291415724),(2550,34124104238),(2551,3970782161138690185),(2555,2273262788112292355734),(2556,8953889749516353),(2559,66684480),(2562,3716533751274545679),(2564,19662107328025),(2565,7859057902819373),(2566,4331809623767603354),(2567,4259255867573033508),(2568,8318859921670189),(2569,25009673869),(2573,7254583902216719),(2574,27690344069),(2575,8988952148429004),(2576,4583130353959238725),(2577,7473131847715392),(2578,3212344186721561108),(2579,8530729332982897),(2582,17140997254809),(2583,17140733544596),(2584,29046966420),(2585,33476151444),(2591,8811378329097375),(2592,2253822641588261644825),(2593,4259644135578884772),(2596,51183169),(2597,31729223313),(2600,4403829692127303733),(2601,2180469422367125315629),(2602,2180253250130732677176),(2603,28505326164),(2604,25009673871),(2605,2310156276534588028047),(2606,4512023976665494671),(2608,15143559574164),(2609,1071661547869930533913),(2610,64072345),(2611,14868010840721),(2614,2179892115261703333900),(2615,14247785994379),(2616,33730668684),(2617,12252776573075),(2618,15143563247755),(2620,17557218493602),(2622,11759356201950751),(2624,15143429030033),(2626,595927079599154979709465750),(2628,523206941994724344040069768),(2633,33350345893),(2639,17074967653012),(2640,16933634019990),(2642,729819441732654226975),(2643,16796194261652),(2645,31854774916),(2647,33350313637),(2650,4257884226819512373),(2652,7189798242556548),(2653,65137387),(2654,14937676148402),(2655,14592597373077),(2657,4511883240118263450),(2658,12942929381004),(2662,32529540757),(2663,7508316921083033),(2664,10877042236038),(2665,31854774933),(2667,8989227832695505),(2671,6486455074496136),(2672,7297136859622022),(2674,8740317545162808),(2675,4006951487739353259),(2676,2226964514551771502730),(2677,33738008716),(2678,4312736524929407112),(2679,65137315),(2681,20567091776),(2682,32122937997),(2683,3970500135329278092),(2685,5074323484465680),(2686,34291178679),(2688,3501243961184164484),(2690,17557086397135),(2691,16524813912782),(2694,1921998830070982023740),(2695,15143429023889),(2697,2996179809112596),(2698,14584800133173),(2701,4348554009559507596),(2702,8597583968921656),(2705,14041767813261),(2706,2033040465122312136837),(2708,1792546448556163665028),(2709,1182800013585709351908490),(2710,25684423319),(2711,4349224923863546554),(2713,1182753896725525078029453),(2714,14112771096730),(2716,8318108313131145),(2717,14114515927185),(2719,19662099984910),(2721,7332185673638540),(2722,1182753896725525078054541),(2723,8318657934729868),(2725,4902735617424890888),(2729,161561),(2732,15145580445836),(2733,8493748839588492),(2736,8945497771111967),(2737,8989227818249374),(2738,16317309628629),(2740,8989227817987751),(2741,19662508932622),(2742,3970782161138690180),(2745,2182737366376267289),(2747,43325997),(2748,8316453933570597),(2749,33603810979),(2750,8458432382542400),(2752,2356363878522562372770),(2757,1043991538481925733910),(2758,1071661547870741610009),(2759,8740316471420976),(2761,8315629705185425),(2762,12425591528131598),(2764,8536398520849),(2765,11016497345166),(2766,16513100972056),(2767,34273575071),(2768,16507732263476),(2769,16247378249356),(2770,32946903764),(2772,43330093),(2774,32946890917),(2775,7612009233591444),(2776,24202297252425),(2778,8317625661735052),(2779,7507624616862340),(2781,8773574548859027),(2783,2687562530546531865),(2785,600638190227451559449),(2786,34290890399),(2787,34290891963),(2788,52),(2791,595841864647958121852769412),(2792,14658763827340),(2795,6836922119430797),(2796,17132664728721),(2798,32258727981),(2799,3392699276957342220),(2800,3392699266219923981),(2803,49640493),(2804,49624621),(2805,17144088971821),(2807,6626366317419021),(2808,4421882509936655020)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32924,get4 s32924 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32924 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a4807a1e340d706a929501ec0d601e848a06a9296036867e19a848d036c2ce198a03a83d8606183851a8269e02600a21294c407b03580da01e8ee63baa1e236584fa136a0ae86aa09a7808922186848f25596e501ec0d603684fe03580da13e80790c9d90641f98f501ec0d603684ba12382860a3845e12b84ba38884763398d96377a516535a2925dea3a22dc8a9618a83d60c9986e01e9595123c4ba339a78e8848fee0e797bea2ea50a365a292a76845e0c980c1036c5f6a7a8601035c0d6036848e122849612b84b526fe0f2181a09512dc47637c8dde13f8b625de810212d814a10c81f60f3a5626f1448f035aa46123449754489e2531448f0368df213e84fe8bd8b62125822a12340d703580db3b98eea980a1e1035c60217d81523888e826b781b6ae2ab8e8848fee0e788265ef84ae388847e3e58d9637c8dde94591d62dca75a3f18fc203580da044aa51036c4626bb80c1035cce6144a5a203580d9264c62a40c4947884a78d1e3c00200a878e231c8c6180492b157854d244d08e5d6490f860a0461c19ec91e3c78e231c4fa07f8ee686a89225d698ae1f4d06a62c478f17da9ea1a6c1fe020867642f469300a90451a3c35a118465362c97ba5daa5f6625407b01ea8a918ac83250f46270ca893e60641470519536547402b37a8029185cb0297545fb6d99b622819b5d17ccceaae745c390ba25116fc7425129446413a7fd12ec5c23a0414753494cd00ac00200a809205186021228efe027c4763338a6a29b8d723268c9e27b8406434809d051c1ba4a581ae020866680940670f7814500ac002024806600a409f3aa81fa3a88e9a8f391d6363406701985be12284fe3aa81fa3a88e9a11d8efe35ca8f20a3a3ce363809e05784ba47545bf019a02606a8e8216f84da14f45bf06a8e824a5824683b409f3aa81fa3a88ce616f4083027808116fd1aa8e88d8e2dc878e50f4147aa284a5019ceaa07e8e9a33984763b28efe35c84fe13ea8f237b84da46aa3ce8bd8b72019848a02c81020208922025a8aa53c40b3080a4ba9e34067a9180b2040806614f892251f40b305c971608084a60e49aee2cc808202c8f6e0518f5914fc53e771860676f453f183974108ac23608a9d6514acb323db44bb3328f6d12dc1466f8402b00a8001040c61671182266eb402b02485f638886023a0a8860548eaa5f5a2023fb8ce60e78b323a88152388847e3758d8e8f39541000c10200a800212d84b9149c4ae41185be94844e73f9a51512ec10200aa1468528ece07f44b7851a14a3b3904694884ae3f98fea11da51512bd3be124d45241f943511ad11a91c41ff07f8076663907e66942a70c48795075ca12283a13e535a141040cdea040418b5fb82a5040cf1a00aa1468528dfe3b380020408b2a2d181fa3338d728529b0e11d84fe1369c1e81c809202d9016363a8f20608e0640b864e82d8bde3008bfa8f39dd238a82020e49021040c00200a84fa3c6a14613f9c1e136a07202d8dee35ca14a37f8ece11d80928809016363a8f240ba9fa3e881022d481821939dd20969f59060cd9212d410385284da81c84fe7078e0682d8d9202da12229e8e8e4a7909e12e874e84488261b6402b00084fa00a4007060800606240c3626959662fa5f65db40774229f8500ac02a000807611a81024118d72333ab4611d80c1040c00200a807611a8a023b781fe248974686b81fe2489d4e13f84da0759c3681f820e0404077124848a3c6802a2ca81fa0008d72333847637a80760248ce6a3c902ea7e8bea8f389ea32988320e488f1124c02a000846b35c81ba96c44270be88c5075c1d607f866e420402b00084fe00a432b563984d0a9d87661e904a61a407b01e832a12b407b7b39ca22849ec500ac02a37c8dee00084fa13682a6083807a3b7846a26f842624881fd00ac07a0a9820e00084da13ea2f6109892235c8ede11d802a37a8dc64ef9ada411402b01e82a6083800213684fa8bd84262488ede00a81fd109c42670d402b3c68ace0a98b3a7a780028bd84da35c847600a82ba2488092a3c902e2f78fa23daa6ce1248fba6279872622aa26615449387da0a2187a02500acf1a2b382a62ce80028bd84fa01e8029109dd4e5d1a1aea2aa07e040c05e10990d6062402b08383f6a75845e115809240ba9fa2f7a86204088362488029040d09a02484e6149810262b849264b452762c849264c410341c986a625810262044e733da5de2d9925e49990ce14a84e6248907ea2a993d139d59a61c988a5f082f625d8cd1119c15e42d402b753a1aa00aa1a10a9c07a00084da13e82a637a8df28bd846512bdb8e7128a1271044a36e3823201644673b7848e125846608d822a29e8b56759449753b94c6124c922a2a448f6e39c4a70d9c422488a1261b446708a9d6e75a84a2740421f0879b8e0859bad0a9c00201e8ede0a9846611a448b17e8e7111ac4fa07f89227989d4e86a8a0e8694467000807a0a984fa3b78b6207f89be0c9c922a2a9e61) (ReplayFast.packedGroup 6 0x67904614285061ab855e06681b616d80fa3ab809e3e58ce637ca84e2dc8d423f9977a01aa4068fe8f3a2f6817a0059fa23b886a24cca8a2527417b03780560aa80ae45286a205e949903ecce637c8dc63ae97d653682c1027c15a00080863718dde06790463e58ce61ab85b606d819a37ca21a14184ae192867e125977a8e885fa027802a123806a03e9e5e185832501acfc23cb82a601a88f20e4a42e17c8ab62aa84a610f409f125904633997d60278269067c0864118aba067864d056c08600081fe420819e862815a09281aa4a5824e1a68a3e3b8863283d415b02181fe0678002862820688085061ab808206681b611b875a270815aa288ee296049c3a778d96378a5723aba5ae8f38f2e40c82a601a88f290ba9423db475b020819e365a22a1a8a1e2869a1ea3ee8ffe70a98c51a8cb1a1d6446f0678d960818ce63ae846e5f582c33fa82c1193dada192d44e50b907e4ee419f067a1e63b3a1e111bcb0e11b419f3b68ee287b4087000864a133800206785fe2f28085192c00213c8002021819e17f8cce2828f061a8929626d864a01f8a4a809464b529864a19389c2a2c80169af4a0b17f8cce2824bcb3338f16282ca6e1a89399067c0023c0819d128dc0e18b9c3d0cac4a20ca48377038a0a713476320d86c31d8908a41c98fd067c08606e92960678cce00084f21388dea809809233980724a9863e1b080167ee4b9b7119b8e0869bad2d5c0ce47d446f11b8af2618908a647463b18e8b55021c0863c080012e5c00e68586326b1463b18e9dbe18b9dc518ec64618ea06d2d5ddf6823863283a469b1a6a1e12d4e0ea80f857a87249cf75b9d0218d9d11259c6c218f80162734693259a1e21a49d692d0d7ae60640870218b2313c80012c5d6b6639a521270e03e872899b16a9d5d193c99a27085aa87b864e7804a7f40b980e6304a7b89398c240d4a4b5ad991126dc9b6826424f093a099290d2ee57c4a3f28f9e01021c08600044a356384a2413990128fddba15e9dc501fc07e9f69726419973d283e3769a64a0b18d9c01274cb6a43949cf8089f2518fc9ce18fa09e18ba0f9273e0ea8738636823463f192863e81b4627189893e5eb40871aa80851a4ca0a8754087021869217f49c3813864e76e49b774085aa7f2499b75b864e72045ff17f92111a4c0863c58aba11f86a24a5939a37a8dd637b8dbe02480829b6a3a240b860a1a48993878a04616a9d65259ea1a2838a067584087259a1ee021a0f61388dea8268636809496702189663c58aba1a8929694d869a37a8dd637b8dbe02480821a4902e40d9ed618242c36d8826b1299fa1021e972021896616d847e3c58aba3b29506a09939a345839e138850637a80923398072a7ea6da40b9afe1298b322f78c0218282020dfa68a09a87b60b046c31b0a09e81b864276f496725986a294d49673c58abaa3c97a91b0c9661b08636781496783e864e771469b83c857a81146939ea869a2c58aea645424f7f2857a81b41d70eea27601940f352f8db1027d3fa63a83262ba994900aceae965800ba1384ad000c09e000802a03c824e4118f96851800a075467f798986d075c48a74ba1466c4867e3658d728a4829e07585f7798986e0b3d87641d98690a7cccead18519002cf9612e809a35c84da0a7a07237ca0b66c39b1200281ba06792960b3862e5aca13a1dc90b63018c4a6f19f590b3c2ce2558e3a5c944a356398fd093cdea02740f318085f685180f23a081ba06a81b6002cdf29308b6284fa1423b8800a2819e6103cc60217d8e8206e84a23889b0e6c4869218085f63a081ba06da1460628dce3bf8de6850896603c409f00a8002027a14607f8ee28508d962648d7213f84da37d9c1e26d89ce81ca2026c3867e420899a82d848a5ac862e026824e8f68aa6052a13a8a385f1266c4ba82ba29274b9dd22cd8212020499385181fe3658ee285085f682b9dd218085f608181fe12890823a0885606a81ba02081c61c09629231dfb674b478f848a0721d3a111093c4ba09396b11a4ceaa3fb80667d646830889dd1027c02a00080928808eaa3a6a14619f8dd63bf8dee8f38d8e85086821a484fe707878e23181ae0278489231c082088a2ae7d6478f8bda13e281899a1a6d8d6637906e6384693809a14617d86021288e8292e81b606a81ba080a4120209dd284f81c60738a0659146833bfa14237b8dd63aaa14619fa14eac08ffe1a084fa8488fba657990a2b899991a0c5f620984a119fc47611f85f5153cfc230144a317d8e226b7448f3d8a2c5036c53a90b407b08a84a100ac00200a807a12381ae411848a38886020368ce606b8cce4e6854e1548a722d08fee0e780223628b3225a40db036848e06b90463e58ce61808476122a896127851a19acd968a444b71c09635123c4b612286020368ebe3888476333ab46411848e3e5849e043851b33389e63aca5968e88b7226444b706e848f4a5848e1a0867ea7d448f12592c60b340db1a681ae231407b00a8002)) (q (ReplayFast.packedGroup 6 0x174862e37a804649f41433c2828d017c05e01ec07a6199046002847a000815a36880fb3599ad901ec00a0008daa3828d669cf8e7606c8eba2cb84ea0a3402b3e99899002c00a00a805f3bc800100ac00200a800a382967e06e881900ac002002802a017a77e43782a601e80b614280f901ec0029df8e0a1a782564a58e7635f87d1017c02a000800a017807a02d850a11b407b382869e70e405f00a815a1e48ce6000800a01799262918a261ab90de16e863a2e5902632980b6000850a365851a1778a9e01e40b7125867e2789ad101ecf9610a8462312a54666188f1017ce0a1a7814100ac002002879202d815a3e5806a3398e0a3598d9604f8df23ae877200a8d423f9977a077805e17b8466057854e475405f077800a000881a1578e0a59f8a020568df243782ce01a915e13f84fa01e805e12541df1e48002359815a01a800a3658e0a02d8eba00a8d425de8fe659f89e604f881a0b38f9633981de12885ee9e3862a47596de8848cc63f1829e144878e04982526bb9fa23ba80c1128cdf213e849a123a5390b3c0b6000800a0a9ce0a2a9810d02dc0020028e0a70e800243782ce17182a61d38792056800a38280b659f42a70a984a114fc06a3ac8029128c0021e4815a6498a26291806a339800a3598d9604f8df22d7802a4378d423f982ce18a97790a9c0020028e0a365967e2cb8eb903ec0fa0a984a10b0c24292b417f9d098f664a8ad2652414339e8e762cbaa0d02dc1ba0b085ed017c7923e5800a00093aa14f848e81ca0b67079d2e85090fe050805e02da00605f453f3ba89bd112cce64098629036c47e1129f1e03688f50abc2ae45842a700582a5128c53e128496763496a11e4d0460008ef2002475b333a9ed1d3c93224d8abd1a4c0225b5400b282800200286921d3a29e3fba522056474f2828692000800a385847e619815a139a5211a4ca0a00280021a4815e1878e660d04693000800a2828e1611f986618fcd6618b461f17a8b1688045eb385847e8f3980e8a7422b00ca60506fce1639f409f6a89b0e16399f101ec07a027a14208a9c45027c22e08c9c1d01edd2e08a9b8d002c00202781be35f807a411a52238390463f98476371800a94541bf37a8079060c6920fd407b0568792000809e024807a7a789664058eca35f847613f862e06f8dfa396929618785ea15aa06e83e818270345eb75b9d027448e066e341bf18fa07101ec74e02490161e4800202781be0208eca13f8f0a01e863e03e41bf35f847602685ea052a20206f8e5618b474f1e48759187c74e273856a1874967000840a0274793259a025027c9b617b809e2ad8dea29d879120dc5ee06c8835187e06e187a0f92adc09e26d85ee1d68a7709185ee06a883528fd84e2b4988120dd75e4a5475b0b3a025027ca0a1d6a5223f98002383809e26d85ee01a99262938aba945475b027815918fe0b68528e06707409f37a89b6000a02602082ce18f850e1d388363c28236027462f8f3862d18fc9b61d3863e17b85121d699b1282d7aa41149b726d896643749c39e2815926dcf0e00049472939925244daa26c3856200348c780fa0ea15d9d5d1f4ebde73247930b390dd1d6c43247b474f81ca0b618da1491a4c4060e484611a0d016411467f530907653345fb3c9a925011c0466c0410304085fa707464f251a531146c51a6f8446f11b8b99149c57a149464b3938cfa394421f08788c518be8f240b418302d8181185d02e5eca3cd17ec68285045b783ca70a759453f14f862e744822e83c453f871822e757452747c91324c6451b7328212769446f11b9d660849dfd11bc22e0889c810b3c53e5ac42a76f89cca08b9fa109dcc7e29d420731fa4c507fcc8295340fb7409c0208ba095021d132454406b03e8649000c002138800213c820601a808600085fe11f904633982ce38882761a792964e6a6f61549db226d839eae38fee209804a2cc846e0a7874e11f808601a820641182ce07f80021418df20b0968aa2a82a50a7da121e497b909dc06a17f847e021820641182ce3888f9633981fe0008d961418dde8a4a84e0a78d4209d82a50b3c20607fa5223718dde3fa8fe6a13426b9af82690a9de620b3424f333aa8d081c08605641ff0818b220008506021806a17f824e00081fe0a990461a792969bd9db226dab8e20997be11b874e830446f8619d4216aa0110a9c1fe021806a17f824e41184ae0a982c33e58ebe388847e3658dde1468eb90a9c002021806a17f824e07f90463e584ae388867e141827701a85fe11f806a021a51637c848e2d8968a1a4426ba3a8ec1093c06a17f81fe11f808614941ff02181fd01ac06a06e81ae02186ae000406b2c88069092e8663dd406b01a8207138800101ac086000806a09d819f2d8817b37c815b07f89120569b3262b415b42187d1027e09683c8636879406b000815a3718dde01a826e06a92960679f02862aaf101ac09e01a80fb03e907a423944103ed3b241d93cd01ac15a00080863718dde) (ReplayFast.packedGroup 6 0x21985bd0d4c3529ff83521d08bbd0d4cd1e350892e9c68f760d4474f4d8936641f93590d4e75e0d4a3f91abc91e00041f77fca00a1c39e3d06ed3723e2944903dc1fa63c8b2a1d3407b26b81fa338802e34e8b6e24c804a34b8d1e01e86ae07d89363ad8a3606e80f648692968c083e65d3493726b81fa2ca8a6207e89ae2ca8aba39a881907dc9ae07d81fa2ca8aba3be8a611abc1fa2a18b2a4f7407b01e89ae07e893226881f706e86ad01ec9ae21993de07e803e01281f68958932268807a24d8aca24c81fa2688ce200b8b6e0128d2e34781ba03d92968c0974e0f2a7ce21349af017886626ba6024f74e8f5118b0a5004e730189fa67ce9fae7d648bf39c95e25b688be5b44e7339c88b69e64e7358888ba5864e67117abb1078c4560784c470aea56d04ac45e311812aa444e53117a43aadb4e4f2cca64d392cfee0e78ce68afa9ce2144e4794783f5390c39e013a45538eccca4b0a2d9384c2f697c41e34ca81e1254c95247491151a7dbca655467f19f869d1e4cb2a1e44b232c897323aa8a412c8ce1251d96760738b21384c1c6381d2ee3aa952537fc2dea304dfb172a5e937ddafaa074de337885a61689cd1378dcb616b9f111d4c75278a4dd341885665b04daf1c29efd36acdaa16285a67da4dab7bd859a7c44da372f9cca1629cb50b8cc3e0b84d931c7a009358d69257f42e30b8aa49356c2be0e2a3a61c6a8c5355cc7aaac4d2724ba39207e46a31a89332537969a5444d23071a8352eed1765254b038c4a5c51a8cbba1a898f62c099292e8c1b6a80497f06e894b2da8fae3398cce2e8894a8a5897e0ed89ee4d58ca63f9a6b52f2cbca8d54d0f06e8d0e9cc4d170b29615343ce6a07f4d0b64f967a54b983a775973533fd7865e59cda65b4cfb42c8559334c1861b580ad31cc1126674c5f2cf9ea1196d1c245d865a1ff4a3f32ea335127cd161278a3d2f2c2de254811689b44273f88f8a1094b9b4e2938e363454f072854d2e5e3ce92d4b7f013a5652a1ca8663c4b377be86f27bf41b306c8b272d1aab52c8ceaa5974ad3ad8a2662ac47531c89e1907ac45a07a87510e8d1ee8e341eb0c08cea0e8a30610f86da07a8d2a3cc8a452afcbde3e8a6ad2adcb6a45a4a9f41b959d29fcb3665d4a7741297c928fce66a2147c72c287c51ece47a1ec435730f8355259c59e28f47b71d392b911bc7b611b417f259817d1a8c20e1a84a533fd8e9d093c1ae093448f3e4848d293c8c277246a738891d5176c6a6176494fad1894d292ccb23c84a472dd9af50e0cff60e04a3f2948d21289ccf2af849cf99695dd270cdc695e49bf2c9a41d26dcc02a969031251c2f298648a739a81b22d181fd0b3c8a60b349137a5a15e2dfa165234c3da34c48cf5539895226e6f629247932798791213ccce8fba2c920dcb1261647d323ba4651f1ccb205d98cd1ece6f65af8c0229f47933aa878e182980d1e3ceaa21389a11a7c7ea11b922119fc7ea1ed9221193db9e6e587066ea45bb16ea5c518ec8a2ae1462f9bd8a79189c38a8cf461f2239295174cc2e17445eb40492d293345d332e82be24f9bb691343570d5a7dd171cf9e0c287e21e545bb8be88d9153c97630a8cde0be8f82317a49914fc2f68cd451b0e297e5144c7b20bd889a7c144e738e8e42593422b67885766a240bf0c287da0dd403b0e4803a00fa49d00ec392927822a007803a02f85c1134c4f637244a362287c65d844975dd958a567446f3749571119d63a1f195f90b3c8d223395e50a9d0527e087367be42976f798da73142572da9e1d087d766a7241bf2f9a3bd051c22608c9b81011c22e71e400b22da245000c00a13881be00280460338002051821e0a5825617ba9a29a680923aa84224284297087814606f804600280020958a7617b42577438e66024864e18742473ebaad1087c15a06fcdea06f41df077818906fc00a13a800a01180ce00081be1f987de94c84ca3448d2636b821e411a83e39da5222708ca26f1aa69087c00a01180ce06f87de1328dae34b8d26344a5321348002411a83e39d85ea9aa41bf0028046033800235981be051a9be411a2128a785ee9a6a9a21089c6a3f9853d06fc0023598046051a9be3e79046884a29e17b824620da83d051c4da0024103024a202363405f37a9045011c04613a8009011c00a1388002051a622017804680980020179866002847a0a58002051a622017804601f405f000805e06f815a3bd810202041bf0008ef206f4147017821e0208256619800a11e800205182979488e0e1394147017821e0514257087805e0008ef202d41df189832906fc05e000904602d8102251821d050c942544407b2938b61017c05e1388009017c00a13a8142077805e01e8faa002847a00084da3598dea3c282960a981be09542a737a8d66395862e02442574a59ae60008912359800a368847a0248e7e8e88e12129425328f8afa2b59845050c00a13a80020508079077c00a13a807a0008e5a399805e3ea800a11e8142))) (q (q (ReplayFast.packedGroup 6 0x18f40fb00b80f9036c02e036461700b861540ac02e9b645f300b85f1170c02e170502300b9ad9064c02e06445db00b85d9407c02e704501b00bab01405c02e62d4ff700b98c93e6c02e3e646a700b86a5363c02e3634fe300b97793f6c02e9374fc300ba53d3eec02e5b14fab00ba42d063c02e0634fa700ba4013d6c02e9064f4b00b9eb53d1c02e9704dbb00b8db91fcc02e1fc4ddb00b8dd93d0c02e5174f2700ba435314c02e314439b00b8399047c02e0474f2300ba4953c7c02ea3c4f0b00ba2790c4c02e0c44eeb00ba5153b8c02e9ca4edf00ba6393b6c02e9494ed700ba5953b4c02e9174ec700ba3493adc02e4b04e9f00ba31d3a5c02e8f34e9300ba3a1353c02e8b84d2700ba26d2fdc02e353405700b8055264c99234985a616b9cf5265c9969be43af16985ae73940cb00b8bf62fb80ca0eba2a201542cf0b3aac25904e8fabe984e6208ae662a47531d48e8e1c797293a3df9a1cd9efd2cdce8e4bf8b353a3de2678a86ee78647531d49e3539dcce64114e6b52d93fa5304e4f3939a9a6d5870a6ca4e4f39395326ae4e4f1bb87226cf4de337899d524fd66e24f8d4938fdb169099a39378c56a6a34dd35e2954a4d386ee1bc8d3924fc7261c3893d352d6ba4c7430f0c388068c14d4300b8d3616fab4a89e824934fd9de6a1858e6b54d3b78e856a7224d2f00b997a39d8d3e3829ad9349e0621689d79273cde274d44e713989cd347c70e7e649673478d261bc896679a4d275a19d09347ce0215b85861bc9d25340cdca34086f2330424b34d824aa5d4cb732d8d1e85d870e8704d1f32d87261bca19d340e11a751856a8344cdb2fa8901330ce0279f4cb77ba9eae1bd9ebd304ea2a7364bbf5e3a11a1639d452dfc6a29d449b330ea866ab689b22744b6f99fa8d9265c99616aa16616389952d9c90255999d52c5cb1678e4adf2b79fed2c5de5a1619c892b7e06a1619cfd2b2caca1c1871e9d3857a8324acb56d857a79c86ee79b4abb6aa9aae3294a870f983d24a34a636a79a961bc9a31293cca635a989128dda8a34099d1273d67638f965126bc58e16aa1661c2a119268c996814870a267c592749499775f859274e4943806a0661bda02d24fd1a284349378b381520f283f2557414324f89360508ade2bc9929050c14224fc99e24f8aee2bd94e924fc99e5398b1e645493765289422c2991924cca26716492f273a66e80248df79e857a79548bb00b85be94546bf3e58f9e23d43a700b9bca0e9a2790cec02e06480e20ce910246991be6a48a4d16fc06a1af85be37a93c1219eb264a545bf1af85be41b93cd1d3cb7e4a547430c082de49a920650946bf16f907e422806a37a945916fd3b2510907250e8dea01a44cb3eb847a12088ee0c6879d12bcfeeabd44933c485fd0d4c7be217863907ec47e11da98a1af403300b84ca00c80ce17041bb8b398c2393854901ec07a5e440f7344a6d101eeb425db404b9d9929500bc02e880403f225a23248b402f00b8d3a3508d4a34b8d1e492802e924849100bc0f601e804a00f802e3d18faa07095527f48d264ed93164e888de3308afa9a1aa7d03dc03e00b95524f6407b00f802e55493da00f93b6012803e07e802e3d195527f48b3a338892e34993d2a16a71a23f936e4e8a8462bea1fa2359315012c02e5548de665893e900fc02e5548de600f93824fa403f07e802e3d195527f48de6338892e00f804a4c3932ea168d26117a71a22d88fea109fb1012c03e3d188ba4198cda07e802e7a78e865549fd22ce8ce224b93024c8a85a9c68d26012937206e88fe50593fe0be901e2d9893e30492de87e90ae2658126715403fa24803d012cfda511403f00b8f463ea81c25549fd2512932e34988b6a9f94068a98cc22be923900bc1fa00b893200f804a01e8352379813612b85be4fa93b603b874e2688b2a03d8a625128aba3d18efa1d0474f16f835212b93b601e8de64fa8c2e03b804a00b803e04d81fa338892e3508d4a24c8d1e4ff88661d3944a3e5aa0a46a8fee619a78a4e381c26f19be624f94164d889d21ef843a5a99321219c4ae511474f12b904e4ed474319b88ba6f59bc670845bf4ba84af1d084ae32d804a00f807a37983523508d4a34b8d1e59891aa2b398669e281c22c588966f19e5291c925e49da2a643caa7e41f93164e7ab3e61f8f4613291ed12bd2f201e84ae16f83523098de60128d423528d1e51893d650294023a391aa8d9986649d81c243caa963d145bf07e8932268946112bd0664f54353012930a0129aea4be407b92484ad014cdd283b404b1d381fa338a85a01293724db907e4dd404b16f802e014804a00f807a4c5932241f932501ec05e24ba71a01e92e64ed93ae4f58c0e8d3937e4da93a26178f4501ec05e24ba71a0d4807a07e89322199446508908e5148de6268aa0a4fc9402702a8e1219c05e3478d4224ba71a01e83523dd8866a2b9415219c7a69d781fa34e8d423528d2e3478f567e6a84e41f834e50da8e2a8245bf) (ReplayFast.packedGroup 6 0x3c281da27b816e2cc8822a97408b11581ae2d186aa0a6aa720e4845691285be3ee8b4606b86aa0a6808a993960622a83424d15013404a70524dc01a5749595157c55e24d4557157855503cc55e03c41bb15781b9446c55e4ad4d2f1578d2d392c55e392493315789312e8cba24a5497f25f9295358c55e3584cef33b9295127c49e4a54d0f3439295445e3424a54d5f357929506cc1b24a5489b1578899229c8a64a5462f157862d1ecc55e1ec4257157825529ec55e29e40db036929509ac26a4a550fb15795b943cc55e53d50ef157a0a9294ca524a548e32389295439df464a541930649295176c5da4a5501f40792950d0c55e0d050e3a9a9295435c55e54343b315783b1211c55e21150c7157a825430c55e4ce50bf43b929542cc55ea0650af157a60d2e3c55e2e3481b1578819289c55e289509f157973914dc55e14d5093157920d41ac55e96c5063157a7cd414e5664a55013157a4793ecc55e85f4f8f15798c13e1d95a4a54f53157a8b13a0c55e4e64e7f4f8929539ec55e9944e6f157a47d24ec93a4a54e5fa879295396e6c64a54da7985929530bea764a54bb7a8d92952cbe9d24a549271579ba122ac55ea55489f157a9a5224c55e495488fa4092951e2c55e9bd46c79cc92951a0c55e97f465b157a655178c55e89f45cb157a46d16cc55e6e445531578e81152e29a4a545431b1929514ec55e8a245233979295126c49a4a544cf178929512ac5ca4a541b706d92950e3c5b24a5433f1509295066c19a4a5433b15785490b5ce5a4a5428b1578e7906fc55e39f41ab157855103ace6e4a5408715792a501ec53a4a5401b66498aa01e887a1a0999633981be4a5942e000815a22398263f7801a544808657087be03aa37a59a88a20e283528df9562447996a4708b6a3328c3a24588025c78da618186121f78df27e5848e7e29f223b5878903ad8aa01e808657087be06f9296006951206a999221e8002223982650b97be0bd828a48786b665aa34e59a83926f2845600baba25c782ba0e982d61b5843a0ce819230b812e63d40870069512056845e0218c4aa3340870568c4a006951266481be4a598aa01e887a000888e6098682665942e5ef808623ca6b21f99285021ceda414401b06f929666498aa01e887a000888e6098682665815a08384ce59a801a570a4660c0845252088ee5ef87a61ad87e69a49336142a10d006c4ce59a820e66481be4a598aa01e887a000888e6098fde50a94321ef971e520889e24991de47891e646991be46592ca442865a5ef82f61ada2221fd87561ff8bb63e38f86148851e12a8c5a0e3833e00680ea3d490921cf8086404465b1a0999662a8da6acf44cf083999206f929662a807a21e800222398263f7815a8d397be13395c25208351133c38a62a88a208386826658f960c287e21b4971e5208e865c2884a447865a449428b62a88aa5c7426721d88d906fc55e62a971e5a08892664887e01e909e06f994a099966a737a2128d797bd099d0ae42741bf01e98aa664887e22480024209cde056ab8e59a889606f8cca0fb83e265a8f5648da52a57041bf62a999221f80022249cde056ab8e202855e06f95ba39e971e0a283e60f684ce099a52a5709bee134c4de50644cf62a8892737815a157999221f8002ae3880a06f8e7a5a090610a2d8aa01e8892737a2125ef87a6056855e664887e000a7ce948ab8e2028f9633881be56e8e7a0e796822cb9986a2d828a0a384d234c428b62a807a2249cde88497be1e9999221f8002056ab8e202908215781be56e8e7a5c7828a8389dee4888632133a0850a2c5021f9828a3ec95c12cbdb1e67e800e6d4857613b9ab106fc89226c807a42798aa664887e224839e15796825c797be4118fee42b966a41a8cce0938b2e8fba60e06f50af4118892428c4563d7509f544904601e98aa664887e224855e5a0971e88497be16e908259a45bb22a85b9224d8aa609886215788920005097228912a8d14bbb2ee9125420d046ae281593ecc39e5c78da65ef82f650b966a3ec996a6649046056887a6df8fee9488c3a00083d22238e3a5a08eb241ae35e6524fb37919991369cda6609a2127374da750b885e00083be0f88da6520845612d9992411815a5589b7e3eb87de65a8dc68b189163ad9021369c85e00083e25c7889e1ef942e0d4892659a91e233a831a01da26266399924118f96933842271a996a3868fe627489163698bf526ce21241142e331287e20c2837a8c68f963398b6a332a8ca0b889b24b68f660318d263ec90573a48ab5414cf5a07a4dab72f859a7344bbf1d4a2d62cd4acb5b280627c4871e85a43eb2b286f22c543c30fa83c126be1e2811859285049a336a9fa67c085927d6499f1c18bbe16a899d078c9ae268402f00b81e104ac02e04a4e5300b8e5138ec02e38e504b00babad1a7c02e1a74bcb00b8bc92e8c02e2e8497f00b897d252c02e252504300b9f1907cc02e07c4b9700b8b9507ac02e07a41a300b81a118fc02e)) (q (ReplayFast.packedGroup 6 0x88497de0a78dea1b942575ea9cdd077e32e35e81bd01dc26607782564228076187907e109cdea60e4267077825601d861e68d41df0778076187ab920be88ae1d2840e21686b60e2a38a447912247091ae1ffa2223f58f7eab142570998426ae4825610e801a16ea34e57245bb109ab921e9885a8d3863a134c6725c94267109ab928d3826510ec076077861e1d2840e16f8e9d109c076187982e41c982a077874a10381e61878dce23c8b99095c07618782560cad82e41c907a60a8dea0064257ae4a34eae4826601d861eae487a60be840e216825637a951a0068686425426746c9999095c74aae48e661f988f231b41df01d861eae487a621681de1099066413982d077c076187ab9207798328d399a1077c076187ab921e982fa22b885a41f98421ad9096938911e44891c246b87f61d586065cf4077077abce099825601dab921e988ae16f885a0e78ee20ca843a55d866237a895510ec43a0998076423907e09585ba37c84d116ed0629488ae22be8dea42b934a0939939134c076423907e10e9062099ab921e9885a0c99702a829f0a63b443b077ab921e9826609588ae103845e1d288fe1f99f89077c85aae487a601d9066af3826609588ae1d285ba30984d241f908e2de8cae5f9a16e0af8c6a4409106442a2a6433a262479aad62e188da070865e198860a66b8de610e81dd182d0629488e864d7aa0a37997122a0970116ec26601dab921e9885a16e906241f908e94889363aa95567c295b116ec07641995cd134ebce0998076ae487a616f885a419907e423832a13499ae4188f968fda52220189563329f0a245934a3b58f623ce44d337a82650cac076423907e099ab921e9885a2d09062948971a7c28889099c26601d908a55e42672168076422ab921e9907e099a026198a94a65742670569062095885a22bab9216f8eaa2ce902e2fe927a92981c2ab5a2a647788da197863e3c642572168076422ab9222b82560999d0647791ea316a2a649baad60ca84d242385ba49c860a5cb81c24c19c725bf460b1038076ae4825622b8266477a2a6ab5832a418908e948907e2c844d3134832b01d9066650807622bab92095826647a926e2169d0631692727378dee0ca44d3418807622bab920958266477a2a6ab584d241f80823b28e0694844d32788075095c07641f8679025cc3a3ada2d901dc09601d8dea079d07a006409701d90729fc8076af3ab9241c87a622b885a41e801a5c8866216e8266a528096477994e8a98eaaab5980e0709fe901dc8b2ae488ae1d285be21699a2af397260e78ce6418866216e951a01d81e68fd825640c8d8e2da8cca3b88abe2f7aaca5a783e6358867d095ccfe3db86aa85541e701d88b2668906200690868fd999901dc97222c9726198885aae485ba54699a2339abce0e787a62028076079860a65c8cca30e8d6209596ca75c917201884d1182c1e601d88b225c9726198885aae485ba54699a24188ce61e988ae18295ca85ba3fe099460b5c9abce16fabb294a87e62fb83060bf82da0fb8902a708ec6032995227b81d20a290fa77b41e722c99a201d9726198885aae490621e9aa0a079407725c88b25c98662216ab9216e951aaf399a21e988ae01d81e7a52995101dd99a01dab9216f8eaa2ce980e1828bfa31e89f62b181e630c9972ab995caa70974930cc5be3c28abd25cc8b25c98662216ab9216e951a668906222b8cde0f4845e8d7826674195ca65491de4798c628a9910aa9fa16e07099723e2999a01d8c323aa897249e4f8b16f8c3a8b68f663d88ed69484c6f0ab928522cd7263e2ab921e982fa22b885a19888b274191de31ba2a646992d6987aad5415e2360dec3d20de4e9f3e5aac63f98e9d412cfb68034edf1fbabcd2ffe33a5e697692d2c0d61f38299254cb4aaa148d37cf8a7110ec04e8c543a73a4aac50b9c8d24d4416f0b98b6a3c285c203485f100bc9520f98f963328b6a0e48cea16f9bca00b83a63c28bfe10e8ede412816e326902e365a2c9412c95216f802e6f28f0a23aabce0e48cea46d833e2cc8fe622e4edf3328b6a33a9466a3789f64f18629254cf960e485beae88ede23aabce035895125ecc3a8e58f663e58b6a17c897a2609056ab64953332839230e8ceaa17aba28e584b206d819a90485c23eaa94266a89513eecc021af957d256c2e62564d333cfa8ca5824ac352a9c860849d31274cd7213c906a12247b719495910e0c3820ec430f584a1661619d39076cf9a27440db11580da0f985be412830eaf380d5036c5be00b8392332808a1159bca2b08cea0fe83a63c28be2300831a10e87b634c81da16f802e1158cca0e483fa0e9843a6f28f0a2b0808a4ca8be2300831a1ed8d3205b8cea2cc8f1e0364d3316f8f0a32696e227e8d32af387ce0a18fba13f88653eee9ae23d4d33332861e3ee8d621aa8d311edc5be00b845633283920fe83a610e86aa1ed4fbbab281bd076cb3205b880e3e3408b0e484566f285be33a8b4633381ae912808a) (ReplayFast.packedGroup 6 0x94849733b0983d22fc04200d820a11599a91fbce96603462754e8081001d0da00143ab5f18a765ee42370ea8091089eb922168625086c2260869b89088c2222b04047721823601147e3339809116ec5ba763463f3bc863d1f3c8f248b87cd004c7ee00441f707d87e27a1870a7a647e31c1979d1f3c7e21f342cf0b388bd0a9c2a6a129e350a1cb4e3f08285255cafe61348b3ae484621d4480f14b8e4d03edf9a36b9f75004c80e359801216f90460568f96187a83e1488cce37180fa3a48bf63ae8b728fb83c622c495332b959e6168b12252480f411815a3e585be3598fc63f88fcea0f8522255895220388068c9a55a2fd4953056904625488f1255cce61d9877a8e79a82407495333985be0e488ba34a8b723f9884e40845ebae4885a3d58cbe17a494b91ca3ae38449233718e910a4cce29fb42170a4821602d48db7f09f8e1c89f0d22cc3960ef84d1205c81699c48af3cb9989228cceaa1f484b2129e56819872680b484b2129ee61c89eb9212c71e1cda1bd200db361bb9b4d1fce00284587067a447ef0b58ef216f8dea18f80911f8c7e2816870e80547e31cd870686447cf7a99e4e1c29edd1e6e3f641147031c0a066806870e79547031c0a19a1c19ee51e1df0e7df870a7f0477385ca02e1c2a1bd085df66733821676a468b1a298b11c0c70a1cd9ea91a2eb925ff95925ee921e62546871a194c22c380191a1cb0a2c194c519ec67a6208af6530467b2c78aee52e4447006844661b463b35498bd184ce8e183c0761c0460b595807662045e7592807661a45bb760870676744e714b9a4a689870669743a751b807653043531ba8f6d0cada4e68a870669842a395487e9099dbba6fd406314184f20184257420abcd018c5d6ae480622cd881249641b380e84e601dc2a2422826601d83a6095838a22887eeae485be216abce06c832a5cd815a57587be55896aa66080820358672657929a292990a64f894a30b432b37a81b20a8908e09983a6095838a228ab9216f893625587be558a3a665f82ba3328c3a8b68df237189163d899064088ed64a6934906cc2a242380760998fae33983a610385be06c8dea1068c4a13186d235a8d9662481263a4a5464b6948e2c889ba14287722639d9a2aaa45106cc0760c282561fbabce0a8908a09983a60e288a210385be5cd815a06c808219b81c6747832a65782024bd92be2929d9a642998264f83da252432b3e18dee1a28d0906cd08a16f80d611787f21f3a68206c8cf6642993e4a6950265782baa3892ad099c3a60d482665ea99ad099d0660a840770a88076179840e09587ee23c83a60a8838a01d832a5b382669e28eaa5f4929a37997cd147da4e696858e67344d32efab910e9d07e0a8435342382a3095ab920a8801a0e9835241e84d10e9c2a200683a669442a337a82a10e9c51e10382561fb88f201d851e0e982a209587ee16f9a1216ea6b23e943a70e9860a00643a70a88d6a3ef851e09587ee10385be36d83a616e460b147807667645bb0ca851f0a8851e106830a3e787e25bb451f09587ee0a887e23e785ba16f851e09587ee10388fa33982a21068f9e312852e5a387860488d260c281320b486ce8c683e23398dde3668eea3a4a98626345bb8b59ca9147c30a0a887e23e7879a13a841b1f8830a31290550a8c2a27e182a241c9726ae4825622882a241c807618297de216838a1f096aa54687ce1fb85be41699a214785ba57282f28df956288f911e44999720388672470922665481d21838802184841a64c863a439441b106868518eccca16f897e35786c227689762a4460f3eb8ce603587ce16f8c663f5a9fa92c8e862b38a922d2828e25d83bea2e897e1b045bb035845e0c285ba2ed87da2c99426a72451fae482560a890721f085be216863a42595ca0bb845e16e87f2ac742a3095885a0a8867a571863a14786625c8451fae4825619e95c6558996e332a37e449922644791c20a8885a18e865e147838a22887ee16f999a024815a3f788025c8860e184866e02080d6254867263e994e25da5422a4992e2768d5d19ec5be01d97da0c2867a1fc851e0a885ba3dbaa3919ec2a2095838a228885a54596aa5c8451f0a882560e288a22169722147845e5aa9515147d7220248ce6095860a6668fde0ef83e20a8838a22887ee103ab9216f885a57184628df863a558820e056907a447912665b91c24898b6a200851e9db860e19c994e19e8ca62768a9225d868737b86c119ec5be09587ee024840e118ab92571860a056972219c994e558996e0f483e20e28c9a3f98d5e9ab992e30d841a63e46733c792ad182cede09542a302480765f6ab921ef95c60c287a2095838a22887ee2168fae5c88922af385ba666815a3f79d1e18286721179516212911e47087fe1ac82a255246738f9ab1d182c3d20b7ab1d16ecf3ea328cfd10ecdea26c432b01d95d9099d08a5fa4257095832a41f908a095842668d425701d8266422907e095a2120a78dea5fa426701d8256)))) (q (q (q (ReplayFast.packedGroup 6 0x12590628fda1ba20284ee42941770e9845e411801a0f8abce0f49062884a3f620281767cfa85e18387b505dc28a17981b20f883da0f4ab922b684620e9817673e9cae15e87061c79fd648887e60d44adb0a283da37d85e606c83e2af3839e0f485be0a0845e4298ada182860e26c815a38187b6418a5223ac8095391e10a3919e7e0f496c1391c72613ea0e115ece121cd9cae15e9c91384dd2215e9d7d2d9dcf675e857a746425b0969bc508ac7e608a4a370f98a362d9422b3db90d29c6400f003822a158856a6744e0b0f882a50e0c80a204881e0e04c530f98c51381ceca4114dff0bda3b9262c5be3d88f66076898a2fd49af3bf8f1ea7e48c7225984a48b457315c88c5086c21a329422326b8222162c59a162a061378c9f66f44bcba3282de9c68bca3914daf0fd83fe9118d25368eb9221687be0af8739357c2ca58f49072418001354caee21c8d4358f98c60b298b1345cd165fa4c7b31e8c7e3504d4b3a48d437708e9640b487f218887e4e44d3fae4887621a49c74199841266c9c626685ae1699ced266c99a80f4d233fb80910decc020dea4fd342c812af34d030f69f120f98061338d06240d4cdf7f9858673d4cbf346a93d146d8a2602851a58f4caf6908f7521ac88221a4c6f40e980e23c45a321e85a12f8cbe2616886e5fc4be321e885e60445a32179585027cbe202785961689a89319cb82318ce223829755316c4b229c416f30e8fba05b4c530f6806130dd48e533ab3262f47bb5f187ba5674c1306680552fbd9c6680870e67a417b37b817915ccc127f885a215c4be32f8809d24fc93e59b8d4a2fb856a84786f284d4bef24f8bee7564c330f4934530bcd3e378857615899e5304c8c615f85712fbc93e4c786f275245732319d1615c9ced2f8d9e216299d1061c186ae44a777359cb61c29cc103eca7603e4a5f790ab911dbcfce301876e0ab482f02bab9120ac82e20a8a5d2e6cb9a39c4bd769e9a4a1699a6d2ddcd2257a81ce5954b533b18c4a31c49c78159d76168a1c908dc2364bb9475234ce821a488d1050cace05089c61a842332fb8be62dd8231037cbda2f880dd277c9de2d4469b1a68bd616085a67f94bd7841857281848df2379ee11a0dd7a15fa1050ebc3ae830462f29e862e40c86822fa93ed2f1ce8220c8bb12efc882ae4449312485ed0ebc3ae75585a280c4bb33a08f8e70b83392e6c0522e6859616285667bc840a72e4b9b7cc857e15c9cbe1029ef52e3cd663e649df277858215ca055277dfe2169a1011a4c6920d048af35d8a5a22b48b73e8a20e2af46bb0e4a5850b8c2de0b8441f2778ad622d81d227d841e1ae8bc6aca491b246800125fcfea25f455f15784a92bacb7a304449f747849d2afcf962af454f2ba854d2e1d08a4124b839c8975524cc9320044a533068e111a7c4561a744cb1328ff5289ca26004421b3cd82190b5c2d629445571558471116ccca37f437339b8011046d09e0044107117811a0418d260ff84020b48f25090c4823cb8bf507acf5a3b6a32a0c0845a55f90421d9a2520dc82420fd880607a484f3af884d075c3de07541a311781a12c8c1d27a0aa7d2bfd5ee53f94720749489290cc7e5e8496716f8392acda64e1704847003884615985826c748476c3856e6d94237083823629046cf21f88825dc42374bba80908cc0de015421b20f8ff9051c1466a29ab21669aa1051c14616285a66c741476d985926c3405b7359fc208c9f71011c04601681460869ba5088c23685840470888045196cf7233486ce0614237169a00106fc1be368859683541bf3689f5a1689ef5007c65a08d88469efab5a34d81be1e88e7a00890d6ae4801e39b81aa340401f37a801d211ebd6007414705194aa01646cb5ef87aa24d401f06f9f3e3db89667cf865a3dba8622f58cca9c68d8695ca976a49a95e624823606f87a239e808e008801e435ab9211da97a2118d022bf909eaf3839e1b28c522e1aba108dc24a08d49679c6846d08dce3206f90d6ae4865a36189661968f2e7cf8235092ce7a0089f3e1968d8609281a908deb5aa19a92506fc4fa43581be3729f3e1968d8611d8a0aaf3880a0928b9506fdf3e1968afe08d8b227cf8e7a008801e36181bd08debd22e083e22e3911a3ca8cf27cf8b9a8fb8d8619688ae2bf8e7a023802200790d60d0abce08d8b852e6c65a7cf8dea2bf4b87118820a982414752a81452e0df3e39e80220078d8606f8b812bfcafe0a290f2515ab4906fccce35081bd2e0d0d6af4865a0fe4b2343b86952bfe97639b4aef60197fe0b296190c6c3d20f1831a10f91b663989012b1ca965f54ac336d8bf52a0c8223ec464b2a08b821e88cd60f49ef9001c64a00192912a0c7a22a04a932a487221bb9b412a4dabe1bd9a9529dc18633583d22a08a762a0818633583d27c54a830618cd60f487221bb9f8129dc6f67be4a4b6d6870a6a749f78a9925e44992264328bb28d849e366fa62eadd49db41d963d26eda4e69a86ee698497f339a276) (ReplayFast.packedGroup 6 0x158eb922cd88124d1421b14b821903eeb92204856203e457b204858669588ae24c44ef13b8579050cace29a814103eeb9220888123a08cd63938901018c6aa118abce0e7ab9201888de20888123a08b3603e89ba2cc933e99381a9018eb920f980623409f921c79e31238eb92125958a01d9545237c46245c443fae483e60f6806210f470b29d822e6f69bce1c29bf1234cc4290c8a0d077ca2e077464319ba0b284c864277348cb2f4ab9119ed88219e8a8d065c8e24398cc6065a7ad205cf3ea3288d1099c26608b9d4a72c870673f47ff1f6a3e51fcd63a41b9631178c2de30f8ee2178474311483921d08b311f8dc66156430f1c9830d1e0cb0625547371fc8321155df763479e29152c812155443f10f854a86787067ba454b1cd870a7ab443f81a9e5a1c3a01d0facaaaa4242ab0fa9fd5009c026004861e0f983c60fb8092339843e03f82aa35aa57246d8a4d0aac2aa237802510fc0920aa80260f4ab9225080f90aac0260fb83c60f9861e1b5a99a14b8f3600480920568ce6a7e8ca646d8f0203f40f30aa880698c9031009c026ae487e205680923398cd6004861e00d856e10f854aa7e8f023aa82ae03f80f233d8cfd152c09226c815910feb921f880920568cd600d861e15b85be10f4027ae487e2056809233585be0098f4e187856e00d843f3c7815a1878ce6004a9fa3c08efe3a68eaa0ab80fe50fa4d60f8854a016c05a02042af0f283f2066893d00dc61e00485be1b691620ab88163468d2a34d8f363cc80360108f46292902e1568f0203f88660f6a69a10f40272deab921f8815a0248cd61ac801216f885a187878263197666018fde263963a0e28a9231f8c9a3f98fea8928dba00998569c3a02631688ca01b87fe4738ab12a4d80658e838a6318fdeae4815a33586b22168a4aa7ea02600f8eaa1ff988a47281d28c4a5bd292c6da3ccaac5263c61e1e09806631ab921f8815a0248cd600485be26ca32671a86da45897c23468d363cc80424878f46156902e5668f02114924603f82c30b0836d1e0c61eae487e20568092335807604689b271a898e80986da458941e3d5907e34d8f3201097da156902e1e9a0e63c0a08a181878126cc5be3c7498fae487e201d811a187815a0248cd60049c6a80986da45897ea34d8f3201087a6156902e3c08782219866e02047e302487e2250cd6a95c990e41781591f8cd6a00485be187815a624a5723dba57aa5d990e1f880923328f4640b877250f80fe0f2893f12caa55243c45e0b693e5236eb9213383e60f68b350a9eb920a983e629d464b2368cd514deb920b1a73a14d86a219286ee25048dfae488db0f480f914de73a14d45770f682a50c8cade384857616aa1090c3d6120c3832258047f31c887f1234cd3201d976522ad59a2a79591203c85a62c96323f798225b9453337b8dbe31385323014377564807654f430b0dd830a0ab47f31c98b151f2c0761f247b72fa8381099c2666ee9c321cd9bbd1e0dff64909e891dcc14e6ec80fd1c0c6a2236443710d8533034853115bc80eae4456b1e082ad06cccb606c859e15a97f506cc1b24c745632a4856114cc53226345632929b2d14deb922d886a21dc439b3338c59046caae4229fd903cccca50f4097025811a0e680f1046e7523f18701025c702025890e04696b6ae38536202a6f205d88de1c18c52818411b025890e1c085be03c856204685363958e621fb456315887060a288dd158e0620a28c5205d439b9d4a2121c0809624387ea1fc839a0a294ae1c1a06215b9fe50e6c5be0468f6e809839a19980810a2c5be202a4b63638bde32f8f6d03ce01a025890e1c0a75216f850635a87f23638562202a0cd025c0967aa872a80640971bf86fa795400f025800e03cabce0a282e5161ebce20482e515ac56a1c986f2847456b7a686f67a141b306c9d4a1bc9d5906cc7261c39d3d03cc096007800eae4abce0e783da0f483e215a881220880f22fb9046339892503cebce025800e0f683d20f8856a208839e161859e0079f3e2eb88d206c80f233a8e3e2494587af3809600383da0f4801e15a8812ae484fa32d456b007ab921ed830e22a856a330872613ea12d15ac01e1ed830eae4858615a9e6922ac01e1ed830eae4856a72547b7007ab920c887b6380856e15a9d7d1edc01e0c8ab925849c9215ac72613e8dc90c8eb9215a859e391400f025ab9200383da0f4915e22a801e0098322179c4fa24f4323af390f226c86dd003c096af3839e0f683e239d832200390b115ec7364e944ef16385621cd9c910c8ebce0a2d046202ab8e05642572898371025c0964119062056a52242b9341025c25613c80960f883daaf39046418a212aee8282117aa8e29b89ea3a0832219f41774298b6616a8cdd025c5f6056abba083809613b8175025c28a06c83e20f6abce0e783d216f8282117860e26c90460a79b4a418a5228fd80c2202809630e8d623ac90a637c825113bcb060a281b20f6abce0a0845e41d860e26c9046)) (q (ReplayFast.packedGroup 6 0xac69801086c0fa00d9046339824611c852e0a2821a31f83e29488ec201084d105bc5be0f4816d0a8d1b63328b6a16f82461af89160a8844a248902d0a8c2a246d8b6a23d88fa0e4831a2cc871e3fe42a333a8ce623e424705680375ea80fa00480362da838e3398cca11c8dea0a8832a26c877100dcdea03e8472ae48f6e00d864a0918dea0dbc9b2024424737a80fa024832a05780368098f6e46d838e0db823e09181aa0dc9b26688861a6b343733db80fa0248ce611c80120e3ab922408e0a1dc436f0ca815e33991b603e8472ae487ea491aac633687cd0cacce646d80fa11c84aa0e385be3b08b2e156983e40a807238987ea23c890240b850e114a55100dcdea03e8092339847214b828a0868c7e0a8832a0108ec260f80350cae63297e90310a8c0fa37a8472009428b05987e1086d1b60868cfa3298fe6150424b71d9c6e1c19c7d06ad76601d960903ec28a06a8e16af380fa3c3837106aebce03e824a3a0abce208881e20282a20db800e0ca8b324cf85b237e81aa993abce2088e822078b3220288120a2ab9201f855e0e09edaa5a9d8a19184de799438301f882220288120a2841a68b83820f89e19106eb9216a9ca671b9c9a19186ee72384de727432b0dbabce202881e2088e82204828a0a8ab9210683e60f68329106eb921069ab66ce870669183d269f441b4118cea003841a69386aa118441b4118cea16a86aa11899cd0dbebce202881e2088e8202482a3339a3f614a428baf3836e1068cf20a283d20fb801e0a8851e5a7441b0db801e2a1828baf3836e106880aae3828a056441b0db841a385809237a8371106c41a342836e00782a2ae484e6430abce13d8f6e157eb920038b420af855756885375f895cd13dc8222078e822cc44e72678b6d106c36e00782a2ae4841a67299d6679870616499ee67f8812173441bae4841a16a858e6c89a3e17387062049b05106c36e007ab926a3859e6ad85ce02488123f18a610a8c2a20dbc0faaf342a30f982a20f69c5e007a8220a883da007813215742a30db82a220281522a0879a3db436f1a582a30f98b6a0078152ae4abce0fc83da204832a02141e328a8ac506cc5be1238ac103ec2a21878812208a55a16f80fa0788e163598ac271840fb06c861e14180f9078c1b2204ab9207883e615d41e306c880a0a8861e2048822956ab8e16fab92078978e26590461c38dce36d90c22fd8e2a28d41b31878812ae4869213c84faad4aaee06c42a320482a2ae4836e10685550dbc3ee0db8472208880a13942a30db8472208880a0a883ee139c09233987b692d42a30db84f6106880a024a2120a8a4b5106c36e11c88222028092339a4b62fa83e20e0436f7d2836e03e861d0eace222e5410316f8102056436f202836e003ab8e5e990450dbc80a16f815a0248dd6363402f23c845600b435757683a90cfc89215c430b220887662f428735c84fa3e68fd105ac5b61a085ae1609d1904cc4e6ae44123292959d02fc70a1e1400f31287e6003a406017400f05a8dc61f985be02fa50e0db896237a800e187805e3a489b502fc50a04884fe049816a1f98c4aae48dea00380be278954a437866602d412313f850a04c8122085cce60174133142861e00487e6312816a8caab923cb8dea552a96a13a860e3b985c6600863a58d4123004816a95885be0488d2604ca8e6015819a03f833e3ba4133187801205aa56216f8122349813237187e6312830a1b686e20f683e23e795f603f83562918eea3898ab505ac7e631285be0f483e60fb82d20b682de2d4841a05aa692258a3fa37a8df225a85be4cf8f760dc8f2a95d8f4a0a18b621a88162085416b10685be1f983d22d482de0b483c60fb83e6312ab92049813214d8dea3f489ca13f8dde624970e4cf8f760dc8f2a6bca5760b1816a1a88ca62008ab914dcf923e786de3e48bf22fa813204987e616f861214d8ca605a89fa2e39af1184eb5a2a345373e485be37a89ca3ef8eea3838535106c50a16f87e60f48b520b48c4a106a692258a3fa37a8df213c99be0b682de25a83d293d8c720fb83e616fab924cf8f760dc8f2a95d8f4aa7086122d3940d2a3c7e63129caa13f837929dca0e4114a4b01d9ae20dd4a0f8fd8fe69e28e1a22e460b3608f75113c60e18297fe58c844e61345eb183837662c989634185e926ec85e25b498f25b885eae4496f68d9ac1255c86e25b4943600893f62f893321bab91237ce6236348af21a975221c97751d4d37a21c93cd166cd6634b459782f85828504567159a6e6165a165159e6e616685668424597160a0c515fc75222b859615f9f3122bebc27d64753aef9cbd152c54a7e99f6a1659cd1152c54a16b8da9152df5a1679cc9033c0cea68430f007ab9206c854a007ab92372830e58947231d487261c89e3d1d4cd927a6471f3d8a56d161cd5e62c428716f82860a64557155858678d86f27e045871bd8726789457b1819d91158ebceae485622cd87520fc85790aceb922cd87520acaba1) (ReplayFast.packedGroup 6 0x3c784da2cc902e025901a1ac80fa02084569828762070812a045813201d813a22a407701d811904ecaee2038ae258b82ca6224133754a1ba3ff800504ac0921f28aee22a880e1198a8a1284117015803603fe08a84d860683940fb00984ce015820e6f1804503cc0620098d72040809213f83d2133805600dab923db80f208384626f1823e01197a611b8efe19099c25d9a88222a40f30188f6e0248ce60098d7204083e20ef861e01585be020845623c94a203c825a5be8f1a3a491aa4068b7215a853103cc02613f8062133805616f89ae0a340972eb8a22a53406300984fa0158026018aaee0c34063ad48025017cd2e056405713c8027009805e024802703e80960099d1e0564027025801200d9af20f9803602580126bc80fa00980f218783f20f683ca06d84b2066815a03f80623ebab3e80980561d9876a40c903a8928eaa04e946a044dd9a15e9d95015c09603e8026004861e00d9af20fc83da0f281b612c819a018a02616f8ba23eb815a33982b601584be04c879e0e890263aa82ad018c15a16f87ea018a8e60158306044811695494263db8f1e375901a40b40ff02580f203e808205680360049af206684b206d83ca0f683f2187802616fab9201d811a1108faa1fa8062481a0269bf866e3db81f503cc036025801221940bf3ab99b5025d06202f80fa339802600d85beae4abce056839e88487ea025a57a3dba9762da8cca30f87421ba8abea188cbe1788ee24ac902e07790923d18366605808206c9af2092864e3c1822e05d409703eabce056a026009a2121fa906202f803616fab9203f880623aa39e20580f240b8eaa3a881a624ba64207d90163bd86661988096020806e04a8251069c0363be843e0c840f300980faaf3a2121fa80fe23a8816201815a02fab922f78c0203c81a6140ab5e1aa8f120f680820998095069c02603eabce88487ea03f88ea205880680980be00dab9224b81f60f686665d2808103fc02603eabce88487ea056839e41880be339803616f8ce204090324aca4663aa8ea23a68d1a2f78c021b7881603c88de17781a60fc892d03cc03699083220f6ab5d02fc3d20f980fa0098036ae49062af3815a8848f5e03c87ea205822a0d8892e0c886aa3c480be02040fb00d80fa09582e603f425703f9062206a52103fc026283803600480fa03f83ca0f6825611081b606685be3ea85c20f983f212c88661878f96339813223482a207ca3061b68d2a3cd84361db425700d801203e80fe0f983da0f2819a06d88661878172283813209588f10a8c97e33985be27f8ca60a2cfe63ba42570098a0e3e58ce616fab921de87660ad82a60158fca30180d226185ba06cd46a08d907e2dd83a5050cb6a00d85be2d88b5e256a25e26085f103ec506009406333985be1b691623468d2a34d8f363d181a5009c0fa018801200d85beae480263778dea37c8dc6187856e411a4063a490220508256213a5061a881b20f48849095c0360188012050802600380fa0e483c622c41b300d8062004802637a814203e90469018df2ae4a5061c041437b0886503ec062009806203e9d1e01880fa7b0806229d80fa09580160f881b2411861e175800e00485beae4846227088ee910828a37690263a48d8205082c69d4428b018861e29d9046003825611888ee910842e06c89c20f883be3e58ce6ae4a5222938c8e213a2ca2a5a4322df425701880fa06c85d6ae48b360ac958106cc062187890a0f483c60fb904633980fa16fab9206c8d1a34a8b723ca848e4088cae293884e7b08a9617d80b650382172c38b0a00641b309583c60fb904616f8b6a25f8ee903ec21600d806200480fe0f283f203e8c8e3248a4d03ec036018801203f81b203e425735a8f7506cc3ca0f983f212c85bea19848e3d9a51e3708bf625f8de641140fb018803600480fe56088d9018c0fa01883e60f6856103ec06200dab926bc934e30b825637480fa06c425700d806230c41b324b872213b872634e406309580620f683e60a24063af3825600dab9248881b20a88fb60aa831aae28062238829e1b2860e41d87aa086431bae485561ea83550aac25606c82a210eabcd0a8ebce00d8092884867d06cc0360959222ae482a20f483e21cd81b20aa42a300d91710a2c0362b2ab91095cf0e056859a411421b62b800e56440fb2898d7603e825506cc00e0d440fb9ae81b25c3403703e861e00d821a091ca76056421b086824600382a22258036145ab920a7828a006893655382be0c698be48798010c6cc26ae4885a25b86b66e1aaa61fd428b00d88960a88246003821a0a78516ae4885a0c69e5e25b907a42386b60a295c90c6c03622582a2091800e086829e145ab92216868a5539076567980a1ad828b1fd91c64428a51048c29eae4860e1a2828a41d812212585190a2c60e030421b091800e0a88036411821a9938971086c2461f780fa00d904623b860e091800e0a8889611c80120e3ab920868cd6a5a954a3cf8ee600684b624d989a))) (q (q (ReplayFast.packedGroup 6 0x2118566400802e09c82620f384a6075a94e2aaa50a2758052797891e24485821658a0682e4053003a03a62f8782a29402f0038051007c00e007805e5d581520519b6a00b405f003801e017a18a37a80726dd8092003815214e8e8201890c501cc00e017801e054853a3a090c68628dea024a7b6018c07229e83c22098a5d017c01e0039fba0f3805d011c152021401f00385fe37a8046266801e1e2833a3d48f8e059809240f88c5007c00e011806217f8e8267d8dea01d883e20e809240c8bea0078ca5022d46a08d90722bf4077003a2be0244047003806217f8dea01d833a20980960114077003806267d85fe01d808a02985ca01140a705987da06e408b01d8dea7d24077003804217f8076022800e17f892a011806237a809702491fa1a3800e273408b00385fe0188e26388854623d88f200385fe05999f601c87b20f5892501dc8265838929018c00e180805f141882d015d93663f4047003818500ecc82325839e2ec401f003801d00dc00e00040330039fb900bc0860f789a1007c3d62734013029a70d003c01e411801e00c803a0038a0e225861e00b860e00d963262c97fe3f7805600481220a788ca089919a01840273668e91004c032007803a28390de00b860e18780365ff98b23f796320e2800e0dd82f20068896004802616f9fde1f78df2371984e11390220398045015c01e00c802e183861e00d97fe62c8fde58c838a00e800e0dd82f20068a0e225801200985be1e89fde37c8dc6613902243780e6113804702d824e3b5848e17a4037007803200b860e187803a28388963e5800e339802616f885a017807600d8046a04829e447a2a6898925e43780567f7849a37c8dc6408808a6088c563f7a47220d98bd022c7a2371801e16fab921ac86f61bc831e9038d265538cca3ada2c5015c03a283889600c802e00d861e007860e01d800e017a8124479196011829e0e28f9600985beae497e68e9954e0ae8b6a30e8cca018871e9b586b21f7831e3ba8d2625f4047003801e183805e00d8076ae4874a1ea86b60488062974919100dc01e18389da12d402f00c861e00e8a0e00380260078486ae4885a23b829e00d802e553805601780760af87aa1ad80461ce4057303801e0098486ae4896e57486b60af8ba6368402f00d801e00c803a28388ee0a783921878f96003ab922da8cca00b897e022896e57487a61ad80564678061022c61e003ab92017805646780761ea86b601840770078411017c01eace4057444926e00780b6332891630e8392003802613385beae48c2698a9b8692285f60ae80e20fe871e8a580fa0508bf500dc032007803a28390de23b829e0e4861e225800e3ed8026133803616fab92216801a0158c3a332802e9b580b619d805e08697fe23287aa018919246991be433a36a1d587f62f0863618c867a897816e25e40630098486ae4885a1cf873a3cf8c45017c01e006800e216896e41e95ca144805b37c98fd015c01e006829e0098486ae4868a25b9e5e41e86b65728da2011c2be306919e4449b8500ec01e0564033018801300780260048d7e017401f5ea802600c8012015801e35f889e102803616fab92363abce20185e500cc02601884ce015803616f809637a80920118392acfa02600e8076022805a3c68d7226ca3262b394d60408c7a03c902e22583fa1fa846e2f78e96028a6ce02f803237b80da045405b018809601d802613380560168efe0a640db2168cfe5d98cf61b0907e422995e64f8336977405b0188dea0248eaa025804600e8076022ab3e1878026133805616f808254e99aa4588059022c3920248ce600984ce0158d8695c85fa3db8b3240b80da5c5862501dc4fe009403b00984fe0188dea02480261878096011ab3e8db86d600e8f6e04a80a20228f8625999aa0ba8302133a26a01d90fe081412b13e802501dc02616fa4fe40b805b7f7901900ec06237a80460228082025861e8db8cce024ab3e00984ce0158c5e0b787ea11b803a0a540470188dea0258026133805600d805a3328046979812a020a026080807504ac05a332802601884ce011a5e6025819501dc1b254e84d604440470188dea024809600984ce13f89b201d8bde40b8efe2d280460204077016802637ba2f60188dea02484ce02589b28c98d7201d806e16fa6ce17ea97640b8f463bf825242e405b01880267f7806237a807667081aa3db80920258026133848600d85beae4885a13f805a3bf8c7a26c861603ca326a7e806e4268d4a11b8c9e9168745016c02613380562d28059025cdea00980621338092025845e1148082011836e03cc02613f902e13e80f1011c02613f80563bf8eaa080804503ccbde0de409780980620248ce60098d7204084fe0f883be0f4861e133805616f80f22af809695ca95e95ea9762cc902e3d18efe03e8082115828e23c8162136a83a0c484fa1e5409701880920f883d203c8abe339802635c810213f83be18784ce3b2805616fa94e8b7a2da13e8a029798c0a) (ReplayFast.packedGroup 6 0x977925e499a2a6482a81226a963e03b845602d415f65190760d7412741185f6057a2120a7ab920568c3a3108c4a30280360499e5e21e81620af9b86441a2620c598fe4238325058d5d2572415fae4815a30e8c4200d89ba25089562f888ce0f698b1049c15a30e8c423128c0a0588029045cc7e328812902fc0b611881c619d9fbe7da825e76b407300a803601c80be030c9562ff40bf01c904609180be03088ce0568c4a00a85f601a98b26028b06045963e23b81ea8ce845249183020a78c3604f86b699e837e90189e2142a115045d80a0e298b23a18cba0568c4a4118f960918896977a61a9cd925e0bb82fa433829e93984c66238f3e35a8ad2629985902fc15a411a5223288c7e03088ce01c992600a824622585f6049815e06c8116086845e05c80b62d69eb206390765ff9632620838a02f418f091889662c934a4af963d057c15a411806a00d82baae4895662c934a4fd8dda616412705690461b48072091806a04982d20b688f207c9245049e52231f86d206c88f1030c07200a8246056904601a8036ae489560a982c662c963e02d82e223c40730568c4a4118f966d2806a3fb980e0e780722da8b3233282de387812238e8eb2a99407317d80c21a180b6411a2120a790de09188ea233807262ca3c658f4073437802a17d80c202d86761a1839e411815a3e5980e3a1a2120a7824623a8fee649889600d9002401907658c81c636581263ab815e0638656145807203e418f2c09179057e2062a99e15049da4203d8b5a3dda205030d0460568f96603a2123fb8c4a64985f601a8036117837a0e78d96ae4813e901818e2439cea278933e35a81261f58ed203e8ebaa768a7e01e84f2220836680e835e1c4a05d00ad0460568f9617d824600a80c2409815e600a21223a90de5ef96360be83e1057c93e00d40c300d90460568f96030402b411815a3e5803600a80c3603894100ad046091902600685f605680c200a8afa0f940c3250803500ac15a94896ea00d98be40185f60068cb20918896339a21223a80c25ef96360fb80b6057893691c925e498839e8a992168d6a6ca31a81c22858a1e05c82aa9238b3200a415f17d815a94896ea88497be09188ea58d83ee02d80c201a803631287e6aec812694aa40673a82fe98bab920c2839e3b1819205780f90fbc01a056985e30783e737c9851030e2125ef96ea3ac9636006815a01a8ce603080b6118a3c60e78c4a62682de38e40c300d815a01aa2125ef8eb262f90064008f96339839e11780c22da8cca66199263ada2050f8d886111a6110f6cad21cc95010f4c15a3f180010f3cc2658f82f2ac543cb2de8246225803614f829e239ab3e26e894225585190e9c93641d8167574959d04fc7e6056400305687e6056824601aab92000992605984fa1418dde37183a64084003ae483ca09187a204f80020f3816713e8506059882604c43cf09188960f3803504feb920f28246225815a00d806a1e88d6634b852204f83cf26e809612c98b2567980a58fab7e040413f3e58ce63fb980e04f88ba14184fa956882620a816d0f2c15a00d90024019fc63598d2e649ab9213e87de7c581661ca9e3641486d50d8c9562504163233816241da5f6564416325498b103cc16203c8fee0d8400f00387590f1c00e124433f003833d0efc00e16543af00389050e9c00e319409f003809d051c00e051416b00381690e3c00e29743830038c610dec00e2f243770038dad0dcc00e246436f0038bd50d9c00e0eb4363003862d0d5c00e196435300386990cec00e1ae410700381050cdc00e290432b00389dd0c8c00e1b1431f00389d1088c00e088431b00390bd0c4c00e39f430f00386ad0c1c00e12b42e700389910b3c00e392418300381810b1c00e39442b30038e4107ec00e07e42af003869d0aac00e35542a700384590a8c00e3344297003849d09cc00e343426b0039115099c00e09a42630039411095c00e122425300391f9092c00e97b4237003a70508bc00eada422b0039e2d02bc00e02b42270038601086c00ea7541f70038da5077c00ea6741bf003a81506ec00e91541b3003a8c106ac00e69c41a70039b09065c00e6da4187003a71105dc00e2e0416f00385ed059c00e7de4163003a3e1054c00e8aa41430038d4d04ec00e17f4133003975504ac00e10041230038405045c00e0ff410300383f503ec00e21440f30038841039cb1e73840e327b9c25036c00e2e640bf2bd9f2d029c52677a40970038392438408700383f69a586c501dcfe6596407335a8241018c00e018abba15f40630038062457abba06f4063003abba152405f3be902d014c00e404402f00389060b340030038002411802e3fb805d00bc15a00b82464118f96014902d017c05e22b402f003802e122aaee5d5402f05690463e5902e00babb9017c00e000886225b4053388889a209a55a056806a3ba402f003802e12284f217f402f003802e09b84f27ee402f00381ae17d9046091815a4098ce60009756)) (q (ReplayFast.packedGroup 6 0x4038072118a3923a3a4ee006984e58c98823de90dd01cd04609180220ce88ee02d8e6a0a7a4ee6138dfe564404b008804a03a807201e409b00d8362ae4407b411806a371902101cc04a411824600d8e86409807201e80be0c3907a0269952263824622590460089082437839e884893a59c81d20a7a62e9b28bba03e409b41182464098022333806a00d8eb202e809a8fb40bf01e8072411824640980220128cce01a803662c80be3ac80ba8fbab920e7895502fc0220128522043407b01c90460919026008804a03a8cce3cf8f963399076423807a58f80960ce839210b80b60c88b1e0ae989293ba3ee5538c3aa42407b01c908e41d90460919026008804a14880ea12c8cce3e5889601a8036103874e602807a4d289e63ac8ed602e824223c8f62ae488ce356816631289b6171829262984ea2998012943407b4239076103904609190263a1889643d80b601e959e0f390dd01ec022333806a312845e041813e0aa8f4901cc03601c98be263801a00890821d384b501cc01a41f8036008807a01c84b501ec036420894101cc74e250404b00884b23339046339824601a804a948807a01c8b9e0e68c9e8c98eb5029c0220ac84b642389d901ec4b233383223258c9e18a813a13c825501cc4b2012a52233380720e689e603d8cad01cc7fa3608f7626f9a41012cfe6081821a2e7860900adafe23a83aa08d4023411815a17d812664980222b3821602d8072012802a37c8781012eb92411815a3e5806a00d837226e887a21d8fee884980e0e780d63ab8eb20298f3e02f888e01282aa32a8cca98ba68e79780fa0f2807a3b1816102fcf3e411803626ea2120a7839e0568f96603887a0dc8ce601a845e05882f602f83d63ad8a3e79740bf411803626ea2120a782f60e7815a3e5980e21d8372339806a38e8e5e7978caa8cd40a7411815a3e5806a3f485060a1822501cc0220568df205f405b411815a3e580023f440230168072411815a04999263e585f601a8036ae489ba21da21260380a602f814a00880d6012888e42aa62e0b68c760cd90ba0a4807a0d3834a3f64023056a602008414b008805a117819d02fd0460568f9601687e672a40a700d8072ae489ba0e790460568f966038fee0168ce601a9a4203d80a672a8002008845e2d640a73dd98920de8cca0b781d6048405b01c9046091803601688ea263405b01680a601c405b17d812601c80be006907a59c8162437805a44891264429226a3e99520529e5e85bab91016d046884829e43785f6049815a01c80be006907a59c81626f49952ae4814a79785d2016414b411815a3e58b6a332998600840c30a0822502fd0460568f963398246225806a32c907e42383a612da4720bc925e8a98416a04838625ba212437980e0a7841e052934901cc24622585f601c80be62c959e32c814e60280c211a963d030eb9202f85f662c8cb201c959e411815a0498ce6091806a23b83920a7815e36580c1057eb9202f814e602904609188ee0a786b601c849600a815a649a5223268fe61b6815e0f480220968456648415f85d8ece85e415356798b258f838a251414f17d80be62c8cb201c959e00a8126411815a3e58ce6091889601aa21223a90de603839e0a783ce623814b3acab92030e472499910a309894a6e1954e0ae8e3902fc07200a904605699263e58ce60918036401907656480c23fba21223a90de603839e58cab9202f88820089ec2035825601e8ac62cc8651030c02a0308035029c98e00d409b0e7898d008d046056806a008a5223fa8289008c0221368022138814e0e08175008c15a3779046056992600d8022829819281d84f27f385068208712ae440234118246409815a04999263e58ce601a809a008835204e81327b0850a0298152057814a42d9a762349559057dfbe7c39bea7d0852676a4153118801606d819a0f783ba10b823217c83ea32940a705690466498132142824601c87e60dca02e86e81527e3a0de00580a5008c14e4118246056812664985f601a8e2205d850a86282e67b080b600880721f98dc637c8372901a1ba0549d522fd9f8e3d88a1208480162579e0d008d0460538e2205d815a649a18a0b985f600881020998cca99190b9008d04609190260538e2205d815a649a18a0b99ec2339803611888ea10a8ec246d80222cc87d637c898e411815a64985f600a88ce05795a6063a1fd05dd0460569926091822608881f205d88ea03584627d9414f411815a6498036197830e162822600a90de035867602d409b4118246409815a04999263e58ce601a84f207c81ea095809a097814e0b490dd053c2560f7a1626c683be12981d605380d62aa85f2118425f411815a649825d0b4d04605699261818192841425f7ef81927d941f305680721f9830e0dca12907ad04605684ba01a866a3b581ea13e848d07ad046056992613c85f694281ea87fa1620c3802a37c815d07ac5f6064a15a2849d31064c30e3b98029063c2462258e3662c980a567985a) (ReplayFast.packedGroup 6 0x49e12572400700d8002ae4887a37a85be0118076809830e0eb8372008a12623a811a012999a21788763b280b6013993200284b25819d2a001a12d013c0b621e8876015803211785da5728b22654404b0e7887a21d908a013993e107995e3c885da012407700d8002ae4885e21e982e4228425019ca0a00d8002ae4885e21e8dea019402300d8002ae4885e21e8a0a37a8022019e2122e19839008c0022828dea339804600dab9221d85be1fa836a0d6845e11480320088b6aa32a93e3328cbe95ea9763ca80763968f4624e8065008c00237a804600dab9221d85be3db802209c8b3e58184b202190fe0894023046803621e8002008908a2218d1664f985e5cd402321e999a64c99722ba80563c88021017d7a600040470118036000ab9221d83ae0dc830e7479f567d787667d486fa13e9ef5011c036000ab9221d83720c3804674784fa7d5402f00085be00b8695011c036000ab9221d830e7479ef61cb872a1be9f72788a62e7d4403b0068f8500cc05a020402f33282de30fa56a0dd401f60286225bc401b7cf803a00c801e0068ca23278c8a3258c8222880460e788fa00b832900ec0320068c8a07f8ace7cf803a0304033007801a2969f3e0e4839e00b88fa0cf401f007801a00d839e029401f007801a328803235e8e563a5805d00cc01e0068ca23228c96320803207f8f0640d8bc604e8d8a1854033026801a0ee9f3e00c409b0068c8a3258c82011401f0068ca23278c8a3258c820078e563a68e2e2ec801e3958e9a0068ca23278e2e3228c96320883a20c80f1007c01a007809a296831e04c409b7cf816d007cca23228c9632083b1006df3e027801e0068f0e026401f027801a7cf801d029c87e1d4401f3c3801d027df3e006813a3a0834600682260368b3e28e87fa048409b06f82260278a2d007c16e00d80a63488d3d006c1ae7cf8a5a0078d8200680de2e78099037ca5a007801a3608f2a3dd401b296801a2da80e2037801e37ba549037c01a03780e32da817a43f40df296814609b836d006ca5a28c8a568fb8ca67cf81960069f3eae48cea080803621d946a68785a6683409b0268dea3da40db1aa801d030c3c606140bb7e3a1b60059de902dc0ba02d805a615906e61640bf49189a606c81ee3b140bb02d908a41f800237a990902dc05a1b0984d02bc1b630440a708980360298ff234f40a711f8db6405409b3cd8f2a0e3407b035845e0a64073155818a0cb8b4101acd3e00d40635fe886e628405b37a8001006c26e06a400b103820e002972607190863ed993260b95ca006893a414835a3e182de0808f6e5e19df1002c0ee5c981c600240573ed805621e885e60b839e0164057280887a01887c201a98fe01595ca24782f24f281c65c9406b21e908a018d99a575990a32c87be890405b28081de65c999a63f8aea0eb8b862ac97265f79232071a2a69b2404b280840e0b2846264281de0f69981008c20e654891e072820277640130ae86fe1ca801221e88760408732117802224e804a56f95ca56b8ad205e95a9012c2ba24e831a040821a0af99725998db20b2998200099723b28b42948971a1078889008c87a217981e0af85a1004c01221d8cca396887a21781220e4821a16f94b2008983a60b8182271961e3e582e2ab1402321d8cca396887a21781220e4961e04082ca60b401321d8cca396887a21781220e4961e0e581027b0982e0b2983aa17a56e8b5801237c88768bd88a600040132479ff1000c15a00090463e5802200dab9221d886a220908260398b258f80a6013abba0188552036400300087a2ae4802201280122ea8246225803624e832226e809a0e4851a1f9959d000eb92000802201280122ea90463e5824601a8fd272a80ae31090fe12684da13f8cce12c800e050825a0374003004804a411800208aab91004c04a4118072000805a3108c3a0048c4a01a802212c824a08b8ca214880ea8c98bf6956ab92a5f826101cc2ba012802202d835a37c807a02e939623395a601c40bb008806a41180b637c83b612c8cce0048b6a25f80ba34a88b901ec07a02d83b600884b2333804a411824601a8be636780ba02f80ea35ca73a0308a6902fcd9e2f98cce3e58ce613e8e92408850603886a605b40bb3398d6e13e8e921418a2e089407b02d835a0ed802212c8cce0ae804a4118f9601a803601e80122da92ce25fab9226e88ba6038f42690407b008939679795a601e40b70ae804a4118f960088fd28b19caa2f68c0a310801212c8072797807b01e907e079407b0c380223339046091816201e833a23b843202da73a437829e38ca636440910e44290ce4aa926602e80e697740bb008801a63f8b1a3a28eee944995101ec1620dc8022118a39201e801a63f96726548ae60bca3aa25d910a92681d2437407b0dc8246225908e02984b65ab983501cc2462258022233807262f98b2567985a2c4a4ee9779266482910a0cc80ee02d833a02981526024073008803640290022e2923248f90ce))))) (q (q (ReplayFast.packedGroup 6 0x19c012282804293280020188dd6001805a8098012282800216fab920228f6a46a980a63197c60a886b61eba17a84384da7cd40432828002004803a018806623b8026001805a809ab92022941e45886d691086da63197c60108356a538d361eb855a5d980fd019c48201e40636bf8856094a4ba4288eaa66aa631009c03a28280020ce8f8600988ea094806292e402700e84b2000960608983920c880a209581fa33380962828ce646d81f629c8cee363896a0388b9210b80262cc403b282803600e805234f403b00d8a0a0198006016a02600a800200e800e011804e0158d3e017c092074802a0168a0a884806e37897c1013c672884804d00ec036282806600e805d019c306029405f001809200a8032016a02619981c628280360809d9a0b28d52031988a884804627da5c65f0403b001809200a8032016a02619981c628280023aa8f2202d8c1e1f1804600bc03a2798b2a9219cf100ac05a00a800602298b100ac00600b8a0a00093b20248dd600a402f0168a0a000a026884840e00b807223582fa01a80064ec98ae0138f82019805d01ac0060168a0a884802e01c800200c98ae020806a017408301698ae4ec8a0a884802e01c80028098032971911e898879201180826258a0a0008eaa3fb8ce60e78b3227c8dd61fb4083305809d019c05a000a0260748dee02d8c2a019800e01140731b997b9017c0726204013017801200bc00662c4013001805e0168a0a000802e809a212004803202098c65f18c2261780461e4806a623405f0168036017906e1b3801200c805e41f808200d900a0168a0a000802e809a21241b97c2971a2a6497927202d81c64f0874e3c8804627d9889017c05e0018083282800200b80120249afe09488ea92e8eaa018de7698c405f282802e01890720048032017a2125ee80021e4988201ac54e027405f282802e884806241c97ba0be87a2016800280988d63e0801200ca5c644891ae1d7839e447a26200d805eae486fe8f7989637b81dd017ca0a00ba2120174063016800662b402f001806a0168a0a00d800234f802e1fa8296132402f00d8d3e0008a0a016806a0269d1eae498b263193ce004850e1f4845249182a6025802e0a58062011808202a84fa09a40ab11493ce06680aa26980be3b18c7e95540ab05c988e286809f37b80b5020ceaa40699aa458406b016800601a97fe01f980901ac00601a80121e88082118801a0248a0a04581020ae809a62c803e8e9409b0168089020c006020809301687f258f4083001806a00480320168a0a00d8002ae4808a02380826318fae1ff8116a79a02640b86960718eaa0809db5023c05aae4800602298c658f97c646c9809022c006ae4803621b97fe01fd06e601406b2828036000806a23c85be34f807901ac00201a819a747807d021c05a00dab92001808101fca0a25c805a809801200d8002ae4800601f80832bb886e350407f16f804a1dd807b0a58d8d012c3a23aa82020228111006c05a22a4013001805a0008a0a012800e01180361aa801a8848672809a37a00480562b58cb2ae4807a41b886e601407b602963e4a887da5674013282804a00da212004404b00d804a0018012001800228280361aa801a0128672016807a035ab921fa845e2c982c62ed8102011806202d82ba6ff805501ec0360128d3d01dd80621c98c501cd072653404b0018049003cb46003404b0008a0a01680361aa801a428804e809804a015806e5f0963a6f482b207489f6011406f0168a0a428800200d86aa006804e015a0260e7906e30885865f1963e06e8f820be88d6074804601980b6068959e27daa7d019c97644b4057623906e622404b0008a0a00d86aa00690a2013804a620404f1aa8eaa2ce8c6e3c68bfa929863d012d7ba016a02658c88d6074a6ca016a026074803662c91264898bbe00086aa143805a03587ea117807a2c9a6822b380468ed80b5011c06e011993241c992d011d08a7bb40230f78fee6bf920223aa6dd006c30602980d607e401362c89325ff400f1aa81ae003801205b82260c4a4860d040130068311003c00e2d18001003c1ae004800e0088a69004c04a7b081ae0048256011828e3338a6e07f812a11789ee27a8c86048824e09d80aa36280e211d833a46d88be08282ea03280d22e481da701a1520244013004804b0068001011c476047808e11d8cce06b812a048827e01196d629a8a6e27b812e0428f0a43f404733381ae04a827a0958122008c89e004d606000400b05581e1001c036000ab9221d9d1e019830e0eb8372008a1260118036000ab9221e887601d800602495da23f807e10c842e1158452773803214d81ce0bd800a41999663e1818a3798cb28b080b5002c53600c803621d8092069887a0dc830e00099523e182d637980b603b80727068c3a332969604d898a705400701d80660c383ae0dc8022849804600d8002ae4887a21d85be37a88ea809811a012999a5f780063c899520749bd27739122605910a035845e) (ReplayFast.packedGroup 5 0xc805a00380126228af280981ce282a2125f088d6971a3c643d89f633d8e860118b6a332980e1d388b60b34017000800a28280160149d1d005c05a0228005004c0022828eaa00a800641f800e016800a80986aa00c865e00d9d1e01d9afe8938792024889601181c608e4007003805a00198c5003c00200286aa00c802a0048a0a41b908a00380166238af20068fae6d1842208f80b22d58efa3c1816a747401b009802a422805a0048002002800e00586aa00c906e6238af2282802e006a02607385be19797c61ee82f60078046333803a02d8b3e02e88962308d8e237980a3448d1a008894d00ee3ca43a987d007c02a422805a000800a00586aa00c906e623a0260738c22007402700a908a0168012000800a00380161aa803241b988e2bc8a0a00b801a80981ceacf97c61ee8f820bd9a667e38bce02d80262cf804500bd08a11482a64918cf600b82baa79a4ed00bc2c2040401700a906e4228a0a00380023aa84225f18c22002805a00b845200687ba00e80463a980161e3403b0bd800200286aa00c865e00a8a0a32ca2c202d9d1e71c81c21f1402f0038a0a0008eaa6bf842200a908a41b805a00286aa00c803600b804632c8026070924671ca25200687ba02d82ee8b0402f34f8095009c02a308800200286aa00c801f19787c6747400f00a8c22422906e0168002002a0261aa80322828d4202481c60038eaa00b8046775985e5ed9809003c6aa00c82026238af23c59da9002c006016a02600a8a0a000803a009809200282ca4f0800e00c81c6007a2121d397c2011985e9718c1e27d80b63c89889007c00a0098085003c092016a02600a8a0a0038001002c0060098092016a02600a8a0a000800a07e803e003c00e0138056011805e07489f696f807e007403f002811607e8006009809200e805a00a8a0a000803200fa2121d3804100fc29600f8d8e2a88e863aa90f6015400b0018026024803a016a02600a8a0a339800212c80d606681b601180320718b0a018a21225c8296012847a12f84c20338d8e2e88d2602b8e926819daa1df82b6a7e800a0f04063001802600e80d612c804300a805a01180322c2809280981c60048a0a339803616fab920238fee0e7804211b87161c6837a93b8cf5010dda27e3821e0808a9a2cc4027001805a8098a0a000802601880420198d1a34a8d4634d8fe63e8a39e3d1902e0048a0a93283920168ce6000ab92022869660298c65f1988e0aba8ba1ad87ae7778031)) (ReplayFast.packedGroup 1 0x5a001808a00a800641f8016024800200286aa)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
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
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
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
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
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
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z713:=zu 13 1 [15,29,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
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
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z814:=zu 15 1 [13,11,7] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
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
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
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
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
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
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1448:=zu 27 1 [26,19,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1459:=zu 27 1 [19,11,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1504:=zu 28 1 [30,24,12] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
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
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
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
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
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
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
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
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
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
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2452:=zu 47 0 [43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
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
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2964:=zu 57 0 [61,49,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  intro h16 h64 h78 h84 h87 h90 h96 h112 h116 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u52 := (R u116 (m.sepC 51 (by decide)) 116)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32924 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u64 (zu 61 0 [63,57,29] (by decide)) 64),(zp false [17,23,39] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u78 Z721 78),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1490,(R (zp true [28,31,55] [] 0 0 (by decide)) u96 96),Z1490,Z1490⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,18,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨(R Z167 u20 20),(zb 11 0 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),(R Z167 u20 20)⟩,⟨(R u84 Z1032 84),(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1627,(R (zp true [35,47,62] [] 0 0 (by decide)) u112 112),Z1627,Z1627⟩,⟨bk49.1.1.2.1.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R Z350 u87 87),(zb 33 5 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),(R Z350 u87 87)⟩,⟨Z1147,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1147,Z1147⟩,⟨Z1943,(zp false [5,57] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,29,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1314,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u87 87) u126 126),Z1314,Z1314⟩,⟨Z2062,(zp false [20,57] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨(R u116 Z2873 116),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(R u64 (zu 63 0 [62,61,59] (by decide)) 64),(zp false [17,29,33] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z773,(R (R (zp true [47,61] [16] 1 0 (by decide)) u112 112) u126 126),Z773,Z773⟩,⟨Z1513,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1513,Z1513⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 17 4 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1078,(zp true [11,14,59] [] 0 0 (by decide)),Z1078,Z1078⟩,⟨Z1754,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),Z1754,Z1754⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,24,29] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z380,(zb 42 0 (by decide)),Z380,Z380⟩,⟨Z1164,(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),Z1164,Z1164⟩,⟨Z1982,(zp false [9,29] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨Z2754,(zp false [9,17,24] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨(R Z591 u16 16),(R (R (zp true [22,47] [32] 0 1 (by decide)) u87 87) u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1330,(R (R (zp true [25,26,31] [] 0 0 (by decide)) u90 90) u96 96),Z1330,Z1330⟩,⟨Z2088,(zp false [24,57] [46] 0 1 (by decide)),Z2088,Z2088⟩,⟨Z2953,(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),Z2953,Z2953⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R u64 (zu 63 0 [59,55,47] (by decide)) 64),(zp false [18,27,39] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,22,47] [] 0 0 (by decide)) u87 87) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1537,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u96 96) u112 112),Z1537,Z1537⟩,⟨bk109.1.2.2.1.2,(zp false [5,6,29] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨(R Z271 u14 14),(zb 23 1 (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),(R Z271 u14 14)⟩,⟨Z1104,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1104,Z1104⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [41,59,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.1,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z399,(zb 53 0 (by decide)),Z399,Z399⟩,⟨Z1217,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z1217,Z1217⟩,⟨Z2017,(zp false [17,20] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2786 u126 126),(zp false [9,20,57] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z617,(zp true [28,35] [32] 0 1 (by decide)),Z617,Z617⟩,⟨Z1398,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z1398,Z1398⟩,⟨Z2176,(zp false [3,5,6] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 3 2 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R u84 Z971 84),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1583,(R (zp true [31,55,62] [] 0 0 (by decide)) u96 96),Z1583,Z1583⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩⟩,⟨⟨Z300,(zb 28 1 (by decide)),(zp false [27,53,57] [] 0 0 (by decide)),Z300⟩,⟨Z1127,(R (zp true [11,47,55] [] 0 0 (by decide)) u112 112),Z1127,Z1127⟩,⟨Z1876,(zp false [3,39] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨(R u116 Z2662 116),(zp false [6,18,53] [] 0 0 (by decide)),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨(R Z480 u14 14),(m.conC 0 (by decide)),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1276,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u87 87) u90 90) u126 126),Z1276,Z1276⟩,⟨Z2046,(zp false [18,20] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨(R Z2838 u87 87),(zp false [9,27,57] [] 0 0 (by decide)),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u78 Z702 78),(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1426,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1426,Z1426⟩,⟨bk43.1.2.1.2.2.2,(zp false [3,9,29] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u116 Z3092 116),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zl 61 0 [60,57,53,45,29] (by decide)),(zp false [17,24,29] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R Z746 u16 16),(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1497,(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),Z1497,Z1497⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z175 84),(zb 11 4 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),(R u84 Z175 84)⟩,⟨(R u84 Z1036 84),(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨(R u64 Z1634 64),(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.1.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨Z354,(zb 37 0 (by decide)),Z354,Z354⟩,⟨Z1152,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1152,Z1152⟩,⟨Z1962,(zp false [6,20] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.1.1.2.1,(zp false [6,53,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1318,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u87 87) u126 126),Z1318,Z1318⟩,⟨Z2066,(zp false [23,29] [46] 0 1 (by decide)),Z2066,Z2066⟩,⟨Z2882,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z2882,Z2882⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R u64 (zu 63 0 [62,59,55] (by decide)) 64),(zp false [17,29,57] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R u78 Z804 78),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1517,(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),Z1517,Z1517⟩,⟨bk45.1.2.2.2.1,(zp false [3,29,57] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 18 2 (by decide)),(zp false [23,30,53] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨(R Z1091 u87 87),(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1772,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1772,Z1772⟩,⟨Z2522,(zp false [5,27,39] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z384,(zb 44 0 (by decide)),Z384,Z384⟩,⟨Z1168,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1168,Z1168⟩,⟨Z1986,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),Z1986,Z1986⟩,⟨Z2760,(zp false [9,17,33] [] 0 0 (by decide)),Z2760,Z2760⟩⟩,⟨⟨Z597,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),Z597,Z597⟩,⟨Z1365,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u90 90) u96 96),Z1365,Z1365⟩,⟨(R Z2097 u112 112),(zp false [27,53] [40] 1 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2964,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2964,Z2964⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 0 0 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R Z906 u20 20),(R (R (zp true [7,25,31] [] 0 0 (by decide)) u90 90) u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨bk109.1.2.2.1.1,(zp false [5,9,20] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z276,(zb 25 0 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),Z276⟩,⟨Z1108,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1108,Z1108⟩,⟨Z1837,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u112 112) u126 126),Z1837,Z1837⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z403,(zb 53 4 (by decide)),Z403,Z403⟩,⟨(R Z1224 u20 20),(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2022,(zp false [17,24] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨Z2809,(zp false [9,23,39] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1409,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u90 90) u112 112),Z1409,Z1409⟩,⟨Z2196,(zp false [3,5,39] [] 0 0 (by decide)),Z2196,Z2196⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 5 1 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R u84 Z1017 84),(R (zp true [7,31,62] [] 0 0 (by decide)) u96 96),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1588,(zp true [35,37,38] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z320,(zb 29 0 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z320⟩,⟨Z1131,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1131,Z1131⟩,⟨(R u116 Z1882 116),(zp false [5,17] [40] 1 0 (by decide)),(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨(R u116 Z2666 116),(zp false [6,23,29] [] 0 0 (by decide)),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨(R u78 Z486 78),(zb 61 4 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1299,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u96 96),Z1299,Z1299⟩,⟨Z2050,(zp false [20,23] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2843,(zp false [9,29,54] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z709 78),(R (R (zp true [31,61] [32] 0 0 (by decide)) u96 96) u126 126),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R Z1435 u20 20),(R (zp true [26,38,61] [] 0 0 (by decide)) u126 126),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3101 u128 128),(zp false [17,20,23] [] 0 0 (by decide)),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zu 62 1 [60,58,30] (by decide)),(zp false [17,24,54] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z750,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z750,Z750⟩,⟨Z1501,(zp true [28,41,62] [] 0 0 (by decide)),Z1501,Z1501⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,23,30] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨(R u84 Z181 84),(zb 14 2 (by decide)),(zp false [23,27,29] [] 0 0 (by decide)),(R u84 Z181 84)⟩,⟨Z1057,(zp true [7,55,59] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨(R u64 Z1643 64),(R (zp true [37,41,47] [] 0 0 (by decide)) u112 112),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.1.1.1.2.1,(zp false [5,20,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z360,(zb 38 2 (by decide)),Z360,Z360⟩,⟨Z1156,(zp true [14,28,62] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨Z1970,(zp false [6,57] [40] 1 0 (by decide)),Z1970,Z1970⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z559,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),Z559,Z559⟩,⟨Z1322,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u112 112),Z1322,Z1322⟩,⟨Z2072,(zp false [23,53] [46] 0 1 (by decide)),Z2072,Z2072⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R u64 (zu 63 0 [62,55,31] (by decide)) 64),(zp false [17,39,53] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R (R Z828 u96 96) u112 112),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1521,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z1521,Z1521⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 20 1 (by decide)),(zp false [23,39,53] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1096,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1096,Z1096⟩,⟨Z1779,(zp true [38,59,62] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z390,(zb 47 1 (by decide)),Z390,Z390⟩,⟨Z1203,(zp true [14,41,59] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨Z1990,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z1990,Z1990⟩,⟨Z2772,(zp false [9,18,29] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z605,(R (R (zp true [25,47] [32] 0 1 (by decide)) u90 90) u112 112),Z605,Z605⟩,⟨Z1385,(R (R (zp true [25,31,38] [] 0 0 (by decide)) u90 90) u96 96),Z1385,Z1385⟩,⟨(R Z2101 u112 112),(zp false [29,39] [40] 1 0 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2975,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z2975,Z2975⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.conC 3 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R Z934 u90 90),(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1575,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u96 96) u126 126),Z1575,Z1575⟩,⟨bk109.2.1.2.1.1,(zp false [5,9,29] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨(R u78 Z284 78),(zb 25 5 (by decide)),(zp false [27,29,33] [] 0 0 (by decide)),(R u78 Z284 78)⟩,⟨Z1112,(R (zp true [11,31,62] [] 0 0 (by decide)) u96 96),Z1112,Z1112⟩,⟨Z1859,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u112 112) u126 126),Z1859,Z1859⟩,⟨(R u116 bk113.2.1.2.1.1 116),(R (zp false [6,15,27] [] 0 0 (by decide)) u16 16),(R u116 bk113.2.1.2.1.1 116),(R u116 bk113.2.1.2.1.1 116)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(m.conC 3 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u84 Z1240 84),(R (zp true [21,47,55] [] 0 0 (by decide)) u112 112),(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2029,(zp false [17,29] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨Z2818,(zp false [9,24,29] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1413,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),Z1413,Z1413⟩,⟨Z2202,(zp false [3,6,20] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨bk107.2.2.2.1.1,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z141,(zb 6 0 (by decide)),(zp false [20,27,53] [] 0 0 (by decide)),Z141⟩,⟨(R u116 (R u84 Z1022 84) 116),(zp true [7,35,55] [] 0 0 (by decide)),(R u116 (R u84 Z1022 84) 116),(R u116 (R u84 Z1022 84) 116)⟩,⟨Z1610,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),Z1610,Z1610⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,17,24] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z331,(zb 31 1 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z331⟩,⟨Z1138,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1138,Z1138⟩,⟨bk45.1.2.1.1.1,(zp false [5,23] [40] 1 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R u116 (R u84 Z2670 84) 116),(zp false [6,24,29] [] 0 0 (by decide)),(R u116 (R u84 Z2670 84) 116),(R u116 (R u84 Z2670 84) 116)⟩⟩,⟨⟨Z500,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),Z500,Z500⟩,⟨(R Z1305 u90 90),(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2054,(zp false [20,29] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨(R u64 Z2854 64),(zp false [9,39,53] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨(R u78 Z713 78),(zp true [35,38] [32] 0 1 (by decide)),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨Z1449,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1449,Z1449⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,20,30] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128),(zp false [17,27,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z758,(R (zp true [47,55] [32] 0 0 (by decide)) u112 112),Z758,Z758⟩,⟨Z1506,(R (zp true [28,47,62] [] 0 0 (by decide)) u112 112),Z1506,Z1506⟩,⟨bk43.2.2.1.1.1,(zp false [3,24,57] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨(R u84 Z187 84),(zb 17 0 (by decide)),(zp false [23,27,54] [] 0 0 (by decide)),(R u84 Z187 84)⟩,⟨Z1067,(zp true [7,59,62] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.1,(zp false [5,23,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z369,(zb 41 0 (by decide)),Z369,Z369⟩,⟨Z1160,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1160,Z1160⟩,⟨Z1976,(zp false [9,17] [46] 0 1 (by decide)),Z1976,Z1976⟩,⟨Z2734,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1326,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u126 126),Z1326,Z1326⟩,⟨Z2081,(zp false [24,29] [40] 1 0 (by decide)),Z2081,Z2081⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R u64 (zu 63 0 [61,59,31] (by decide)) 64),(zp false [18,23,29] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,14,59] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1528,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z1528,Z1528⟩,⟨(R u45 Z2312 45),(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z247,(zb 22 0 (by decide)),(zp false [24,27,39] [] 0 0 (by decide)),Z247⟩,⟨Z1100,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z1100,Z1100⟩,⟨Z1784,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1784,Z1784⟩,⟨(R u116 bk113.1.2.1.2.2.1 116),(zp false [5,29,57] [] 0 0 (by decide)),(R u116 bk113.1.2.1.2.2.1 116),(R u116 bk113.1.2.1.2.2.1 116)⟩⟩,⟨⟨Z394,(m.conC 10 (by decide)),Z394,Z394⟩,⟨Z1210,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1210,Z1210⟩,⟨Z1994,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),Z1994,Z1994⟩,⟨(R Z2781 u126 126),(zp false [9,20,27] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z613,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),Z613,Z613⟩,⟨Z1390,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u96 96),Z1390,Z1390⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [29,54] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R Z2996 u90 90),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(m.conC 5 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨(R Z958 u20 20),(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1579,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u96 96) u112 112) u126 126),Z1579,Z1579⟩,⟨bk45.2.2.1.1.1,(zp false [5,9,57] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z289,(zb 26 4 (by decide)),(zp false [27,29,57] [] 0 0 (by decide)),Z289⟩,⟨Z1123,(R (zp true [11,38,61] [] 0 0 (by decide)) u126 126),Z1123,Z1123⟩,⟨Z1867,(R (zp true [59,61,62] [] 0 0 (by decide)) u126 126),Z1867,Z1867⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 57 3 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1254,(R (zp true [21,59,61] [] 0 0 (by decide)) u126 126),Z1254,Z1254⟩,⟨Z2038,(zp false [17,53] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2830,(zp false [9,24,57] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [31,47] [16] 1 0 (by decide)) u96 96) u112 112),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1419,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z1419,Z1419⟩,⟨bk43.1.2.2.2.1.2,(zp false [3,6,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 7 5 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1028 84) 116),(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),(R u116 (R u84 Z1028 84) 116),(R u116 (R u84 Z1028 84) 116)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R Z2457 u16 16),(zp false [5,17,33] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z344,(m.conC 11 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),Z344⟩,⟨Z1143,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1143,Z1143⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,29] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u116 (R u84 Z2674 84) 116),(zp false [6,27,57] [] 0 0 (by decide)),(R u116 (R u84 Z2674 84) 116),(R u116 (R u84 Z2674 84) 116)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1310,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u87 87) u96 96) u126 126),Z1310,Z1310⟩,⟨Z2058,(zp false [20,39] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨(R u116 Z2867 116),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R u116 Z2867 116),(R u116 Z2867 116)⟩⟩,⟨⟨(R u78 Z717 78),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1471,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z1471,Z1471⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(R u64 (zu 61 0 [63,53,29] (by decide)) 64),(zp false [17,23,53] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R u78 Z722 78),(zp true [37,62] [32] 0 1 (by decide)),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1493,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z1493,Z1493⟩,⟨(R u107 Z2241 107),(zp false [3,18,39] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z172,(zb 11 1 (by decide)),(zp false [20,39,53] [] 0 0 (by decide)),Z172⟩,⟨(R u116 (R u84 Z1033 84) 116),(R (zp true [7,41,47] [] 0 0 (by decide)) u112 112),(R u116 (R u84 Z1033 84) 116),(R u116 (R u84 Z1033 84) 116)⟩,⟨(R u64 Z1629 64),(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.1.2.1.2.2,(zp false [5,20,23] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R Z351 u87 87),(zb 35 1 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),(R Z351 u87 87)⟩,⟨Z1149,(R (zp true [14,25,59] [] 0 0 (by decide)) u90 90),Z1149,Z1149⟩,⟨Z1955,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),Z1955,Z1955⟩,⟨bk49.2.2.1.2.1,(zp false [6,29,54] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1315,(R (zp true [22,37,55] [] 0 0 (by decide)) u87 87),Z1315,Z1315⟩,⟨Z2063,(zp false [23,24] [46] 0 1 (by decide)),Z2063,Z2063⟩,⟨Z2876,(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),Z2876,Z2876⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R u64 (zu 63 0 [62,61,55] (by decide)) 64),(zp false [17,29,39] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z774,(R (R (zp true [47,61] [32] 0 1 (by decide)) u112 112) u126 126),Z774,Z774⟩,⟨Z1514,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z1514,Z1514⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 17 5 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1088,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z1088,Z1088⟩,⟨Z1755,(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),Z1755,Z1755⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,24,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z381,(zb 42 2 (by decide)),Z381,Z381⟩,⟨Z1165,(zp true [14,37,38] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1983,(zp false [9,53] [46] 0 1 (by decide)),Z1983,Z1983⟩,⟨Z2756,(zp false [9,17,27] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨Z592,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),Z592,Z592⟩,⟨Z1333,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z1333,Z1333⟩,⟨Z2091,(zp false [27,29] [40] 1 0 (by decide)),Z2091,Z2091⟩,⟨Z2958,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),Z2958,Z2958⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R u64 (zu 63 0 [59,55,31] (by decide)) 64),(zp false [18,27,53] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z883,(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),Z883,Z883⟩,⟨(R Z1540 u14 14),(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨bk109.2.1.1.2.1,(zp false [5,6,39] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 23 2 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨Z1105,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1105,Z1105⟩,⟨bk107.1.1.2.2.2.1,(zp true [41,59,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,9,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z400,(zb 53 1 (by decide)),Z400,Z400⟩,⟨Z1221,(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),Z1221,Z1221⟩,⟨Z2018,(zp false [17,20] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2787,(zp false [9,23,24] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨Z618,(zp true [28,37] [32] 0 1 (by decide)),Z618,Z618⟩,⟨Z1399,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u90 90) u112 112),Z1399,Z1399⟩,⟨Z2177,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Z2177,Z2177⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [15,27,29] [] 0 0 (by decide)) u16 16),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 3 4 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z982,(R (zp true [7,31,55] [] 0 0 (by decide)) u96 96),Z982,Z982⟩,⟨Z1584,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u96 96) u126 126),Z1584,Z1584⟩,⟨bk109.2.1.2.2.1,(R (zp false [5,15,27] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z308,(zb 28 2 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),Z308⟩,⟨Z1128,(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),Z1128,Z1128⟩,⟨(R u116 Z1877 116),(zp false [5,9] [40] 1 0 (by decide)),(R u116 Z1877 116),(R u116 Z1877 116)⟩,⟨(R u116 (R u84 Z2663 84) 116),(zp false [6,20,29] [] 0 0 (by decide)),(R u116 (R u84 Z2663 84) 116),(R u116 (R u84 Z2663 84) 116)⟩⟩,⟨⟨Z483,(m.conC 1 (by decide)),Z483,Z483⟩,⟨Z1278,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1278,Z1278⟩,⟨Z2047,(zp false [18,29] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨(R Z2839 u87 87),(zp false [9,29,33] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u78 Z703 78),(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1429,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1429,Z1429⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u116 Z3093 116),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.sepC 62 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R Z747 u16 16),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1498,(zp true [28,35,62] [] 0 0 (by decide)),Z1498,Z1498⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z176,(zb 11 5 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),Z176⟩,⟨Z1042,(R (zp true [7,47,59] [] 0 0 (by decide)) u112 112),Z1042,Z1042⟩,⟨Z1636,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1636,Z1636⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,20,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨Z356,(zb 37 1 (by decide)),Z356,Z356⟩,⟨Z1153,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1153,Z1153⟩,⟨Z1964,(zp false [6,29] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨bk113.2.2.1.1.1,(zp false [6,53,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1319,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Z1319,Z1319⟩,⟨Z2067,(zp false [23,33] [40] 1 0 (by decide)),Z2067,Z2067⟩,⟨(R u116 Z2885 116),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (zu 63 0 [62,59,47] (by decide)) 64),(zp false [17,30,53] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R u78 Z805 78),(zp true [55,62] [32] 0 1 (by decide)),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1518,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1518,Z1518⟩,⟨bk45.2.1.1.1.1,(zp false [3,30,33] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 18 4 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1093,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1093,Z1093⟩,⟨Z1774,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),Z1774,Z1774⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,27,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z387,(zb 44 1 (by decide)),Z387,Z387⟩,⟨Z1172,(R (zp true [14,38,47] [] 0 0 (by decide)) u112 112),Z1172,Z1172⟩,⟨Z1987,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z1987,Z1987⟩,⟨Z2763,(zp false [9,17,39] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z602,(R (zp true [25,26] [16] 1 0 (by decide)) u90 90),Z602,Z602⟩,⟨Z1381,(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),Z1381,Z1381⟩,⟨Z2098,(zp false [27,57] [40] 1 0 (by decide)),Z2098,Z2098⟩,⟨Z2965,(R (zp false [15,23,27] [] 0 0 (by decide)) u16 16),Z2965,Z2965⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 0 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨(R Z907 u20 20),(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1572,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u96 96) u112 112),Z1572,Z1572⟩,⟨bk109.1.2.1.2.2.1,(zp false [5,9,23] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z277,(zb 25 1 (by decide)),(zp false [24,39,53] [] 0 0 (by decide)),Z277⟩,⟨Z1109,(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),Z1109,Z1109⟩,⟨Z1844,(R (zp true [47,55,62] [] 0 0 (by decide)) u112 112),Z1844,Z1844⟩,⟨(R u116 bk113.2.1.2.1.2.2 116),(R (zp false [6,15,20] [] 0 0 (by decide)) u16 16),(R u116 bk113.2.1.2.1.2.2 116),(R u116 bk113.2.1.2.1.2.2 116)⟩⟩,⟨⟨Z404,(zb 53 5 (by decide)),Z404,Z404⟩,⟨(R Z1226 u20 20),(R (R (zp true [21,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2025,(zp false [17,24] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨Z2810,(zp false [9,23,53] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1410,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u112 112),Z1410,Z1410⟩,⟨Z2197,(zp false [3,6,9] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨bk107.2.2.2.2.1.2,(R (zp false [15,27,54] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 5 2 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨(R u84 Z1018 84),(zp true [7,35,37] [] 0 0 (by decide)),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1589,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,15,57] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z323,(zb 29 3 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z323⟩,⟨Z1135,(R (zp true [11,59,61] [] 0 0 (by decide)) u126 126),Z1135,Z1135⟩,⟨Z1885,(zp false [5,17] [46] 0 1 (by decide)),Z1885,Z1885⟩,⟨(R u116 (R u84 Z2667 84) 116),(zp false [6,23,39] [] 0 0 (by decide)),(R u116 (R u84 Z2667 84) 116),(R u116 (R u84 Z2667 84) 116)⟩⟩,⟨⟨(R u78 Z492 78),(zb 62 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1301 u90 90),(R (R (zp true [22,28,61] [] 0 0 (by decide)) u87 87) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2051,(zp false [20,23] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨Z2844,(zp false [9,29,57] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R u78 Z710 78),(R (R (zp true [31,61] [32] 0 1 (by decide)) u96 96) u126 126),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R Z1438 u20 20),(R (zp true [26,47,55] [] 0 0 (by decide)) u112 112),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3105,(zp false [17,20,24] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zu 62 1 [60,54,30] (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z752,(zp true [41,62] [32] 0 1 (by decide)),Z752,Z752⟩,⟨Z1503,(R (zp true [28,47,55] [] 0 0 (by decide)) u112 112),Z1503,Z1503⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,23,39] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨(R u84 Z184 84),(zb 14 3 (by decide)),(zp false [23,27,30] [] 0 0 (by decide)),(R u84 Z184 84)⟩,⟨Z1063,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),Z1063,Z1063⟩,⟨(R Z1646 u16 16),(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,23,24] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z363,(zb 38 3 (by decide)),Z363,Z363⟩,⟨Z1157,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1157,Z1157⟩,⟨Z1972,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z1972,Z1972⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z565,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z565,Z565⟩,⟨Z1323,(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u112 112) u126 126),Z1323,Z1323⟩,⟨Z2076,(zp false [23,57] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),(zp false [17,39,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1523,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z1523,Z1523⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 20 2 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1097,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1097,Z1097⟩,⟨Z1780,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),Z1780,Z1780⟩,⟨(R u116 bk113.1.2.2.1.1 116),(zp false [5,29,39] [] 0 0 (by decide)),(R u116 bk113.1.2.2.1.1 116),(R u116 bk113.1.2.2.1.1 116)⟩⟩,⟨⟨Z391,(zb 47 2 (by decide)),Z391,Z391⟩,⟨Z1204,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1204,Z1204⟩,⟨Z1991,(R (zp false [15,27] [40] 0 0 (by decide)) u16 16),Z1991,Z1991⟩,⟨Z2773,(zp false [9,18,53] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨Z608,(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),Z608,Z608⟩,⟨Z1387,(R (R (zp true [25,31,41] [] 0 0 (by decide)) u90 90) u96 96),Z1387,Z1387⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [29,53] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2986,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z2986,Z2986⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 0 4 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z936,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z936,Z936⟩,⟨Z1576,(R (zp true [31,41,62] [] 0 0 (by decide)) u96 96),Z1576,Z1576⟩,⟨(R u109 Z2328 109),(zp false [5,9,30] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z285,(zb 26 0 (by decide)),(zp false [27,29,39] [] 0 0 (by decide)),Z285⟩,⟨Z1113,(R (zp true [11,35,47] [] 0 0 (by decide)) u112 112),Z1113,Z1113⟩,⟨(R Z1862 u52 52),(R (zp true [55,59,61] [] 0 0 (by decide)) u126 126),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨bk113.2.1.1.2.1,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 54 5 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1243,(R (zp true [21,47,59] [] 0 0 (by decide)) u112 112),Z1243,Z1243⟩,⟨Z2032,(zp false [17,29] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨Z2819,(zp false [9,24,30] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1414,(R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u126 126),Z1414,Z1414⟩,⟨Z2203,(zp false [3,6,23] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨Z146,(zb 7 0 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),Z146⟩,⟨(R u116 (R u84 Z1024 84) 116),(zp true [7,37,38] [] 0 0 (by decide)),(R u116 (R u84 Z1024 84) 116),(R u116 (R u84 Z1024 84) 116)⟩,⟨Z1611,(R (zp true [35,38,47] [] 0 0 (by decide)) u112 112),Z1611,Z1611⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [5,17,27] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z333,(zb 31 2 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z333⟩,⟨Z1139,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1139,Z1139⟩,⟨bk109.1.1.2.1.1,(zp false [5,23] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u116 Z2671 116),(zp false [6,27,29] [] 0 0 (by decide)),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [7,31] [32] 0 1 (by decide)) u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1306,(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96) u112 112),Z1306,Z1306⟩,⟨Z2055,(zp false [20,29] [46] 0 1 (by decide)),Z2055,Z2055⟩,⟨(R u64 Z2855 64),(zp false [9,39,57] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u78 Z714 78),(zp true [35,41] [32] 0 1 (by decide)),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u84 Z1459 84),(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),(R u84 Z1459 84),(R u84 Z1459 84)⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [17,20,39] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128),(zp false [17,27,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z764,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),Z764,Z764⟩,⟨Z1507,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),Z1507,Z1507⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,27,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z189,(zb 17 1 (by decide)),(zp false [23,27,57] [] 0 0 (by decide)),Z189⟩,⟨Z1068,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),Z1068,Z1068⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [37,47,62] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.1.1.1,(zp false [5,23,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z372,(zb 41 1 (by decide)),Z372,Z372⟩,⟨Z1161,(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),Z1161,Z1161⟩,⟨Z1979,(zp false [9,20] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨Z2748,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2748,Z2748⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1327,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u87 87) u126 126),Z1327,Z1327⟩,⟨Z2082,(zp false [24,39] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [15,20,27] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R u64 (zu 63 0 [61,55,47] (by decide)) 64),(zp false [18,23,39] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1530,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u96 96) u126 126),Z1530,Z1530⟩,⟨bk109.1.2.2.2.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z263,(zb 22 3 (by decide)),(zp false [24,27,53] [] 0 0 (by decide)),Z263⟩,⟨Z1101,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1101,Z1101⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [41,47,62] [] 0 0 (by decide)) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z395,(zb 47 5 (by decide)),Z395,Z395⟩,⟨Z1211,(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),Z1211,Z1211⟩,⟨Z1995,(R (zp false [15,39] [40] 1 0 (by decide)) u16 16),Z1995,Z1995⟩,⟨(R Z2782 u126 126),(zp false [9,20,29] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z614,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),Z614,Z614⟩,⟨Z1391,(R (R (R (zp true [25,31,61] [] 0 0 (by decide)) u90 90) u96 96) u126 126),Z1391,Z1391⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [29,57] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [15,24,27] [] 0 0 (by decide)) u16 16),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(m.conC 11 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨(R Z959 u20 20),(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1580,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u96 96) u112 112),Z1580,Z1580⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩⟩,⟨⟨(R u78 Z290 78),(zb 27 0 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),(R u78 Z290 78)⟩,⟨Z1124,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z1124,Z1124⟩,⟨(R u116 Z1869 116),(zp false [3,20] [40] 1 0 (by decide)),(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨(R u116 Z2659 116),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨Z455,(zb 57 4 (by decide)),Z455,Z455⟩,⟨Z1255,(R (R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u90 90) u96 96),Z1255,Z1255⟩,⟨Z2041,(zp false [17,53] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨(R Z2835 u87 87),(zp false [9,27,29] [] 0 0 (by decide)),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u78 Z698 78),(R (R (zp true [31,47] [32] 0 1 (by decide)) u96 96) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1420,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1420,Z1420⟩,⟨bk43.2.1.1.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3052,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 9 0 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),(R Z164 u20 20)⟩,⟨(R u84 Z1029 84),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R (R Z1620 u87 87) u96 96),(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨bk49.1.1.1.1.2.2,(zp false [5,17,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R Z347 u87 87),(zb 33 1 (by decide)),(zp false [29,54,57] [] 0 0 (by decide)),(R Z347 u87 87)⟩,⟨Z1144,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1144,Z1144⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,29] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u116 Z2675 116),(zp false [6,29,30] [] 0 0 (by decide)),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1311,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u96 96),Z1311,Z1311⟩,⟨Z2059,(zp false [20,53] [40] 1 0 (by decide)),Z2059,Z2059⟩,⟨Z2869,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u78 Z718 78),(zp true [35,62] [32] 0 1 (by decide)),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1487,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z1487,Z1487⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,17,24] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [17,23,27] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(R u64 (zu 61 0 [63,45,29] (by decide)) 64),(zp false [17,23,57] [] 0 0 (by decide)),bk1.1.1.1.1.2.2⟩,⟨(R u78 Z723 78),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1494,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1494,Z1494⟩,⟨Z2242,(zp false [3,20,23] [] 0 0 (by decide)),Z2242,Z2242⟩⟩,⟨⟨(R u84 Z173 84),(zb 11 2 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),(R u84 Z173 84)⟩,⟨(R u116 (R u84 Z1034 84) 116),(zp true [7,41,59] [] 0 0 (by decide)),(R u116 (R u84 Z1034 84) 116),(R u116 (R u84 Z1034 84) 116)⟩,⟨Z1630,(R (zp true [35,59,61] [] 0 0 (by decide)) u126 126),Z1630,Z1630⟩,⟨bk49.1.1.2.2.2.2,(zp false [5,20,24] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R Z352 u87 87),(zb 35 2 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1150,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1150,Z1150⟩,⟨Z1956,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z1956,Z1956⟩,⟨bk113.2.2.1.2.1,(zp false [6,29,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1316,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u87 87) u112 112),Z1316,Z1316⟩,⟨Z2064,(zp false [23,27] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨(R u116 Z2878 116),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R u116 Z2878 116),(R u116 Z2878 116)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R u64 (zu 63 0 [62,61,47] (by decide)) 64),(zp false [17,29,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z775,(R (zp true [47,62] [32] 0 1 (by decide)) u112 112),Z775,Z775⟩,⟨Z1515,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),Z1515,Z1515⟩,⟨bk107.2.2.1.1.1,(zp false [3,29,53] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 18 0 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨(R Z1089 u87 87),(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1768,(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),Z1768,Z1768⟩,⟨bk113.1.1.1.1.1,(zp false [5,24,57] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z382,(zb 42 3 (by decide)),Z382,Z382⟩,⟨Z1166,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1166,Z1166⟩,⟨Z1984,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),Z1984,Z1984⟩,⟨Z2757,(zp false [9,17,29] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z593,(R (R (zp true [22,61] [16] 1 0 (by decide)) u87 87) u126 126),Z593,Z593⟩,⟨Z1360,(R (zp true [25,26,59] [] 0 0 (by decide)) u90 90),Z1360,Z1360⟩,⟨Z2094,(zp false [27,29] [46] 0 1 (by decide)),Z2094,Z2094⟩,⟨Z2959,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),Z2959,Z2959⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),(zp false [18,27,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R Z904 u20 20),(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1541,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),Z1541,Z1541⟩,⟨bk109.2.1.1.1.2,(zp false [5,9,17] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨(R Z273 u14 14),(zb 23 5 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨Z1106,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1106,Z1106⟩,⟨bk107.1.2.1.1.1,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.1.2.1,(zp false [6,9,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z401,(zb 53 2 (by decide)),Z401,Z401⟩,⟨(R Z1222 u20 20),(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2020,(zp false [17,23] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2797,(zp false [9,23,27] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [28,47] [16] 1 0 (by decide)) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1403,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),Z1403,Z1403⟩,⟨Z2178,(zp false [3,5,23] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [15,27,30] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 3 5 (by decide)),(zp false [20,24,27] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R Z988 u87 87),(R (zp true [7,31,59] [] 0 0 (by decide)) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1586,(R (zp true [31,59,62] [] 0 0 (by decide)) u96 96),Z1586,Z1586⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z309,(zb 28 4 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),Z309⟩,⟨Z1129,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1129,Z1129⟩,⟨(R u116 Z1879 116),(zp false [5,9] [46] 0 1 (by decide)),(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨(R u116 (R u84 Z2664 84) 116),(zp false [6,23,24] [] 0 0 (by decide)),(R u116 (R u84 Z2664 84) 116),(R u116 (R u84 Z2664 84) 116)⟩⟩,⟨⟨(R Z484 u14 14),(zb 61 1 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1293,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),Z1293,Z1293⟩,⟨Z2048,(zp false [18,29] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨Z2840,(zp false [9,29,39] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u78 Z705 78),(R (R (zp true [31,61] [16] 0 0 (by decide)) u96 96) u126 126),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1432,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1432,Z1432⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,9,57] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3094,(zp false [17,18,29] [] 0 0 (by decide)),Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (zu 62 0 [63,54,30] (by decide)) 64),(zp false [17,24,39] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R Z748 u16 16),(zp true [41,55] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1499,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),Z1499,Z1499⟩,⟨bk43.2.1.2.1.1,(zp false [3,23,27] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z178,(zb 14 0 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),Z178⟩,⟨Z1044,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1044,Z1044⟩,⟨(R u64 Z1638 64),(zp true [37,38,55] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,20,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z357,(zb 37 2 (by decide)),Z357,Z357⟩,⟨Z1154,(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),Z1154,Z1154⟩,⟨Z1965,(zp false [6,29] [46] 0 1 (by decide)),Z1965,Z1965⟩,⟨bk113.2.2.2.1.1,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1320,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u87 87) u126 126),Z1320,Z1320⟩,⟨Z2068,(zp false [23,39] [40] 1 0 (by decide)),Z2068,Z2068⟩,⟨(R Z2890 u128 128),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩⟩,⟨⟨⟨Z35,(R u64 (zu 63 0 [62,59,31] (by decide)) 64),(zp false [17,30,57] [] 0 0 (by decide)),Z35⟩,⟨Z808,(R (zp true [59,61] [16] 1 0 (by decide)) u126 126),Z808,Z808⟩,⟨Z1519,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u96 96) u126 126),Z1519,Z1519⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 18 5 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨(R Z1094 u87 87),(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1775,(zp true [38,55,62] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,27,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z388,(m.conC 4 (by decide)),Z388,Z388⟩,⟨Z1173,(zp true [14,38,59] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z1988,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z1988,Z1988⟩,⟨Z2764,(zp false [9,17,53] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z603,(R (R (zp true [25,31] [32] 0 1 (by decide)) u90 90) u96 96),Z603,Z603⟩,⟨Z1382,(R (R (zp true [25,31,35] [] 0 0 (by decide)) u90 90) u96 96),Z1382,Z1382⟩,⟨(R Z2099 u112 112),(zp false [27,57] [46] 0 1 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2968,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z2968,Z2968⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(m.conC 1 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨(R u84 Z921 84),(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1573,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),Z1573,Z1573⟩,⟨bk109.1.2.1.2.1,(zp false [5,9,24] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z281 78),(zb 25 2 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),(R u78 Z281 78)⟩,⟨Z1110,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z1110,Z1110⟩,⟨Z1850,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u126 126),Z1850,Z1850⟩,⟨(R u116 bk113.2.1.2.2.1 116),(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),(R u116 bk113.2.1.2.2.1 116),(R u116 bk113.2.1.2.2.1 116)⟩⟩,⟨⟨Z405,(zb 54 0 (by decide)),Z405,Z405⟩,⟨(R Z1227 u20 20),(R (zp true [21,37,47] [] 0 0 (by decide)) u112 112),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2026,(zp false [17,27] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2815,(zp false [9,23,57] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1411,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u112 112) u126 126),Z1411,Z1411⟩,⟨Z2200,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),Z2200,Z2200⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 5 4 (by decide)),(zp false [20,27,29] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨(R u116 (R u84 Z1019 84) 116),(zp true [7,35,38] [] 0 0 (by decide)),(R u116 (R u84 Z1019 84) 116),(R u116 (R u84 Z1019 84) 116)⟩,⟨Z1591,(zp true [35,37,55] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [5,17,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z328,(m.conC 5 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),Z328⟩,⟨Z1136,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1136,Z1136⟩,⟨Z1890,(zp false [5,20] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R u116 Z2668 116),(zp false [6,23,57] [] 0 0 (by decide)),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨(R u78 Z496 78),(m.conC 6 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1302 u90 90),(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2052,(zp false [20,24] [40] 1 0 (by decide)),Z2052,Z2052⟩,⟨(R u64 Z2848 64),(zp false [9,30,53] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u78 Z711 78),(R (zp true [31,62] [32] 0 1 (by decide)) u96 96),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u84 Z1447 84),(R (zp true [26,47,59] [] 0 0 (by decide)) u112 112),(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk45.2.2.2.2.1.1,(zp false [17,20,27] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zu 62 1 [58,54,30] (by decide)),(zp false [17,27,29] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z753,(R (zp true [47,55] [16] 0 0 (by decide)) u112 112),Z753,Z753⟩,⟨Z1504,(R (zp true [28,47,59] [] 0 0 (by decide)) u112 112),Z1504,Z1504⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,24,29] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z185,(zb 14 4 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),Z185⟩,⟨Z1064,(zp true [7,55,62] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.2.2.1,(zp false [5,23,27] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z365,(zb 38 5 (by decide)),Z365,Z365⟩,⟨Z1158,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1158,Z1158⟩,⟨Z1973,(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),Z1973,Z1973⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [9,15,27] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z579,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z579,Z579⟩,⟨Z1324,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u87 87) u112 112),Z1324,Z1324⟩,⟨Z2078,(zp false [24,27] [40] 1 0 (by decide)),Z2078,Z2078⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R u64 (zu 63 0 [61,59,55] (by decide)) 64),(zp false [17,53,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,14,31] [] 0 0 (by decide)) u96 96),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1524,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u96 96) u112 112),Z1524,Z1524⟩,⟨bk45.1.2.1.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 20 4 (by decide)),(zp false [24,27,29] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1098,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u90 90) u112 112),Z1098,Z1098⟩,⟨Z1781,(R (zp true [41,47,55] [] 0 0 (by decide)) u112 112),Z1781,Z1781⟩,⟨(R u116 bk113.1.2.2.1.2.1 116),(zp false [5,29,53] [] 0 0 (by decide)),(R u116 bk113.1.2.2.1.2.1 116),(R u116 bk113.1.2.2.1.2.1 116)⟩⟩,⟨⟨Z392,(zb 47 3 (by decide)),Z392,Z392⟩,⟨Z1205,(R (zp true [14,47,55] [] 0 0 (by decide)) u112 112),Z1205,Z1205⟩,⟨Z1992,(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),Z1992,Z1992⟩,⟨Z2776,(zp false [9,20,23] [] 0 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨Z610,(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),Z610,Z610⟩,⟨Z1388,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u90 90) u96 96) u112 112),Z1388,Z1388⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [29,53] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R (R Z2994 u90 90) u126 126),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 4 (by decide)),(zp false [18,53,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z953,(R (zp true [7,28,31] [] 0 0 (by decide)) u96 96),Z953,Z953⟩,⟨Z1577,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u96 96) u112 112),Z1577,Z1577⟩,⟨Z2329,(zp false [5,9,33] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨(R u78 Z287 78),(zb 26 1 (by decide)),(zp false [27,29,53] [] 0 0 (by decide)),(R u78 Z287 78)⟩,⟨Z1114,(R (zp true [11,35,61] [] 0 0 (by decide)) u126 126),Z1114,Z1114⟩,⟨(R Z1863 u52 52),(zp true [55,59,62] [] 0 0 (by decide)),(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 55 3 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u84 Z1246 84),(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u84 Z1246 84),(R u84 Z1246 84)⟩,⟨Z2034,(zp false [17,39] [40] 1 0 (by decide)),Z2034,Z2034⟩,⟨Z2821,(zp false [9,24,39] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [31,41] [16] 1 0 (by decide)) u96 96),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1416,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z1416,Z1416⟩,⟨Z2204,(zp false [3,6,24] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨Z152,(zb 7 2 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),Z152⟩,⟨(R u116 (R u84 Z1025 84) 116),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u116 (R u84 Z1025 84) 116),(R u116 (R u84 Z1025 84) 116)⟩,⟨Z1614,(zp true [35,38,55] [] 0 0 (by decide)),Z1614,Z1614⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,17,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z335,(zb 31 4 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),Z335⟩,⟨Z1140,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u87 87) u112 112),Z1140,Z1140⟩,⟨bk109.1.1.2.2.1,(zp false [5,24] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u116 (R u84 Z2672 84) 116),(zp false [6,27,39] [] 0 0 (by decide)),(R u116 (R u84 Z2672 84) 116),(R u116 (R u84 Z2672 84) 116)⟩⟩,⟨⟨(R Z509 u90 90),(R (zp true [7,47] [32] 0 1 (by decide)) u112 112),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1308,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u87 87) u96 96),Z1308,Z1308⟩,⟨Z2056,(zp false [20,30] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨(R u64 Z2860 64),(zp false [9,53,57] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u78 Z715 78),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R Z1462 u90 90) u96 96),(R (zp true [26,59,61] [] 0 0 (by decide)) u126 126),(R (R Z1462 u90 90) u96 96),(R (R Z1462 u90 90) u96 96)⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [17,20,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128),(zp false [17,27,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z767,(R (zp true [47,59] [16] 1 0 (by decide)) u112 112),Z767,Z767⟩,⟨Z1509,(R (zp true [28,59,61] [] 0 0 (by decide)) u126 126),Z1509,Z1509⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,27,39] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨Z194,(zb 17 2 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),Z194⟩,⟨Z1076,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z1076,Z1076⟩,⟨Z1731,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),Z1731,Z1731⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,23,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R Z377 u16 16),(zb 41 4 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1162,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1162,Z1162⟩,⟨Z1980,(zp false [9,23] [40] 1 0 (by decide)),Z1980,Z1980⟩,⟨Z2749,(zp false [9,17,20] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨Z589,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),Z589,Z589⟩,⟨Z1328,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z1328,Z1328⟩,⟨Z2085,(zp false [24,53] [46] 0 1 (by decide)),Z2085,Z2085⟩,⟨Z2942,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R u64 (zu 63 0 [61,55,31] (by decide)) 64),(zp false [18,24,27] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1532,(R (zp true [31,37,62] [] 0 0 (by decide)) u96 96),Z1532,Z1532⟩,⟨bk109.1.2.2.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨(R Z268 u14 14),(zb 22 4 (by decide)),(zp false [24,27,54] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨Z1102,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1102,Z1102⟩,⟨bk107.1.1.2.1.2.2,(zp true [41,55,59] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.2.2.1,(zp false [5,39,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z396,(zb 48 1 (by decide)),Z396,Z396⟩,⟨Z1215,(R (zp true [14,59,61] [] 0 0 (by decide)) u126 126),Z1215,Z1215⟩,⟨Z1996,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),Z1996,Z1996⟩,⟨(R Z2784 u126 126),(zp false [9,20,39] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z615,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),Z615,Z615⟩,⟨Z1392,(R (R (zp true [25,31,62] [] 0 0 (by decide)) u90 90) u96 96),Z1392,Z1392⟩,⟨Z2155,(zp false [33,39] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨(R (R Z2998 u90 90) u126 126),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 3 0 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨(R Z960 u20 20),(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1581,(R (zp true [31,55,59] [] 0 0 (by decide)) u96 96),Z1581,Z1581⟩,⟨bk45.2.1.2.2.1,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z293 78),(zb 27 3 (by decide)),(zp false [27,39,53] [] 0 0 (by decide)),(R u78 Z293 78)⟩,⟨Z1125,(zp true [11,41,59] [] 0 0 (by decide)),Z1125,Z1125⟩,⟨(R u116 Z1873 116),(zp false [3,29] [40] 1 0 (by decide)),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨(R u116 Z2660 116),(zp false [6,17,29] [] 0 0 (by decide)),(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨Z459,(m.conC 2 (by decide)),Z459,Z459⟩,⟨Z1266,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u87 87) u90 90),Z1266,Z1266⟩,⟨Z2043,(zp false [17,57] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨(R Z2836 u87 87),(zp false [9,27,39] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u78 Z699 78),(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1423,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1423,Z1423⟩,⟨bk43.1.2.2.2.1.1,(zp false [3,9,17] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u64 Z3065 64),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 9 3 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),(R Z165 u20 20)⟩,⟨(R u116 (R u84 Z1030 84) 116),(zp true [7,38,55] [] 0 0 (by decide)),(R u116 (R u84 Z1030 84) 116),(R u116 (R u84 Z1030 84) 116)⟩,⟨(R (R Z1622 u87 87) u96 96),(R (zp true [35,47,59] [] 0 0 (by decide)) u112 112),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨bk49.1.1.1.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z348,(zb 33 2 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),Z348⟩,⟨Z1145,(R (R (zp true [14,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1145,Z1145⟩,⟨bk109.1.2.1.1.1,(zp false [5,53] [40] 1 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2681,(zp false [6,29,33] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1312,(R (zp true [22,35,37] [] 0 0 (by decide)) u87 87),Z1312,Z1312⟩,⟨Z2060,(zp false [20,53] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2870,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z719 78),(zp true [37,38] [32] 0 1 (by decide)),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1488,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z1488,Z1488⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3153 u126 126),(zp false [17,23,29] [] 0 0 (by decide)),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zu 61 0 [57,53,29] (by decide)),(zp false [17,24,27] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z724,(R (zp true [38,61] [16] 1 0 (by decide)) u126 126),Z724,Z724⟩,⟨Z1496,(R (zp true [28,31,62] [] 0 0 (by decide)) u96 96),Z1496,Z1496⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z174,(zb 11 3 (by decide)),(zp false [23,24,27] [] 0 0 (by decide)),Z174⟩,⟨(R u116 (R u84 Z1035 84) 116),(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),(R u116 (R u84 Z1035 84) 116),(R u116 (R u84 Z1035 84) 116)⟩,⟨(R u64 Z1632 64),(zp true [35,59,62] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2505 49),(zp false [5,20,27] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z353,(zb 35 3 (by decide)),Z353,Z353⟩,⟨Z1151,(zp true [14,26,28] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨Z1959,(zp false [6,17] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.1.1.2.2,(zp false [6,33,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [11,62] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1317,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1317,Z1317⟩,⟨Z2065,(zp false [23,29] [40] 1 0 (by decide)),Z2065,Z2065⟩,⟨(R u116 Z2879 116),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R u64 (zu 63 0 [62,61,31] (by decide)) 64),(zp false [17,29,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z776,(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),Z776,Z776⟩,⟨Z1516,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u96 96) u112 112),Z1516,Z1516⟩,⟨(R Z2294 u112 112),(zp false [3,29,54] [] 0 0 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 18 1 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨(R Z1090 u87 87),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1769,(R (zp true [38,47,59] [] 0 0 (by decide)) u112 112),Z1769,Z1769⟩,⟨(R u113 Z2521 113),(zp false [5,27,29] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z383,(zb 42 4 (by decide)),Z383,Z383⟩,⟨Z1167,(zp true [14,37,55] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1985,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z1985,Z1985⟩,⟨Z2758,(zp false [9,17,30] [] 0 0 (by decide)),Z2758,Z2758⟩⟩,⟨⟨Z594,(R (R (zp true [22,61] [32] 0 1 (by decide)) u87 87) u126 126),Z594,Z594⟩,⟨Z1362,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u126 126),Z1362,Z1362⟩,⟨(R Z2096 u112 112),(zp false [27,39] [46] 0 1 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2962,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z2962,Z2962⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R u64 (zu 63 0 [55,47,31] (by decide)) 64),(zp false [18,29,30] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R Z905 u20 20),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u78 Z1553 78),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u96 96) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,9,18] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z275 78),(zb 24 0 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),(R u78 Z275 78)⟩,⟨Z1107,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1107,Z1107⟩,⟨Z1833,(R (zp true [47,55,59] [] 0 0 (by decide)) u112 112),Z1833,Z1833⟩,⟨Z2575,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2575,Z2575⟩⟩,⟨⟨Z402,(zb 53 3 (by decide)),Z402,Z402⟩,⟨(R Z1223 u20 20),(R (zp true [21,31,55] [] 0 0 (by decide)) u96 96),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2021,(zp false [17,23] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2808,(zp false [9,23,29] [] 0 0 (by decide)),Z2808,Z2808⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (zp true [28,47] [32] 0 1 (by decide)) u112 112),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1404,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),Z1404,Z1404⟩,⟨Z2195,(zp false [3,5,29] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨bk43.2.2.1.2.2.1,(R (zp false [15,27,39] [] 0 0 (by decide)) u16 16),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 5 0 (by decide)),(zp false [20,24,39] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨(R u84 Z1016 84),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1587,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u96 96) u126 126),Z1587,Z1587⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨Z310,(zb 28 5 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),Z310⟩,⟨Z1130,(R (zp true [11,47,62] [] 0 0 (by decide)) u112 112),Z1130,Z1130⟩,⟨(R u116 Z1880 116),(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨(R u116 Z2665 116),(zp false [6,23,27] [] 0 0 (by decide)),(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨(R Z485 u14 14),(m.conC 7 (by decide)),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1296,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u87 87) u126 126),Z1296,Z1296⟩,⟨Z2049,(zp false [18,57] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R u64 Z2842 64),(zp false [9,29,53] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u78 Z708 78),(R (R (zp true [31,61] [16] 1 0 (by decide)) u96 96) u126 126),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R Z1434 u20 20),(R (zp true [26,35,61] [] 0 0 (by decide)) u126 126),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u43 Z2225 43),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u116 Z3098 116),(zp false [17,18,39] [] 0 0 (by decide)),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zl 62 0 [60,58,54,46,30] (by decide)),(zp false [17,24,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z749 u16 16),(R (zp true [41,61] [16] 1 0 (by decide)) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1500,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),Z1500,Z1500⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨(R u84 Z179 84),(zb 14 1 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),(R u84 Z179 84)⟩,⟨Z1056,(R (zp true [7,47,62] [] 0 0 (by decide)) u112 112),Z1056,Z1056⟩,⟨(R u64 Z1640 64),(zp true [37,38,59] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,20,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨Z359,(zb 38 0 (by decide)),Z359,Z359⟩,⟨Z1155,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1155,Z1155⟩,⟨Z1967,(zp false [6,53] [46] 0 1 (by decide)),Z1967,Z1967⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [14,37] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1321,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u87 87) u112 112),Z1321,Z1321⟩,⟨Z2069,(zp false [23,53] [40] 1 0 (by decide)),Z2069,Z2069⟩,⟨Z2893,(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),Z2893,Z2893⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R u64 (zu 63 0 [62,55,47] (by decide)) 64),(zp false [17,33,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R u78 Z814 78),(R (zp true [59,61] [32] 0 1 (by decide)) u126 126),(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1520,(R (zp true [31,35,62] [] 0 0 (by decide)) u96 96),Z1520,Z1520⟩,⟨bk45.1.2.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 20 0 (by decide)),(zp false [23,33,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1095,(R (R (zp true [11,25,31] [] 0 0 (by decide)) u90 90) u96 96),Z1095,Z1095⟩,⟨Z1778,(R (zp true [38,59,61] [] 0 0 (by decide)) u126 126),Z1778,Z1778⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,29,30] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z389,(zb 47 0 (by decide)),Z389,Z389⟩,⟨Z1201,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1201,Z1201⟩,⟨Z1989,(R (zp false [15,24] [40] 1 0 (by decide)) u16 16),Z1989,Z1989⟩,⟨Z2770,(zp false [9,17,57] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z604,(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),Z604,Z604⟩,⟨Z1383,(R (R (zp true [25,31,37] [] 0 0 (by decide)) u90 90) u96 96),Z1383,Z1383⟩,⟨(R Z2100 u112 112),(zp false [29,33] [40] 1 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2971,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z2971,Z2971⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(m.conC 2 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R u84 Z922 84),(R (R (zp true [7,25,47] [] 0 0 (by decide)) u90 90) u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1574,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1574,Z1574⟩,⟨bk109.1.2.1.1.2,(zp false [5,9,27] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨(R u78 Z282 78),(zb 25 4 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),(R u78 Z282 78)⟩,⟨Z1111,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1111,Z1111⟩,⟨(R Z1858 u52 52),(R (zp true [47,59,62] [] 0 0 (by decide)) u112 112),(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u116 bk113.2.1.2.1.2.1 116),(R (zp false [6,15,24] [] 0 0 (by decide)) u16 16),(R u116 bk113.2.1.2.1.2.1 116),(R u116 bk113.2.1.2.1.2.1 116)⟩⟩,⟨⟨Z406,(zb 54 2 (by decide)),Z406,Z406⟩,⟨(R u84 Z1239 84),(zp true [21,41,55] [] 0 0 (by decide)),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2028,(zp false [17,27] [46] 0 1 (by decide)),Z2028,Z2028⟩,⟨Z2816,(zp false [9,24,27] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1412,(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),Z1412,Z1412⟩,⟨Z2201,(zp false [3,6,17] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z139,(zb 5 5 (by decide)),(zp false [20,27,39] [] 0 0 (by decide)),Z139⟩,⟨(R u84 Z1020 84),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1592,(zp true [35,37,59] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,17,23] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z330,(zb 31 0 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),Z330⟩,⟨Z1137,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1137,Z1137⟩,⟨bk45.1.1.2.2.1,(zp false [5,20] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u116 (R u84 Z2669 84) 116),(zp false [6,24,27] [] 0 0 (by decide)),(R u116 (R u84 Z2669 84) 116),(R u116 (R u84 Z2669 84) 116)⟩⟩,⟨⟨(R u78 Z498 78),(zb 62 4 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1304 u90 90),(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2053,(zp false [20,27] [40] 1 0 (by decide)),Z2053,Z2053⟩,⟨(R u64 Z2849 64),(zp false [9,30,57] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u78 Z712 78),(zp true [35,37] [32] 0 1 (by decide)),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u84 Z1448 84),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨bk107.2.1.1.1.1,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk45.2.2.2.1.1,(zp false [17,20,29] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),(zp false [17,27,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z756,(R (zp true [47,55] [16] 1 0 (by decide)) u112 112),Z756,Z756⟩,⟨Z1505,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u112 112) u126 126),Z1505,Z1505⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨(R u84 Z186 84),(zb 14 5 (by decide)),(zp false [23,27,53] [] 0 0 (by decide)),(R u84 Z186 84)⟩,⟨Z1065,(R (zp true [7,59,61] [] 0 0 (by decide)) u126 126),Z1065,Z1065⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [37,47,59] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,23,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z366,(zb 39 2 (by decide)),Z366,Z366⟩,⟨Z1159,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1159,Z1159⟩,⟨Z1975,(zp false [9,17] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨Z2731,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z586 u16 16),(zp true [14,62] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1325,(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),Z1325,Z1325⟩,⟨Z2079,(zp false [24,27] [46] 0 1 (by decide)),Z2079,Z2079⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R u64 (zu 63 0 [61,59,47] (by decide)) 64),(zp false [18,20,29] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,14,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1526,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),Z1526,Z1526⟩,⟨bk45.2.1.1.2.2.2,(zp false [5,6,9] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z244,(zb 20 5 (by decide)),(zp false [24,27,30] [] 0 0 (by decide)),Z244⟩,⟨Z1099,(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),Z1099,Z1099⟩,⟨Z1782,(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),Z1782,Z1782⟩,⟨(R u116 bk113.1.2.1.2.2.2 116),(zp false [5,29,54] [] 0 0 (by decide)),(R u116 bk113.1.2.1.2.2.2 116),(R u116 bk113.1.2.1.2.2.2 116)⟩⟩,⟨⟨Z393,(zb 47 4 (by decide)),Z393,Z393⟩,⟨Z1209,(R (zp true [14,47,59] [] 0 0 (by decide)) u112 112),Z1209,Z1209⟩,⟨Z1993,(R (zp false [15,29] [40] 1 0 (by decide)) u16 16),Z1993,Z1993⟩,⟨Z2779,(zp false [9,20,24] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z612,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z612,Z612⟩,⟨Z1389,(R (R (zp true [25,31,55] [] 0 0 (by decide)) u90 90) u96 96),Z1389,Z1389⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [29,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R (R Z2995 u90 90) u126 126),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨Z88,(zb 0 5 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),Z88⟩,⟨(R Z957 u20 20),(zp true [7,28,55] [] 0 0 (by decide)),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1578,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u96 96) u112 112),Z1578,Z1578⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨(R u78 Z288 78),(zb 26 2 (by decide)),(zp false [27,29,54] [] 0 0 (by decide)),(R u78 Z288 78)⟩,⟨Z1115,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1115,Z1115⟩,⟨(R u116 Z1866 116),(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),(R u116 Z1866 116),(R u116 Z1866 116)⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 9 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1251 u87 87) u96 96),(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,⟨Z2035,(zp false [17,39] [46] 0 1 (by decide)),Z2035,Z2035⟩,⟨Z2827,(zp false [9,24,53] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1417,(zp true [26,28,62] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨Z2206,(zp false [3,6,29] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z159,(zb 7 3 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),Z159⟩,⟨(R u84 Z1026 84),(zp true [7,37,55] [] 0 0 (by decide)),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1617,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),Z1617,Z1617⟩,⟨(R u64 Z2452 64),(zp false [5,17,30] [] 0 0 (by decide)),(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨Z341,(zb 31 5 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z341⟩,⟨Z1142,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1142,Z1142⟩,⟨bk109.1.1.2.1.2,(zp false [5,24] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u116 (R u84 Z2673 84) 116),(zp false [6,27,53] [] 0 0 (by decide)),(R u116 (R u84 Z2673 84) 116),(R u116 (R u84 Z2673 84) 116)⟩⟩,⟨⟨Z512,(zp true [7,55] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1309,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u96 96),Z1309,Z1309⟩,⟨Z2057,(zp false [20,33] [40] 1 0 (by decide)),Z2057,Z2057⟩,⟨(R Z2863 u52 52),(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),(R Z2863 u52 52),(R Z2863 u52 52)⟩⟩,⟨⟨(R u78 Z716 78),(zp true [35,55] [32] 0 1 (by decide)),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1466,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1466,Z1466⟩,⟨bk107.1.2.2.1.1,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk109.2.2.2.2.1,(zp false [17,20,57] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zl 62 1 [60,58,54,46,30] (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z772,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z772,Z772⟩,⟨Z1510,(zp true [28,59,62] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk107.2.1.2.1.1,(zp false [3,29,30] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 17 3 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1077,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Z1077,Z1077⟩,⟨Z1742,(R (zp true [37,59,61] [] 0 0 (by decide)) u126 126),Z1742,Z1742⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,24,27] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R Z378 u16 16),(zb 41 5 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1163,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u96 96) u126 126),Z1163,Z1163⟩,⟨Z1981,(zp false [9,23] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨Z2750,(zp false [9,17,23] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1329,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u126 126),Z1329,Z1329⟩,⟨Z2087,(zp false [24,57] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨Z2946,(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R u64 (zu 63 0 [61,47,31] (by decide)) 64),(zp false [18,27,29] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1534,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Z1534,Z1534⟩,⟨bk109.2.1.1.1.1,(zp false [5,6,24] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z270,(zb 23 0 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),Z270⟩,⟨Z1103,(zp true [11,26,59] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,53,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z397,(zb 48 5 (by decide)),Z397,Z397⟩,⟨Z1216,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1216,Z1216⟩,⟨Z2006,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),Z2006,Z2006⟩,⟨(R Z2785 u126 126),(zp false [9,20,53] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z616,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),Z616,Z616⟩,⟨Z1397,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),Z1397,Z1397⟩,⟨Z2175,(zp false [53,57] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨Z2999,(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 3 1 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R u84 Z970 84),(R (zp true [7,31,41] [] 0 0 (by decide)) u96 96),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1582,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u96 96) u126 126),Z1582,Z1582⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z296,(zb 28 0 (by decide)),(zp false [27,39,57] [] 0 0 (by decide)),Z296⟩,⟨Z1126,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1126,Z1126⟩,⟨(R u116 Z1875 116),(zp false [3,39] [40] 1 0 (by decide)),(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨(R u116 (R u84 Z2661 84) 116),(zp false [6,18,29] [] 0 0 (by decide)),(R u116 (R u84 Z2661 84) 116),(R u116 (R u84 Z2661 84) 116)⟩⟩,⟨⟨Z475,(m.conC 8 (by decide)),Z475,Z475⟩,⟨Z1275,(R (R (zp true [22,25,59] [] 0 0 (by decide)) u87 87) u90 90),Z1275,Z1275⟩,⟨Z2044,(zp false [17,57] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨(R Z2837 u87 87),(zp false [9,27,53] [] 0 0 (by decide)),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u78 Z700 78),(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1425,(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),Z1425,Z1425⟩,⟨bk43.1.2.2.1.2.1,(zp false [3,9,24] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨(R u116 Z3080 116),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 9 4 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1031 84) 116),(zp true [7,38,59] [] 0 0 (by decide)),(R u116 (R u84 Z1031 84) 116),(R u116 (R u84 Z1031 84) 116)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R (zp true [35,47,61] [] 0 0 (by decide)) u112 112) u126 126),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨bk49.1.1.1.2.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R Z349 u87 87),(zb 33 4 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R Z349 u87 87)⟩,⟨Z1146,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1146,Z1146⟩,⟨Z1939,(zp false [5,53] [46] 0 1 (by decide)),Z1939,Z1939⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,29,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [11,35] [32] 0 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1313,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z1313,Z1313⟩,⟨Z2061,(zp false [20,54] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨(R u116 Z2872 116),(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨(R u78 Z720 78),(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1489,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u96 96) u112 112),Z1489,Z1489⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,17,57] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 Z3169 64),(zp false [17,23,30] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
