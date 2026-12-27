import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s23230 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1572899) (lf 155655) (lf 155655)) (node (lf 1089971177395601554) (lf 1135007172930797622) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9076798002143725928598) (lf 9372081006510169096264) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16577781943)) (node (node (lf 13624500363) (lf 1117002669690388552) (lf 13624500363) (lf 13624500363)) (node (lf 16980091067) (lf 1008922876307046484) (lf 16980091067) (lf 16980091067)) (node (lf 2089183) (lf 7674593206973476683784) (lf 2089183) (lf 2089183)) (lf 9445881518900173848766)) (node (node (lf 31337759285257) (lf 136349643374616) (lf 31337759285257) (lf 31337759285257)) (node (lf 5302198343) (lf 139651802185806) (lf 5302198343) (lf 5302198343)) (lf 1621353597059760200) (lf 3277113)) (node (node (lf 1026913085091496068) (lf 819749700785061918) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8191291231262545068174) (lf 1080976073237823546) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203907735783) (lf 3441023))) (node (node (node (lf 1409359877) (lf 16644333688) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651925142) (lf 13423181896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711950553) (lf 1135039061318139982) (lf 16711950553) (lf 16711950553)) (lf 9445854496202495295672)) (node (node (lf 5301854223) (lf 1117009266760155220) (lf 5301854223) (lf 5301854223)) (node (lf 106115691405495) (lf 12886392886) (lf 106115691405495) (lf 106115691405495)) (node (lf 942187) (lf 1153035862943596552) (lf 942187) (lf 942187)) (lf 141303956250817)) (node (node (lf 1269907) (lf 7600896311467144855576) (lf 1269907) (lf 1269907)) (node (lf 57729259970569) (lf 864793395250806838) (lf 57729259970569) (lf 57729259970569)) (lf 9150666052579048063176) (lf 3359055)) (node (node (lf 128104447385737) (lf 113260301500446) (lf 128104447385737) (lf 128104447385737)) (node (lf 132505178595533) (lf 9371954898024021098554) (lf 132505178595533) (lf 132505178595533)) (lf 1153054011731837136) (lf 900827138058944536))) (node (node (node (lf 7231862348606289805445) (lf 1008913531129298998) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 136901614182553) (lf 1116992774689718326) (lf 136901614182553) (lf 136901614182553)) (node (lf 1827019) (lf 1135043461646352504) (lf 1827019) (lf 1827019)) (lf 16846250171)) (node (node (lf 1225023080049508360) (lf 6862900447727854010392) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 141300197744829) (lf 16107651130) (lf 141300197744829) (lf 141300197744829)) (node (lf 7852597349) (lf 1153035863346249742) (lf 7852597349) (lf 7852597349)) (lf 3547567)) (node (node (lf 10551960965571011592206) (lf 9150485864056349065240) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 99740291179273090748661770) (lf 9150503894947532996662) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15772246187) (lf 3490145)) (node (node (lf 1053944578863022218) (lf 1135012669817847838) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728659) (lf 954876383585796174) (lf 1728659) (lf 1728659)) (lf 68727597867093) (lf 878301993499017246))) (node (node (node (lf 110512261111943) (lf 116561118781524) (lf 110512261111943) (lf 110512261111943)) (node (lf 138001528610987) (lf 131954818515016) (lf 138001528610987) (lf 138001528610987)) (node (lf 15101305045) (lf 140753864646772) (lf 15101305045) (lf 15101305045)) (lf 9335178535360133824700)) (node (node (lf 954846693886673028) (lf 927836091439497240) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 55531042086981) (lf 123158724870216) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041038983332) (lf 1153055658985029712) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490079)) (node (node (lf 123158188507288) (lf 1080987066072563736) (lf 123158188507288) (lf 123158188507288)) (node (lf 8707854109071898132676) (lf 900825491073204282) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507057627309) (lf 3506547)) (node (node (lf 516135) (lf 12886311080) (lf 516135) (lf 516135)) (node (lf 729111) (lf 7822347338732888768584) (lf 729111) (lf 729111)) (lf 2023543) (lf 107214867365946)))) (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (node (lf 31339772796967) (lf 109964049055816) (lf 31339772796967) (lf 31339772796967)) (node (lf 5973385241) (lf 9298167931624653324364) (lf 5973385241) (lf 5973385241)) (lf 13872496543863466164312)) (node (node (lf 13758472331) (lf 1144024269602144328) (lf 13758472331) (lf 13758472331)) (node (lf 16980091053) (lf 1144030865128407124) (lf 16980091053) (lf 16980091053)) (node (lf 12986944728738600517712) (lf 7674647250169005228040) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304359002337)) (node (node (lf 10330573028832560988168) (lf 7379517368183718068248) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 13893181639) (lf 138552693194836) (lf 13893181639) (lf 13893181639)) (lf 132506789404841) (lf 3326269)) (node (node (lf 100616656707719) (lf 927836091842150430) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535523156041) (lf 7822347331036307374138) (lf 44535523156041) (lf 44535523156041)) (lf 140203773452495) (lf 734173610880778264))) (node (node (node (lf 4630683653) (lf 16912449603) (lf 4630683653) (lf 4630683653)) (node (lf 1515577) (lf 15033794656) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 1080987070099095636) (lf 761931) (lf 761931)) (lf 8389615675)) (node (node (lf 927828394254614662) (lf 1144030864524427348) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 140200686117023) (lf 116560447045686) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990885) (lf 1152999579327774732) (lf 1990885) (lf 1990885)) (lf 9482770506747171569856)) (node (node (lf 12550660251) (lf 9150422813661565763608) (lf 12550660251) (lf 12550660251)) (node (lf 110514274869385) (lf 9150422830154240180278) (lf 110514274869385) (lf 110514274869385)) (lf 7449976939) (lf 3539279)) (node (node (lf 1044936279962468488) (lf 136350046027806) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 132505178579145) (lf 9372062984415078187066) (lf 132505178579145) (lf 132505178579145)) (lf 7852679219) (lf 954870333587488792))) (node (node (node (lf 10134560903) (lf 918836589504331834) (lf 10134560903) (lf 10134560903)) (node (lf 1531963) (lf 918836590108311610) (lf 1531963) (lf 1531963)) (node (lf 1728667) (lf 1004417075240370184) (lf 1728667) (lf 1728667)) (lf 68727329366077)) (node (node (lf 7748434236364146507923) (lf 8264852997332330070040) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559225) (lf 13423345736) (lf 12953559225) (lf 12953559225)) (node (lf 7315693605) (lf 7010609525898806263864) (lf 7315693605) (lf 7315693605)) (lf 3178773)) (node (node (lf 86441664369572064459407374) (lf 1080976070956122136) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15772278987) (lf 9298086854736732602422) (lf 15772278987) (lf 15772278987)) (lf 68726792429645) (lf 3195235)) (node (node (lf 130303739125901) (lf 9298077834343338311710) (lf 130303739125901) (lf 130303739125901)) (node (lf 102762089264516544363790356) (lf 1144027567935701070) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905641320661) (lf 918841536971112478))) (node (node (node (lf 900803497552822404) (lf 136352328081528) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 9224227824150619963546) (lf 927853684967718988) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832804045) (lf 1152998479547695112) (lf 14832804045) (lf 14832804045)) (lf 14093884496544902398014)) (node (node (lf 2080563219) (lf 1116987275789402136) (lf 2080563219) (lf 2080563219)) (node (lf 117111747322053) (lf 139651399532616) (lf 117111747322053) (lf 117111747322053)) (lf 16040927463) (lf 3227941)) (node (node (lf 417827) (lf 1117024659184746520) (lf 417827) (lf 417827)) (node (lf 8707854107422429315212) (lf 131954281758778) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 139104127393965) (lf 3449251)) (node (node (lf 909375) (lf 12483625018) (lf 909375) (lf 909375)) (node (lf 778263) (lf 9371873840927309676616) (lf 778263) (lf 778263)) (lf 8121147447) (lf 116561320181844)))) (node (node (node (node (lf 1335431) (lf 14228414548) (lf 1335431) (lf 1335431)) (node (lf 93696104730989123407757334) (lf 131955221135438) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120901705) (lf 9372062994310682837068) (lf 8120901705) (lf 8120901705)) (lf 13872496542763149099064)) (node (node (lf 13758734477) (lf 131955087138892) (lf 13758734477) (lf 13758734477)) (node (lf 69823216705591) (lf 1144037462198173792) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101272273) (lf 8781505937789120135176) (lf 15101272273) (lf 15101272273)) (lf 141304358904033)) (node (node (lf 12416393365) (lf 8264961083723387158552) (lf 12416393365) (lf 12416393365)) (node (lf 13893165191) (lf 138553498501216) (lf 13893165191) (lf 13893165191)) (lf 132506789388489) (lf 3227973)) (node (node (lf 1035927981128999074) (lf 1116987276192055326) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5436465225) (lf 9371873833230728282170) (lf 5436465225) (lf 5436465225)) (lf 1144045712696983758) (lf 107213927677976))) (node (node (node (lf 11074084997) (lf 17046683715) (lf 11074084997) (lf 11074084997)) (node (lf 106115288719513) (lf 17047060606) (lf 106115288719513) (lf 106115288719513)) (node (lf 679963) (lf 9298276022413756923988) (lf 679963) (lf 679963)) (lf 17114833147)) (node (node (lf 927828394254614662) (lf 138554572562556) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 140200551833759) (lf 138550679928886) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892547) (lf 7674611224670521081870) (lf 1892547) (lf 1892547)) (lf 3162371)) (node (node (lf 1548443) (lf 918839887301017624) (lf 1548443) (lf 1548443)) (node (lf 7969930299079227113608) (lf 954868686333313078) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16040960235) (lf 3359067)) (node (node (lf 7181131819) (lf 7379517371482252951582) (lf 7181131819) (lf 7181131819)) (node (lf 1080987069898670284) (lf 131954818678856) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16443662515) (lf 1144021517937393688))) (node (node (node (lf 11208351879) (lf 131954483085370) (lf 11208351879) (lf 11208351879)) (node (lf 33539064487979) (lf 131953878990906) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224371956932425629850) (lf 1004417077522071594) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 14020088513050138345532)) (node (node (lf 1243006692703223812) (lf 9371657641756916432920) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 565315) (lf 15033958496) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 1153055657374416952) (lf 15638241477) (lf 15638241477)) (lf 3408153)) (node (node (lf 8191210140077751713934) (lf 1080977170467766296) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 42336231399437) (lf 1080987068085829686) (lf 42336231399437) (lf 42336231399437)) (lf 132507057873069) (lf 3211625)) (node (node (lf 846771849111306380) (lf 9298167906335885885470) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9003002018649834406084) (lf 1144030866470584404) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905641205973) (lf 1134996726899245086))) (node (node (node (lf 2885787659) (lf 139650862964862) (lf 2885787659) (lf 2885787659)) (node (lf 173731159187514) (lf 1117004869317623884) (lf 173731159187514) (lf 173731159187514)) (node (lf 1810637) (lf 6789041405042750504968) (lf 1810637) (lf 1810637)) (lf 141304358985975)) (node (node (lf 10671546515) (lf 102264782405656) (lf 10671546515) (lf 10671546515)) (node (lf 117111478853765) (lf 136353133035596) (lf 117111478853765) (lf 117111478853765)) (lf 16577847527) (lf 3162419)) (node (node (lf 1466531) (lf 9372080980121890029592) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465414) (lf 7600959380553625829434) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 9298226494919463764140) (lf 3219847)) (node (node (lf 7449600015) (lf 13825802318) (lf 7449600015) (lf 7449600015)) (node (lf 103367511432038938879508502) (lf 1080987069293789256) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16712130803) (lf 16107724972)))) (node (node (node (node (lf 1597579) (lf 15033172035) (lf 1597579) (lf 1597579)) (node (lf 105015642841239) (lf 1144050656069271672) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564368585) (lf 9298113889528636407886) (lf 14564368585) (lf 14564368585)) (lf 9445854497302812360888)) (node (node (lf 2080497671) (lf 1144026468625399884) (lf 2080497671) (lf 2080497671)) (node (lf 4228309023) (lf 1135043457082949752) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 8560226073697495678984) (lf 843877) (lf 843877)) (lf 141304224751809)) (node (node (lf 2080595987) (lf 9371765728147973521432) (lf 2080595987) (lf 2080595987)) (node (lf 57729259987013) (lf 17047617662) (lf 57729259987013) (lf 57729259987013)) (lf 136905372803273) (lf 3424585)) (node (node (lf 92919941079177) (lf 102265185058846) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510223437) (lf 9371900854828492554298) (lf 6510223437) (lf 6510223437)) (lf 132507192074449) (lf 819744752580083736))) (node (node (node (lf 13221601413) (lf 107215270101046) (lf 13221601413) (lf 13221601413)) (node (lf 136901614297241) (lf 927841590339813430) (lf 136901614297241) (lf 136901614297241)) (node (lf 104576584825608356753915930) (lf 1144046261780856928) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816755)) (node (node (lf 663567) (lf 1144052856904466556) (lf 663567) (lf 663567)) (node (lf 1144019871287656606) (lf 112162668904506) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990819) (lf 1153025967741452302) (lf 1990819) (lf 1990819)) (lf 3285391)) (node (node (lf 1548429) (lf 1135012669415194648) (lf 1548429) (lf 1548429)) (node (lf 8560262142083443753096) (lf 1144019870683217974) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846282987) (lf 3375457)) (node (node (lf 837764100167843978) (lf 8264979101420431556638) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 942163) (lf 927853686309896268) (lf 942163) (lf 942163)) (lf 2007157) (lf 13087522846))) (node (node (node (lf 1122313) (lf 1135014320964337722) (lf 1122313) (lf 1122313)) (node (lf 105015911276715) (lf 918844286689706056) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389402717) (lf 1071979320820219984) (lf 8389402717) (lf 8389402717)) (lf 9445872513900345131228)) (node (node (lf 14295408787) (lf 819749700382408728) (lf 14295408787) (lf 14295408787)) (node (lf 1630403) (lf 17047224446) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 1153055657777070142) (lf 15906676901) (lf 15906676901)) (lf 3359007)) (node (node (lf 12953313433) (lf 8265096191712208519192) (lf 12953313433) (lf 12953313433)) (node (lf 130305886871693) (lf 1144046258962284598) (lf 130305886871693) (lf 130305886871693)) (lf 132507057823949) (lf 3178861)) (node (node (lf 352295) (lf 1144046257351671838) (lf 352295) (lf 352295)) (node (lf 9003002017000365523092) (lf 1144050657679884408) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1135043461982863572) (lf 109964250382408))) (node (node (node (lf 11476770955) (lf 954873083104755784) (lf 11476770955) (lf 11476770955)) (node (lf 12953559227) (lf 1008919577772163150) (lf 12953559227) (lf 12953559227)) (node (lf 1040479) (lf 9002650693891923230728) (lf 1040479) (lf 1040479)) (lf 140204310388927)) (node (node (lf 6715326495144419672198) (lf 113259898847256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8412634141899923931268) (lf 123159127523406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9076870068535266164902) (lf 3424567)) (node (node (lf 125905692598437) (lf 927833892818894878) (lf 125905692598437) (lf 125905692598437)) (node (lf 100949364644899552838074382) (lf 9298059835337991585850) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523735143) (lf 3506557)) (node (node (lf 102816619585683) (lf 16644374648) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728711) (lf 1135039060915486792) (lf 1728711) (lf 1728711)) (lf 17114783987) (lf 12214362166))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1573027) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1089973376418857106) (lf 1144014372185554998) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6510288981) (lf 9298086866831360507980) (lf 6510288981) (lf 6510288981)) (lf 2039929)) (node (node (lf 1155085) (lf 1117002671837872200) (lf 1155085) (lf 1155085)) (node (lf 12953559213) (lf 131955623821396) (lf 12953559213) (lf 12953559213)) (node (lf 1826975) (lf 7010528434717234380808) (lf 1826975) (lf 1826975)) (lf 9408965512754617893054)) (node (node (lf 10330428896601853558792) (lf 138548666662936) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 6912811079) (lf 123159530176596) (lf 6912811079) (lf 6912811079)) (lf 1621361843598311496) (lf 3178813)) (node (node (lf 1026915284114751620) (lf 837764099294576670) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8781650092566125297806) (lf 9150503897146556252218) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192058063) (lf 3473791))) (node (node (node (lf 2483134469) (lf 16644595832) (lf 2483134469) (lf 2483134469)) (node (lf 9076626847213796245654) (lf 13691617356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711885001) (lf 9298276019115222040654) (lf 16711885001) (lf 16711885001)) (lf 2056315)) (node (node (lf 113810124955787) (lf 1117009268907638868) (lf 113810124955787) (lf 113810124955787)) (node (lf 106115691405471) (lf 109963377180726) (lf 106115691405471) (lf 106115691405471)) (node (lf 106994141370981130044981282) (lf 1153051256106614792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141303419248833)) (node (node (lf 1269899) (lf 7822257240352062128152) (lf 1269899) (lf 1269899)) (node (lf 99135164195684672269221896) (lf 7379535399074901999670) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 8855486620552901755048) (lf 3408207)) (node (node (lf 828755251310133384) (lf 116558836432926) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 132505178595529) (lf 1117024661466447930) (lf 132505178595529) (lf 132505178595529)) (lf 1153054011731804368) (lf 918841536568459288))) (node (node (node (lf 1006706695) (lf 1144021519950659638) (lf 1006706695) (lf 1006706695)) (node (lf 1116998273120780440) (lf 1135007173199233078) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 2056415) (lf 1144052859924365436) (lf 2056415) (lf 2056415)) (lf 9372081034555501134010)) (node (node (lf 3422724115) (lf 864778000074522648) (lf 3422724115) (lf 3422724115)) (node (lf 12953575609) (lf 136351925076026) (lf 12953575609) (lf 12953575609)) (node (lf 7047258181) (lf 1153055654555844622) (lf 7047258181) (lf 7047258181)) (lf 3391755)) (node (node (lf 10551960982613777399830) (lf 9298059816646293913624) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13893214411) (lf 9298077847537477845046) (lf 13893214411) (lf 13893214411)) (lf 9224444023324234301610) (lf 3514795)) (node (node (lf 103915460059301) (lf 1144019869072605214) (lf 103915460059301) (lf 103915460059301)) (node (lf 1744981) (lf 131955221332046) (lf 1744981) (lf 1744981)) (lf 66528306045013) (lf 878304192522305566))) (node (node (node (lf 110512261111941) (lf 116561320345684) (lf 110512261111941) (lf 110512261111941)) (node (lf 7010609527555859234970) (lf 1117002670294368328) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101305037) (lf 140753864745076) (lf 15101305037) (lf 15101305037)) (lf 9445872510601273245884)) (node (node (lf 1237015) (lf 954857689203769368) (lf 1237015) (lf 1237015)) (node (lf 46734412128261) (lf 16107765832) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449944167) (lf 1153055660998295662) (lf 7449944167) (lf 7449944167)) (lf 3522847)) (node (node (lf 303139) (lf 9150593950447406153752) (lf 303139) (lf 303139)) (node (lf 8117504253868195217548) (lf 918839889582719034) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 139104127590605) (lf 3252619)) (node (node (lf 319503) (lf 16107536552) (lf 319503) (lf 319503)) (node (lf 680007) (lf 1080977173688991816) (lf 680007) (lf 680007)) (lf 8121147507) (lf 112161730093132)))) (node (node (node (node (lf 1597573) (lf 13691543628) (lf 1597573) (lf 1597573)) (node (lf 34638307680295) (lf 113262583939150) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288969) (lf 9371954907919625748556) (lf 6510288969) (lf 6510288969)) (lf 13872496543863466033208)) (node (node (lf 112711552835723) (lf 927853686511222860) (lf 112711552835723) (lf 112711552835723)) (node (lf 1564735) (lf 131956429127776) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348696) (lf 7674674271766769500168) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 141304359002305)) (node (node (lf 10330573028832560971784) (lf 7527091320773662916632) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 15503794375) (lf 139652204838996) (lf 15503794375) (lf 15503794375)) (lf 136904835915977) (lf 3350935)) (node (node (lf 127005875314855) (lf 954857689606422558) (lf 127005875314855) (lf 127005875314855)) (node (lf 53331750412365) (lf 1080977172749467706) (lf 53331750412365) (lf 53331750412365)) (lf 9372026984762366017742) (lf 878288798956634136))) (node (node (node (lf 4630814725) (lf 16913031292) (lf 4630814725) (lf 4630814725)) (node (lf 66524279136281) (lf 1966252) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007709) (lf 9150593983432754987092) (lf 1007709) (lf 1007709)) (lf 8523833459)) (node (node (lf 113259295359110) (lf 131956429316192) (lf 113259295359110) (lf 113259295359110)) (node (lf 105015911309471) (lf 123157516910646) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876163) (lf 7674674273965792755724) (lf 1876163) (lf 1876163)) (lf 9482770506746634698944)) (node (node (lf 12550627475) (lf 9297996766251510611992) (lf 12550627475) (lf 12550627475)) (node (lf 114912455614601) (lf 9297996782744185028662) (lf 114912455614601) (lf 114912455614601)) (lf 7315742795) (lf 3391829)) (node (node (lf 1044936279962452104) (lf 138549069316126) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 132506252353741) (lf 9372080998813587701818) (lf 132506252353741) (lf 132506252353741)) (lf 111830139851395719213236274) (lf 1008913529116033048))) (node (node (node (lf 11208302727) (lf 918841538850160698) (lf 11208302727) (lf 11208302727)) (node (lf 34638710399027) (lf 927843789363068986) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056395) (lf 140752454778892) (lf 2056395) (lf 2056395)) (lf 14020088513050675347548)) (node (node (lf 1220629) (lf 1080950782188306456) (lf 1220629) (lf 1220629)) (node (lf 17248559293) (lf 13691781196) (lf 17248559293) (lf 17248559293)) (node (lf 7852564517) (lf 1153024871048380472) (lf 7852564517) (lf 7852564517)) (lf 3227925)) (node (node (lf 12819095703) (lf 9150503878454858579992) (lf 12819095703) (lf 12819095703)) (node (lf 8634004080183119200394) (lf 8265096208204882935862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1639370194860933196) (lf 3309923)) (node (node (lf 103915460010125) (lf 9298086841542593069086) (lf 103915460010125) (lf 103915460010125)) (node (lf 102762974726248130400632852) (lf 131955623985236) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664576213) (lf 954870333990141982))) (node (node (node (lf 900812293645844612) (lf 136352529645688) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9224218816401005428890) (lf 954875282731991116) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16980353237) (lf 5460875831733246869512) (lf 16980353237) (lf 16980353237)) (lf 14093884496544365527102)) (node (node (lf 3691241495) (lf 1135001674298916888) (lf 3691241495) (lf 3691241495)) (node (lf 125907840344261) (lf 116561923440716) (lf 125907840344261) (lf 125907840344261)) (lf 16577798375) (lf 3162407)) (node (node (lf 1351843) (lf 1144046256949018648) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898083468) (lf 1116998273187381306) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 9298240007368016167116) (lf 3506553)) (node (node (lf 2886000655) (lf 1573032) (lf 2886000655) (lf 2886000655)) (node (lf 974919) (lf 1080980472223924296) (lf 974919) (lf 974919)) (lf 8523800691) (lf 123156846370912)))) (node (node (node (node (lf 1597575) (lf 14228676692) (lf 1597575) (lf 1597575)) (node (lf 101717107957927) (lf 1135020367070330958) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973286937) (lf 9372081008709192351820) (lf 5973286937) (lf 5973286937)) (lf 136905641238745)) (node (node (lf 918828891447050372) (lf 1135019267223158860) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228341791) (lf 136355549380728) (lf 4228341791) (lf 4228341791)) (node (lf 17248821465) (lf 1153025967338799112) (lf 17248821465) (lf 17248821465)) (lf 141304358904001)) (node (node (lf 14563877013) (lf 1080963976328036376) (lf 14563877013) (lf 14563877013)) (node (lf 15503777927) (lf 139653010145376) (lf 15503777927) (lf 15503777927)) (lf 132506789388457) (lf 3293511)) (node (node (lf 1035920284480454790) (lf 1135001674701570078) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6510223439) (lf 1080980471284400186) (lf 6510223439) (lf 6510223439)) (lf 132507192107241) (lf 10200834072))) (node (node (node (lf 13221568645) (lf 17047249022) (lf 13221568645) (lf 13221568645)) (node (lf 136902151184567) (lf 837769597792239670) (lf 136902151184567) (lf 136902151184567)) (node (lf 1007691) (lf 9372062998708729348180) (lf 1007691) (lf 1007691)) (lf 16980599027)) (node (node (lf 122893) (lf 138554572824700) (lf 122893) (lf 122893)) (node (lf 864796144299327646) (lf 139650191573046) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1990891) (lf 1153014972625010702) (lf 1990891) (lf 1990891)) (lf 3187075)) (node (node (lf 1220749) (lf 927847086555775000) (lf 1220749) (lf 1220749)) (node (lf 8560226109437932765320) (lf 131954281726006) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846266603) (lf 3391835)) (node (node (lf 10994736881380117200906) (lf 8264961087021922041886) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1080987069898670280) (lf 1117002671636545608) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16577880243) (lf 94568603475998))) (node (node (node (lf 13355835527) (lf 1116994973108994106) (lf 13355835527) (lf 13355835527)) (node (lf 105016045559987) (lf 1116994973712973882) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810525) (lf 140751649833016) (lf 1810525) (lf 1810525)) (lf 114852565098911132447113276)) (node (node (lf 1243039678253408274) (lf 11275534360) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 581699) (lf 1966272) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 7674701321951836094524) (lf 15638241445) (lf 15638241445)) (lf 3424537)) (node (node (lf 1302681) (lf 9150512885654113337368) (lf 1302681) (lf 1302681)) (node (lf 59928551661581) (lf 9150593966940080570422) (lf 59928551661581) (lf 59928551661581)) (lf 139104127639757) (lf 3228009)) (node (node (lf 1062952877763674276) (lf 9371954882630858309662) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8117540287063797563540) (lf 136355549544568) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 139104664461525) (lf 1135014319085289502))) (node (node (node (lf 2885804043) (lf 139651064529022) (lf 2885804043) (lf 2885804043)) (node (lf 173731159187514) (lf 1135019267827138636) (lf 173731159187514) (lf 173731159187514)) (node (lf 2072797) (lf 7010402333927667777544) (lf 2072797) (lf 2072797)) (lf 141304358887615)) (node (node (lf 12282159251) (lf 12886147096) (lf 12282159251) (lf 12282159251)) (node (lf 125908377247941) (lf 138552156323916) (lf 125908377247941) (lf 125908377247941)) (lf 16040911015) (lf 3227955)) (node (node (lf 160531180961796) (lf 11275583518) (lf 160531180961796) (lf 160531180961796)) (node (lf 100948774286038799349235726) (lf 7822320309438543102010) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1957999) (lf 3375485)) (node (node (lf 1466419) (lf 14228455508) (lf 1466419) (lf 1466419)) (node (lf 1777863) (lf 9150593976835685220424) (lf 1777863) (lf 1777863)) (lf 17114800375) (lf 139649520484387)))) (node (node (node (node (lf 1597587) (lf 15033983072) (lf 1597587) (lf 1597587)) (node (lf 105015642742935) (lf 12215222326) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885013) (lf 9371900865823608832078) (lf 16711885013) (lf 16711885013)) (lf 9445854497302812229816)) (node (node (lf 253967) (lf 1135020366734786638) (lf 253967) (lf 253967)) (node (lf 8523341879) (lf 1144050656337707128) (lf 8523341879) (lf 8523341879)) (node (lf 876645) (lf 8707800026287440527368) (lf 876645) (lf 876645)) (lf 141304224686305)) (node (node (lf 2080595979) (lf 864793393237540888) (lf 2080595979) (lf 2080595979)) (node (lf 57729796874311) (lf 138555109113976) (lf 57729796874311) (lf 57729796874311)) (lf 136905372803241) (lf 3342667)) (node (node (lf 128104447402149) (lf 12886196254) (lf 128104447402149) (lf 128104447402149)) (node (lf 6510223433) (lf 1080987068354265146) (lf 6510223433) (lf 6510223433)) (lf 141303419363537) (lf 878301993096364056))) (node (node (node (lf 11074183301) (lf 900827140072210486) (lf 11074183301) (lf 11074183301)) (node (lf 106115288604825) (lf 954863188104085558) (lf 106115288604825) (lf 106115288604825)) (node (lf 1810635) (lf 9298276029010826690656) (lf 1810635) (lf 1810635)) (lf 17114816747)) (node (node (lf 106505) (lf 774706007527112728) (lf 106505) (lf 106505)) (node (lf 1144019321196298398) (lf 113262180548666) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8929278100447367282850) (lf 7674728318260832927758) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3318163)) (node (node (lf 990895282450497676) (lf 1144019868669952024) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 1663051) (lf 1080973873946099766) (lf 1663051) (lf 1663051)) (lf 16040943819) (lf 3408225)) (node (node (lf 1053944578930204834) (lf 9150422816960100646942) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1745107) (lf 131955087114316) (lf 1745107) (lf 1745107)) (lf 68727597867123) (lf 819741997224189982))) (node (node (node (lf 1677795335) (lf 1144021520219095098) (lf 1677795335) (lf 1677795335)) (node (lf 105015911276699) (lf 927851485944463432) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820749) (lf 140751650029648) (lf 6241820749) (lf 6241820749)) (lf 9445872513900345131196)) (node (node (lf 10268876933) (lf 837764098891923480) (lf 10268876933) (lf 10268876933)) (node (lf 1663171) (lf 112163608428616) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 9002947964452679057476) (lf 16443547845) (lf 16443547845)) (lf 3408159)) (node (node (lf 1581209) (lf 9150539907251877609496) (lf 1581209) (lf 1581209)) (node (lf 130306155323533) (lf 9298276005921082507318) (lf 130306155323533) (lf 130306155323533)) (lf 132507057823917) (lf 3195245)) (node (node (lf 516139) (lf 9298275992726942973982) (lf 516139) (lf 516139)) (node (lf 729171) (lf 1144052856703139964) (lf 729171) (lf 729171)) (lf 1117027414004498644) (lf 123158389915744))) (node (node (node (lf 10403045515) (lf 954873085252239432) (lf 10403045515) (lf 10403045515)) (node (lf 139101174472891) (lf 1117005968829251662) (lf 139101174472891) (lf 139101174472891)) (node (lf 778271) (lf 1152999579059339272) (lf 778271) (lf 778271)) (lf 9445881521099734106334)) (node (node (lf 1253401) (lf 116558433779736) (lf 1253401) (lf 1253401)) (node (lf 8412670170696942895236) (lf 16107814990) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1908841) (lf 3506487)) (node (node (lf 774711505958748292) (lf 1134999475678314526) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 131405666967755) (lf 9371846811632964010042) (lf 131405666967755) (lf 131405666967755)) (lf 8523735119) (lf 3359103)) (node (node (lf 133603213631667) (lf 16912810108) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023635) (lf 1144046260170244168) (lf 2023635) (lf 2023635)) (lf 16577880247) (lf 13087719478))))) (node (node (node (node (node (lf 1106053) (lf 1572931) (lf 1106053) (lf 1106053)) (node (lf 8929061901273685835922) (lf 900822191330361402) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973385289) (lf 9371873843126332932172) (lf 5973385289) (lf 5973385289)) (lf 66528440295481)) (node (node (lf 5167489035) (lf 1135017068199903304) (lf 5167489035) (lf 5167489035)) (node (lf 139101174472877) (lf 1117009267364134996) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 7674611221371986198536) (lf 1843297) (lf 1843297)) (lf 141304359002361)) (node (node (lf 10330573011789929414664) (lf 139648178307096) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5302181895) (lf 16107864148) (lf 5302181895) (lf 5302181895)) (lf 1621361843598295112) (lf 3195197)) (node (node (lf 1368103) (lf 900814494077878302) (lf 1368103) (lf 1368103)) (node (lf 8781650092016033906830) (lf 9298077849736501100602) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 140203907735759) (lf 3506559))) (node (node (node (lf 4630618117) (lf 16912449571) (lf 4630618117) (lf 4630618117)) (node (lf 9076653869361651826838) (lf 13825835086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564270233) (lf 9372062995410194464846) (lf 14564270233) (lf 14564270233)) (lf 8523849851)) (node (node (lf 113810124955783) (lf 1135023665269669972) (lf 113810124955783) (lf 113810124955783)) (node (lf 140200686117051) (lf 112162400469046) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892581) (lf 6789041407241773760524) (lf 1892581) (lf 1892581)) (lf 9482770506747171700960)) (node (node (lf 1532059) (lf 8264979098121896673304) (lf 1532059) (lf 1532059)) (node (lf 99135754527527676485877768) (lf 7822257256844736544822) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 9150634525732254580904) (lf 3440975)) (node (node (lf 1044936279962468516) (lf 123155906297886) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 132506252353743) (lf 1135039059975962682) (lf 132506252353743) (lf 132506252353743)) (lf 1153054011597586640) (lf 927831143637172248))) (node (node (node (lf 4764852231) (lf 107215270133818) (lf 4764852231) (lf 4764852231)) (node (lf 1116994424628641944) (lf 1144014372453990454) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1728715) (lf 9372081032898448162936) (lf 1728715) (lf 1728715)) (lf 2072701)) (node (node (lf 12013707411) (lf 7379409281792660979736) (lf 12013707411) (lf 12013707411)) (node (lf 141300197744825) (lf 138550948364346) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852630117) (lf 1153035865225297962) (lf 7852630117) (lf 7852630117)) (lf 3457297)) (node (node (lf 10551960982613777399822) (lf 9371846792941266337816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 15772262603) (lf 7822347328837284118582) (lf 15772262603) (lf 15772262603)) (lf 1941613) (lf 3539297)) (node (node (lf 95119232770189) (lf 9298059819944828796958) (lf 95119232770189) (lf 95119232770189)) (node (lf 64327135043605) (lf 1117005970171428942) (lf 64327135043605) (lf 64327135043605)) (lf 68727329300565) (lf 107215269904414))) (node (node (node (lf 110512261243017) (lf 123158390112352) (lf 110512261243017) (lf 110512261243017)) (node (lf 9224227824150620029098) (lf 1135017068803883080) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980386013) (lf 5239505895649074839560) (lf 16980386013) (lf 16980386013)) (lf 2089087)) (node (node (lf 2080579607) (lf 1008900884732313624) (lf 2080579607) (lf 2080579607)) (node (lf 97926681079912863791333380) (lf 136352864600136) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7047274567) (lf 3178789)) (node (node (lf 319523) (lf 9298167903037351002136) (lf 319523) (lf 319523)) (node (lf 8707800064226900869260) (lf 927847088837476410) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104127590573) (lf 3375481)) (node (node (lf 909351) (lf 138550009200764) (lf 909351) (lf 909351)) (node (lf 974931) (lf 9150512912042392404040) (lf 974931) (lf 974931)) (lf 8523817079) (lf 112163273670732)))) (node (node (node (node (lf 1138823) (lf 13691805772) (lf 1138823) (lf 1138823)) (node (lf 93696104730989123407855638) (lf 16107700392) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120967257) (lf 1135039061183922252) (lf 8120967257) (lf 8120967257)) (lf 113643491687329514818043960)) (node (node (lf 11610988677) (lf 954875284275494988) (lf 11610988677) (lf 11610988677)) (node (lf 4228341815) (lf 1117015864433901664) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457348688) (lf 7674692286165279014920) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 141304358969585)) (node (node (lf 101715094462601) (lf 7600878297068635340824) (lf 101715094462601) (lf 101715094462601)) (node (lf 13490512007) (lf 16107962464) (lf 13490512007) (lf 13490512007)) (lf 136904835915945) (lf 3547567)) (node (node (lf 127005875298439) (lf 1008900885134966814) (lf 127005875298439) (lf 127005875298439)) (node (lf 5436465229) (lf 9150512904345811009594) (lf 5436465229) (lf 5436465229)) (lf 1144046262788374758) (lf 107213659242520))) (node (node (node (lf 9463472261) (lf 17046683683) (lf 9463472261) (lf 9463472261)) (node (lf 171531867463734) (lf 16644407416) (lf 171531867463734) (lf 171531867463734)) (node (lf 761883) (lf 1117024663211278420) (lf 761883) (lf 761883)) (lf 8523833451)) (node (node (lf 113260302033034) (lf 1135030264486920288) (lf 113260302033034) (lf 113260302033034)) (node (lf 140200551866551) (lf 16107618358) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925351) (lf 1153055654421626892) (lf 1925351) (lf 1925351)) (lf 9482770504547611443392)) (node (node (lf 12550627467) (lf 9371783742546483036184) (lf 12550627467) (lf 12550627467)) (node (lf 119310502109321) (lf 9371783759039157452854) (lf 119310502109321) (lf 119310502109321)) (lf 7315742763) (lf 3359063)) (node (node (lf 1400875) (lf 139648580960286) (lf 1400875) (lf 1400875)) (node (lf 132506252353737) (lf 927851487286640712) (lf 132506252353737) (lf 132506252353737)) (lf 16577896691) (lf 1135014318682636312))) (node (node (node (lf 13355786375) (lf 954870335869190202) (lf 13355786375) (lf 13355786375)) (node (lf 34638710399019) (lf 954865387127341114) (lf 34638710399019) (lf 34638710399019)) (node (lf 1663131) (lf 1004417075643023374) (lf 1663131) (lf 1663131)) (lf 14020088513050675347516)) (node (node (lf 46730922074131) (lf 9150296712871999160344) (lf 46730922074131) (lf 46730922074131)) (node (lf 17248559289) (lf 13825998926) (lf 17248559289) (lf 17248559289)) (node (lf 15906709733) (lf 9002866893062316474424) (lf 15906709733) (lf 15906709733)) (lf 3293461)) (node (node (lf 12819095695) (lf 9298077831044803428376) (lf 12819095695) (lf 12819095695)) (node (lf 1679437) (lf 1080980471015964726) (lf 1679437) (lf 1679437)) (lf 139104396091627) (lf 3342691)) (node (node (lf 130304812884133) (lf 9298113863140357341214) (lf 130304812884133) (lf 130304812884133)) (node (lf 134704738771093) (lf 1117009268706312276) (lf 134704738771093) (lf 134704738771093)) (lf 139104933028069) (lf 1008913529518686238))) (node (node (node (lf 900812294652502150) (lf 138551351337084) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1548349) (lf 1008918478260535372) (lf 1548349) (lf 1548349)) (node (lf 1810645) (lf 6124958618387998687240) (lf 1810645) (lf 1810645)) (lf 14093884494345342271550)) (node (node (lf 10671562903) (lf 1144008873553674264) (lf 10671562903) (lf 10671562903)) (node (lf 112713432342661) (lf 123158993305676) (lf 112713432342661) (lf 112713432342661)) (lf 15638257863) (lf 3162411)) (node (node (lf 1368227) (lf 9298275989428408090648) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 1135012671696896058) (lf 1695823) (lf 1695823)) (lf 9298240007368016167084) (lf 3539321)) (node (node (lf 7449436199) (lf 13423149128) (lf 7449436199) (lf 7449436199)) (node (lf 581655) (lf 9298113886230101524552) (lf 581655) (lf 581655)) (lf 8523800679) (lf 123158389948512)))) (node (node (node (node (lf 1204363) (lf 15033172003) (lf 1204363) (lf 1204363)) (node (lf 101717107957911) (lf 136355549347960) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901657) (lf 1080980472626577486) (lf 8120901657) (lf 8120901657)) (lf 136905641107641)) (node (node (lf 1171471) (lf 1135019269370642508) (lf 1171471) (lf 1171471)) (node (lf 8523341883) (lf 138554572636284) (lf 8523341883) (lf 8523341883)) (node (lf 17248821457) (lf 7674728314962298044424) (lf 17248821457) (lf 17248821457)) (lf 141304224751857)) (node (node (lf 7969822186296669536392) (lf 9150404799263056248856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 8486430125394151096454) (lf 16644964472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835899593) (lf 3342663)) (node (node (lf 1035927981061849222) (lf 1144008873956327454) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750395977) (lf 9150539925943575281722) (lf 53331750395977) (lf 53331750395977)) (lf 141303419363565) (lf 10939990040))) (node (node (node (lf 10000375941) (lf 837769597188259894) (lf 10000375941) (lf 10000375941)) (node (lf 101717107875993) (lf 900819992575541302) (lf 101717107875993) (lf 101717107875993)) (node (lf 614427) (lf 9372081013107238862932) (lf 614427) (lf 614427)) (lf 16980599019)) (node (node (lf 122889) (lf 139654084452478) (lf 122889) (lf 122889)) (node (lf 9371810785588751548574) (lf 12886425658) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925315) (lf 7674674275065304383502) (lf 1925315) (lf 1925315)) (lf 3219847)) (node (node (lf 1548437) (lf 131954281480216) (lf 1548437) (lf 1548437)) (node (lf 8560262138234951729288) (lf 1116998272918945846) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726091) (lf 3539291)) (node (node (lf 102815948431499) (lf 9150404802561591132190) (lf 102815948431499) (lf 102815948431499)) (node (lf 1080987069898653896) (lf 1135017070146060360) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16846315699) (lf 94568603738142))) (node (node (node (lf 13356032135) (lf 1116999922454822970) (lf 13356032135) (lf 13356032135)) (node (lf 105016045559979) (lf 1135009372222488634) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510321749) (lf 1004417079266902084) (lf 6510321749) (lf 6510321749)) (lf 14020088509751603462204)) (node (node (lf 1243039678052057092) (lf 1134999475275661336) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 614467) (lf 16644571256) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 1153025970828460092) (lf 16443613413) (lf 16443613413)) (lf 3490073)) (node (node (lf 1581215) (lf 9298086838244058185752) (lf 1581215) (lf 1581215)) (node (lf 100344827939109294114947140) (lf 9298167919530025418806) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127639725) (lf 3260777)) (node (node (lf 1062952877763674252) (lf 1117024659587399710) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 9003002018649834406036) (lf 139654084427902) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9298276040563618513108) (lf 1144021518340046878))) (node (node (node (lf 80396297311661228071944203) (lf 918844288233209928) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 21207416893) (lf 1144026467081896012) (lf 21207416893) (lf 21207416893)) (node (lf 794719) (lf 7231763262812585050120) (lf 794719) (lf 794719)) (lf 140204578889919)) (node (node (lf 12282224791) (lf 109961363914776) (lf 12282224791) (lf 12282224791)) (node (lf 117111747289221) (lf 139651667968076) (lf 117111747289221) (lf 117111747289221)) (lf 16577781927) (lf 3309875)) (node (node (lf 160535408844834) (lf 819747501761806366) (lf 160535408844834) (lf 160535408844834)) (node (lf 100949364644900102929465358) (lf 1080973874214535226) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 69826438324303) (lf 3391869)) (node (node (lf 11289668611578869858322) (lf 15033761888) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 2023641) (lf 9298167929425630068808) (lf 2023641) (lf 2023641)) (lf 16712130791) (lf 12214255651)))) (node (node (node (node (lf 7158066364012550996100) (lf 1966243) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7010591510958326464662) (lf 12483657786) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368537) (lf 9150593980134220103758) (lf 14564368537) (lf 14564368537)) (lf 9187586568371679461560)) (node (node (lf 5301854223) (lf 1135020368882270286) (lf 5301854223) (lf 5301854223)) (node (lf 69823216672799) (lf 1144052855360962684) (lf 69823216672799) (lf 69823216672799)) (node (lf 942181) (lf 8781587002582412951560) (lf 942181) (lf 942181)) (lf 141304224686273)) (node (node (lf 3959676955) (lf 7379535382582227583000) (lf 3959676955) (lf 3959676955)) (node (lf 57729259986953) (lf 139654620758136) (lf 57729259986953) (lf 57729259986953)) (lf 132506789159081) (lf 3391821)) (node (node (lf 101716168319113) (lf 109961766567966) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912858317001) (lf 9150593969139103825978) (lf 114912858317001) (lf 114912858317001)) (lf 1153054011731837160) (lf 837759151089598488))) (node (node (node (lf 13221666949) (lf 918841538581725238) (lf 13221666949) (lf 13221666949)) (node (lf 136902151184553) (lf 1008906383632629814) (lf 136902151184553) (lf 136902151184553)) (node (lf 2056413) (lf 9372063005305799114848) (lf 2056413) (lf 2056413)) (lf 17114816699)) (node (node (lf 663565) (lf 86871619387416) (lf 663565) (lf 663565)) (node (lf 106115691421881) (lf 116560715481146) (lf 106115691421881) (lf 106115691421881)) (node (lf 1876069) (lf 8781587005880947834894) (lf 1876069) (lf 1876069)) (lf 3326211)) (node (node (lf 1302559) (lf 7600959361861928157208) (lf 1302559) (lf 1302559)) (node (lf 5302231115) (lf 8265060179407863906358) (lf 5302231115) (lf 5302231115)) (lf 16040943787) (lf 3440993)) (node (node (lf 1053936882281627786) (lf 927847086958428190) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1728707) (lf 1135019269169315916) (lf 1728707) (lf 1728707)) (lf 68727329415253) (lf 819744752982736926))) (node (node (node (lf 1677795333) (lf 109964250579016) (lf 1677795333) (lf 1677795333)) (node (lf 138001528610995) (lf 954873083708735560) (lf 138001528610995) (lf 138001528610995)) (node (lf 8389369941) (lf 140752455336016) (lf 8389369941) (lf 8389369941)) (lf 9445872513900345000124)) (node (node (lf 14295441557) (lf 900814493675225112) (lf 14295441557) (lf 14295441557)) (node (lf 1613893) (lf 113263120072776) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 1153035866970128452) (lf 16443547813) (lf 16443547813)) (lf 3440927)) (node (node (lf 1843353) (lf 9298113859841822457880) (lf 1843353) (lf 1843353)) (node (lf 130305886822541) (lf 9372062982216054931510) (lf 130305886822541) (lf 130305886822541)) (lf 139104396091597) (lf 3482023)) (node (node (lf 352271) (lf 9372062969021915398174) (lf 352271) (lf 352271)) (node (lf 729159) (lf 1080976074177347656) (lf 729159) (lf 729159)) (lf 1135041812513980628) (lf 1409187))) (node (node (node (lf 11476787339) (lf 1008916280780783688) (lf 11476787339) (lf 11476787339)) (node (lf 12685107373) (lf 1135020367338766414) (lf 12685107373) (lf 12685107373)) (node (lf 1843423) (lf 7674512142180183867400) (lf 1843423) (lf 1843423)) (lf 9445881521099733975230)) (node (node (lf 31337759301653) (lf 123155503644696) (lf 31337759301653) (lf 31337759301653)) (node (lf 8412670172895966150788) (lf 136353267253326) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13282196222757368004680) (lf 3178809)) (node (node (lf 1026915284316102818) (lf 1144006674933071902) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 131405532717199) (lf 7600977394952135344186) (lf 131405532717199) (lf 131405532717199)) (lf 140203907735787) (lf 3383707)) (node (node (lf 837769598262853778) (lf 17047027838) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 2023623) (lf 9298276015816687157320) (lf 2023623) (lf 2023623)) (lf 17114783975) (lf 12483584058))))) (node (node (node (node (node (lf 1138821) (lf 1597632) (lf 1138821) (lf 1138821)) (node (lf 1499191) (lf 131953878958138) (lf 1499191) (lf 1499191)) (node (lf 8120901717) (lf 1080987069562224716) (lf 8120901717) (lf 8120901717)) (lf 66528306077753)) (node (node (lf 11610988683) (lf 1135017070347386952) (lf 11610988683) (lf 11610988683)) (node (lf 16980123837) (lf 1135023665873649748) (lf 16980123837) (lf 16980123837)) (node (lf 12986944728738600517712) (lf 8781415865796572561416) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304359002353)) (node (node (lf 10330573028832560988180) (lf 6863008534118911098904) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 98531217785703672605851654) (lf 136353669906516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136905372803303) (lf 3244349)) (node (node (lf 10847144912192639614982) (lf 918828892587393054) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1712209) (lf 9371864826031473524794) (lf 1712209) (lf 1712209)) (lf 140203773485263) (lf 3539327))) (node (node (node (lf 2483200005) (lf 16912769148) (lf 2483200005) (lf 2483200005)) (node (lf 9076653868811560468630) (lf 14228488276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711884953) (lf 9372081009808703979598) (lf 16711884953) (lf 16711884953)) (lf 8389615723)) (node (node (lf 86871016292486) (lf 1135023667417153620) (lf 86871016292486) (lf 86871016292486)) (node (lf 140200686117047) (lf 113261912113206) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925349) (lf 7674485122781442850828) (lf 1925349) (lf 1925349)) (lf 9482770506747171700928)) (node (node (lf 10671579283) (lf 1080966175351324696) (lf 10671579283) (lf 10671579283)) (node (lf 99135754527527676485861384) (lf 1080966177364590646) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1925227) (lf 3457359)) (node (node (lf 1044928033423917192) (lf 16107421726) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123709085556937) (lf 9298276008120105762874) (lf 123709085556937) (lf 123709085556937)) (lf 1990771) (lf 927848735823216664))) (node (node (node (lf 9597689991) (lf 900827140340645946) (lf 9597689991) (lf 9597689991)) (node (lf 1116998273120665752) (lf 900822191598796858) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 2056403) (lf 950373879711924232) (lf 2056403) (lf 2056403)) (lf 68727732084797)) (node (node (lf 12013723795) (lf 7600770210677578252312) (lf 12013723795) (lf 12013723795)) (node (lf 17248559295) (lf 139650460008506) (lf 17248559295) (lf 17248559295)) (node (lf 7315693637) (lf 1153035865762168882) (lf 7315693637) (lf 7315693637)) (lf 3522833)) (node (node (lf 10551960982613777367054) (lf 8265060162915189489688) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 13758980235) (lf 1080977172481032246) (lf 13758980235) (lf 13758980235)) (lf 68726792478797) (lf 3162467)) (node (node (lf 130303739125925) (lf 1080976071358775326) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726248130400632900) (lf 1135020368680943694) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104933028083) (lf 900827138461597726))) (node (node (node (lf 756688309476966532) (lf 16107724992) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 9224227824150620029082) (lf 1144024268058640456) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843421) (lf 7674476113383164837896) (lf 1843421) (lf 1843421)) (lf 14093884496544902529118)) (node (node (lf 3691192343) (lf 131952939302936) (lf 3691192343) (lf 3691192343)) (node (lf 97926681115943859833552900) (lf 138551887888456) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7047274535) (lf 3195173)) (node (node (lf 352291) (lf 9371954879332323426328) (lf 352291) (lf 352291)) (node (lf 8707854109071898132620) (lf 954868686601748538) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 130307497500845) (lf 3424633)) (node (node (lf 516111) (lf 12215189558) (lf 516111) (lf 516111)) (node (lf 679959) (lf 9298086864632337252424) (lf 679959) (lf 679959)) (lf 8121147495) (lf 116559776604244)))) (node (node (node (node (lf 1204359) (lf 13826023502) (lf 1204359) (lf 1204359)) (node (lf 93696104703966975552176150) (lf 131955086917708) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288921) (lf 9298276018015710412876) (lf 6510288921) (lf 6510288921)) (lf 13872496543862660726840)) (node (node (lf 13758472325) (lf 1008918479804039244) (lf 13758472325) (lf 13758472325)) (node (lf 34638576148511) (lf 1135030262943416416) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457315920) (lf 7674701293364533772296) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 141304358969537)) (node (node (lf 10268876937) (lf 7822239225953552613400) (lf 10268876937) (lf 10268876937)) (node (lf 15503843527) (lf 136354475212896) (lf 15503843527) (lf 15503843527)) (lf 136905372803301) (lf 3195205)) (node (node (lf 819747502366670982) (lf 131952939352094) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 53331750412361) (lf 9298086856935755857978) (lf 53331750412361) (lf 53331750412361)) (lf 1080995317913796814) (lf 94568939978776))) (node (node (node (lf 10000343173) (lf 17046986878) (lf 10000343173) (lf 10000343173)) (node (lf 106115288719529) (lf 16912842876) (lf 106115288719529) (lf 106115288719529)) (node (lf 680011) (lf 1135039061720793172) (lf 680011) (lf 680011)) (lf 8523833403)) (node (node (lf 113260302033030) (lf 1144037463741677664) (lf 113260302033030) (lf 113260302033030)) (node (lf 140200551866527) (lf 136351656640566) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990887) (lf 7674593210272011567118) (lf 1990887) (lf 1990887)) (lf 9482761497348356702400)) (node (node (lf 1269901) (lf 900825488791502872) (lf 1269901) (lf 1269901)) (node (lf 8560262142083443769540) (lf 927847088569040950) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 7449960523) (lf 3424599)) (node (node (lf 3959775243) (lf 6863008537417445982238) (lf 3959775243) (lf 3959775243)) (node (lf 1008921229322191048) (lf 954873085050912840) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16846332147) (lf 1144003925751349272))) (node (node (node (lf 10134610055) (lf 131953878917178) (lf 10134610055) (lf 10134610055)) (node (lf 34638710399003) (lf 1008908582655885370) (lf 34638710399003) (lf 34638710399003)) (node (lf 2056347) (lf 140752454795278) (lf 2056347) (lf 2056347)) (lf 14020088513050675216444)) (node (node (lf 46730922074117) (lf 9297870665461944008728) (lf 46730922074117) (lf 46730922074117)) (node (lf 1153027620231151800) (lf 14228652116) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16443580645) (lf 1153035866164822072) (lf 16443580645) (lf 16443580645)) (lf 3375385)) (node (node (lf 105014031999119) (lf 9371864807339775852568) (lf 105014031999119) (lf 105014031999119)) (node (lf 59928551710789) (lf 9298113876334496874550) (lf 59928551710789) (lf 59928551710789)) (lf 132507057873101) (lf 3178857)) (node (node (lf 130303739076749) (lf 9150593953745941037086) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 1135023667215827028) (lf 134704470204565) (lf 134704470204565)) (lf 139104933028053) (lf 131954482855966))) (node (node (node (lf 900812294652502148) (lf 138551552901244) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 21206900794) (lf 131955086950476) (lf 21206900794) (lf 21206900794)) (node (lf 16980353229) (lf 6567680476157833232392) (lf 16980353229) (lf 16980353229)) (lf 115457101795695841518534718)) (node (node (lf 12282175639) (lf 100065759117336) (lf 12282175639) (lf 12282175639)) (node (lf 125908377215173) (lf 16107798604) (lf 125908377215173) (lf 125908377215173)) (lf 15638257831) (lf 3244331)) (node (node (lf 1400995) (lf 9372062965723380514840) (lf 1400995) (lf 1400995)) (node (lf 61028197556295) (lf 1144019870951653434) (lf 61028197556295) (lf 61028197556295)) (lf 8855504637150434525356) (lf 3187075)) (node (node (lf 7449436175) (lf 13691584588) (lf 7449436175) (lf 7449436175)) (node (lf 974871) (lf 9371900862525073948744) (lf 974871) (lf 974871)) (lf 8523800631) (lf 16107536547)))) (node (node (node (node (lf 1335435) (lf 15033720928) (lf 1335435) (lf 1335435)) (node (lf 105015642841255) (lf 139654084231294) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101272277) (lf 9150539936938691559502) (lf 15101272277) (lf 15101272277)) (lf 9445854497302812360920)) (node (node (lf 2080497675) (lf 1144026466477916236) (lf 2080497675) (lf 2080497675)) (node (lf 69823216705567) (lf 139654084264062) (lf 69823216705567) (lf 69823216705567)) (node (lf 9445746397716005191888) (lf 1153029265873731592) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 141304224751841)) (node (node (lf 1269787) (lf 9297978751853001097240) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 16913399932) (lf 1646665) (lf 1646665)) (lf 136904835899561) (lf 3375433)) (node (node (lf 101716168335525) (lf 100066161770526) (lf 101716168335525) (lf 101716168335525)) (node (lf 5436448841) (lf 9298113878533520130106) (lf 5436448841) (lf 5436448841)) (lf 141303419363561) (lf 13087473688))) (node (node (node (lf 11074117765) (lf 105565331415094) (lf 11074117765) (lf 11074117765)) (node (lf 136901614297257) (lf 918834391085056054) (lf 136901614297257) (lf 136901614297257)) (node (lf 1007643) (lf 1117024664016584800) (lf 1007643) (lf 1007643)) (lf 16980598971)) (node (node (lf 5435940873) (lf 1135043456478969976) (lf 5435940873) (lf 5435940873)) (node (lf 1144019871287689374) (lf 109963645616186) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1990851) (lf 1153022669206519822) (lf 1990851) (lf 1990851)) (lf 3252619)) (node (node (lf 1810581) (lf 1116998270905679896) (lf 1810581) (lf 1810581)) (node (lf 8560262142083443769480) (lf 1135012671428460598) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726059) (lf 3318163)) (node (node (lf 129205167038635) (lf 9297978755151535980574) (lf 129205167038635) (lf 129205167038635)) (node (lf 696403) (lf 1144024269400817736) (lf 696403) (lf 696403)) (lf 9224480056519836713138) (lf 10940039198))) (node (node (node (lf 7305658333200028598407) (lf 1135009371618508858) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 103916399648939) (lf 1144016571477246010) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510321741) (lf 1044951125986181200) (lf 6510321741) (lf 6510321741)) (lf 141304224719037)) (node (node (lf 10268876947) (lf 11543969816) (lf 10268876947) (lf 10268876947)) (node (lf 1614019) (lf 16913006716) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 1153035866433257532) (lf 15906676933) (lf 15906676933)) (lf 3522841)) (node (node (lf 1843359) (lf 9371873814539030609944) (lf 1843359) (lf 1843359)) (node (lf 100344237589254090412032012) (lf 9371954895824997842998) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104396091621) (lf 3309929)) (node (node (lf 1062952877763625100) (lf 1135039058096914462) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9002984002601856041108) (lf 1135043458425127032) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1135043461982863588) (lf 107214598897718))) (node (node (node (lf 9597722763) (lf 927851487487967304) (lf 9597722763) (lf 9597722763)) (node (lf 106115557187757) (lf 954876382243618894) (lf 106115557187757) (lf 106115557187757)) (node (lf 778319) (lf 7674485120582419595272) (lf 778319) (lf 778319)) (lf 140204578824383)) (node (node (lf 12282159239) (lf 112160387203096) (lf 12282159239) (lf 12282159239)) (node (lf 8412670172896167502018) (lf 116562057658446) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15503777959) (lf 3359031)) (node (node (lf 95119098552453) (lf 837761900271321118) (lf 95119098552453) (lf 95119098552453)) (node (lf 100949364644900102929432590) (lf 9150485882748046737466) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8523735147) (lf 3416479)) (node (node (lf 11289920815357227327522) (lf 1966248) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1777815) (lf 1117024662405972040) (lf 1777815) (lf 1777815)) (lf 16712130743) (lf 12215148598)))) (node (node (node (node (lf 1089541) (lf 1966275) (lf 1089541) (lf 1089541)) (node (lf 9076653869361651925158) (lf 1573036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 1117024662808625230) (lf 15101272265) (lf 15101272265)) (lf 9445854497302006923448)) (node (node (lf 647183) (lf 131955624009812) (lf 647183) (lf 647183)) (node (lf 8523341855) (lf 102266795671606) (lf 8523341855) (lf 8523341855)) (node (lf 876647) (lf 9002947931467330224136) (lf 876647) (lf 876647)) (lf 141303956250849)) (node (node (lf 1302683) (lf 7527109335172172431384) (lf 1302683) (lf 1302683)) (node (lf 57729796874309) (lf 139654889193596) (lf 57729796874309) (lf 57729796874309)) (lf 136904835670185) (lf 3539277)) (node (node (lf 128105521160357) (lf 112160789856286) (lf 128105521160357) (lf 128105521160357)) (node (lf 123709085573325) (lf 9298167921729048674362) (lf 123709085573325) (lf 123709085573325)) (lf 1085498367919587536) (lf 107215269855256))) (node (node (node (lf 13221798021) (lf 954863187500105782) (lf 13221798021) (lf 13221798021)) (node (lf 136902151184537) (lf 131953610555446) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810587) (lf 9372081019704308629600) (lf 1810587) (lf 1810587)) (lf 16846315707)) (node (node (lf 663561) (lf 6715326495137909162008) (lf 663561) (lf 663561)) (node (lf 12953575613) (lf 123157785346106) (lf 12953575613) (lf 12953575613)) (node (lf 7315726437) (lf 9002947934765865107470) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 34636696870935) (lf 7822320290746845429784) (lf 34636696870935) (lf 34636696870935)) (node (lf 5167996939) (lf 1080976072969388086) (lf 5167996939) (lf 5167996939)) (lf 16846250155) (lf 3473761)) (node (node (lf 8633913990596238000266) (lf 131954281529374) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1990867) (lf 1144026468424073292) (lf 1990867) (lf 1990867)) (lf 68727597867109) (lf 819741998096760862))) (node (node (node (lf 4899151881) (lf 112163273834572) (lf 4899151881) (lf 4899151881)) (node (lf 105015911211163) (lf 1008916279237279816) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369933) (lf 140753327874156) (lf 8389369933) (lf 8389369933)) (lf 9445872513899808129212)) (node (node (lf 14295408773) (lf 918828892184739864) (lf 14295408773) (lf 14295408773)) (node (lf 46734412161093) (lf 116561655005256) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 1153052360450097232) (lf 15369543845) (lf 15369543845)) (lf 3473695)) (node (node (lf 1843393) (lf 9371900836136794882072) (lf 1843393) (lf 1843393)) (node (lf 130306960629901) (lf 9372080996614564446262) (lf 130306960629901) (lf 130306960629901)) (lf 139104396091565) (lf 3391859)) (node (node (lf 909355) (lf 1409192) (lf 909355) (lf 909355)) (node (lf 974937) (lf 9298077857433082495048) (lf 974937) (lf 974937)) (lf 1135043461982748884) (lf 107214598930486))) (node (node (node (lf 13624270987) (lf 131954818441288) (lf 13624270987) (lf 13624270987)) (node (lf 139100906021037) (lf 1144027566593523790) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827023) (lf 7674584199774221926408) (lf 1827023) (lf 1827023)) (lf 9445881521099197104318)) (node (node (lf 31337759301641) (lf 16107372568) (lf 31337759301641) (lf 31337759301641)) (node (lf 1630279) (lf 138552290541646) (lf 1630279) (lf 1630279)) (lf 1621361843598311524) (lf 3211577)) (node (node (lf 8412490009117514285188) (lf 11544018974) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8781650092566125297862) (lf 8265060181606887161914) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192090831) (lf 3408255)) (node (node (lf 1089973376620322978) (lf 837769597523804214) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2023575) (lf 9372062992111659581512) (lf 2023575) (lf 2023575)) (lf 17114783927) (lf 13087752250))))))
set_option maxRecDepth 524288 in
private def p23230 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x463f816302e613540008c7f003e00ac0138023192a31f463382d7079e0bf2095c163099605d2058c6e90ec61c1c1374071801e07f2012c419080100060c18025030e066c64c81971916000464281c3040e34cc644807104a206c464681cd0396326c63384bf016208b437f87010d6a1ae43ad87550a9612641a68353062e198a058c001190a070c6998c8900e20944646824903be32740ed8c8f004a061c0cd8c99032e322c3018607193e328432b82c10ce61aa40ab82b680e300040e18d3319123214103818302ce01c4250852d03ee326c37881cd0d66196a038c001038634cc6448207004a060c0bc8187033632640cb8c8b190a059c05881cd039e3234633807103661bb437786b30d6e1bf438186f3045a09c40fb86030c0e19142d385d7193d02c60008c8503b6323c0128187033604ac55a80b1158104ae0128187038606240c580011a6632140ee8c7703b6323c0c1817702f205ac150880704be072c03b812b1a15097e000818304fa07520e2c61907ea18820c1c1c5191a060c50f42558ec61d4a0e1c187000232140b581c2843704b4095c12b003907160c3826d000232140b58a1f038a32241288a1d024e0a840e141c5800232140e2820b83b6323a0e2c187000232140b582170387077c0ee8c9d037f31dc279819f80a206520c3c00103b1060e1658ca081931ac40014001800200940b581871902066c06481bd0a6e14f40c140c984aa00060e28c67000201f468a40b1858e1692000c1c518ce34540b58001190200940e181c703363124623817902ee07140cf80b10b3e2b4c64e81e9191e0b1c65040b180a213cc29e8cfb032a02c425d81fb0191067e6338c9b05ae32541b283531019032625b863f003a04ac13340b180a213cc0ca8cfb04b2098412f82a104360aac40380b1003a0df4064813708a100060008025030a06a40cf853d03c2323c0bdcca109d2165c0bd400182d60004124820b0a7a07040df81c500fa345a0dfc20b0a7a0004124816b037e095600380790e9900061058001191200940cb8c8104aa061c0e28d1684ab00940cb8c8102d601f467d82590d81000601281971902061c10581c50002345a105c025032e32040cfc1e5193900060128197190200041058c8f040e067c65041f58d961d8c383419f858a19cc0a682b8830f05ac68d41838b3e28aa000c255004a067c64c81971902139c0b2816b03ee34b40fa849d094216a463e8001193e00ec0c384dd03061bac0e381c50d66326c63387590a750956012819719020954360c1e1191d0956012819719021bc43598d4104aa196e32d8c8c8cc734a464a465b8e0609ba17ec35d05f919260b58ce689a7042436086d686d7112c1b3418182d6134c0c0403f8cb610f43314025988e27bc64f8025007631f401f8c95078a00ec01f836b13e5009601282e789b205fe0b5818082fb0b5c17e40259a7200920bdc6730b1900960bd8c8d13de327c64d864902fa05fc633816b192a009463e803b030100961a9802505a2192426283c504ea0b9c388870682ff05ec64689ef193e05ac01b817f039e326c324818102fb134c4fb89eb02fa27ea0bfc17b191a27bc64f816b02fe134c26c8c9b0c92278c4f089e502fb1a742d2417b9a7232540be84d9193605ec633836506a634f4511417b82d600dc0e5817a82fb05ac0be8d3d838634f26a0c16b03ca078c69fcc9d18ee01f467d49ef9a7a34fc0e284dd038e05ac0c08c67193600fc64a836506a627ba69fc4dd02d605f269ecc8503b2077469e805118ed34f6642816b03b2077c0c984f3193934ee0628d1e9a7305ac01f84df030134de3ac854a9a3b1654650474d82d6060c26f8c9509b2326c633836506a6347468b46bf89461afc3a6453b8a960d341a9853b192934d62c68673194114ce299853508a134ce64281d903b6085c647418d897600740c684bb003a1804698c0f7044934be29b81bc9a5b030c0fa4d2b82d6060a694c2d7007e137c17c4d2785ae00fc26f82fa8d9b096467d46bb8d761b321b5c46d07b10d961b5843b06c934961a383669a471064690c46d07a91c463b187109a3f16c41014d1d80fa1f8c0c184a70379346e0f181e518ee327403e8d198a7a06f268bcc671a2b02cc63b40af8efa1b62056c0ad001a02ba648c5b10bb5321e480805f15c9320e64181df03b63242641cc8703d2320a689c08108a1124623e8493092219ec225837e83b332040ec8c849a23004c00284db05f5343e23e839f06860e02686c53d0b1d342e13583398c8218fc25d433386720fcc199453b85ae0f3c26d82fc8a7314ec29c84509a13109408a41218242048c00e45058e76140e3bb872a8933141424c85029a0f1ddc39d4357867a0d5a338c481080219c422846758902100433a845087d30fbc1f486689a0b11fc1848343073a0e02681c63d0cfd0e9e23e83a708c6125a680c6370cc133fe1a1836099fb18f42da820299f714f40e04cf98db21df43674cf788f60474317814504cb19a4131c6e10e861e120dcc1b9037a049429f854108a1049e132844f04c503c6078812702a11486267852099eb154c2b184ba8aab15542b284ba9043208c41084ba99e71054115860a99e311d42018455091533be22b8399091933b6075814299d7115c1cc835699d3115c23a8399090f103c2434ce78076060a672c0c50401) (q (ReplayFast.packedGroup 6 0x31e2d880c7042a080224cc41908d21262336c4790cd9323e2f48cf287a311ac1e841d9890207623a9c4270ea505ce1dd8172830708dc0c140b182de02c2646c1711a3d322e2798d0c991312046814c7f82e233f263ec16f19f50bde16b82f685f70b5c17d45b7877e16da0cac16d0329125e23e8496832705b40c943d987760f621e9c3bb07a50f5e1dd83d686970b6c1a542f985ae0be21c0c47f07010c5616c8314838305bc0e041bb82de06ea0dec16f03790e0e23f838286ff11fc1bf438588fe0e12341c4810d0519ee240867a8cff120433f401f803e3222101c171040508160b88204840305c41004c6782e2339233ec4810cf91a0624086808ddf0aac37746f78c621bda376c2a70dd90e9e20f83a681e3120c078415189060542624c5cf0c35311e0a0843506e5121e20784750212149c24344d3881e33c4269874494ef146430b43d18776174c1e841d98bfa07624f9c5d30b96097a4f7c54d0dad279623f8309080116a623e85a8891711d424546f181ca1bc24f1c47b01ca050a4f0c4f702111dee065849a8eeb18d431984ba8e331da438c47638aae1d8a380c4650e011d8e2a684ba8eb71df423c877b0cd11d663178479052217bc33441dd83ba1d561f083df04c91d4e2fb82390c3d12462a284908e9b1034317829703b91d0e2f4860e8057120c158802a8e831c0c38b43c9876e0f22396c44508011cae29886d687ab106c1ea47278c3e13b420047218be6186a0fec47b03f91c4607281068e1b11ec14e8cec80a3120402844bf861212fa363c70d0d8d1c0e3be8720821705bc697410382160f8408147018d361ae237ec39314ed0f561dd83d489330eec24c41638776058a32cc46f0aba196237cc5f50a0e185a1e8c2ef07a11bde24086850be619f21eac5cf07a91bce34a82128de318a42f286e1852e099623c8264804f1054013421f88ea0a7c04d821f028e1df437087390e86122c3c2842b0cd11bbe24180f50252054236cc34308a1198e23a84590c4a198a10fc6d90ef6050c21b8668804f041c013860a843b08741ff821e84cb09940a146ed8bfe1ace240868b0d651bae21e843f04cd1ba61db85c1079501461568050839b11d4206845903991b9e1dd8d228dab1df437b40b788ea1d943b3876b0efa1da43a186d90e7a1b540a3848f016e0422372c2170ec91b8e3be872d07e11b5e2fc85fd09751b4e32e865f0a6213542b746cd87763482365c43703fd1b062dc860a8d7311f41d6841f092d1ade3c186b58eba1c9a359c6310cf91ac602f81088ce711d42f4862f0522198e33482530915196e1df84508caf017c19246218bee186a30cc62503fd16a623183ab092d132613d84c88b4f0fb4082456d80be04122b5c40b073612221eac46b07a907f60fe80e50e8a050c2a5c70d0dc514ee3b486f88a5b041c293c73d09ef1da436944f58be212ea273c4670935132e239863705021972264c6370cb912fe2c2837e895b039c14784ac84b711d408e84890e721df4072829304b5097612e86d8895b103c23a811d058a050a250c63b0c7212ea24fc4810c7a0abc341449d877611a41ea449b87760f5224cc2e907a1124619d836886bf0eec1e842fd8e861d02162ccf9020d01be186840080db01b4002806e8387143c0e142c189f608a430f42b780be0c8a130c68d0be612042e385cd0c620982138c61f099e1772130c67b04bf15f42c084ba83bb11e40ee425d8efa1ce212dc6d90285077624587390efa1b643bd81dc84b3108c28c861e84af189467881ff04a71ce410bc77d0ef5084e237855d0cbd082e39c8cf083ff11e42f7829d0cd107f6207848a83ef0c2419b41e58396193a0f1c7770ee907861db84030796141467841df8e561ddc36841dd82860fbc33441db8c7a17cc240868f054a19f20ecc4e90cf50736327848b0397341c3ba41c38be6120428384bb0c7615f433d41bf8776174429c84ba8367171c2e684ba833f1d0c37041918e821d0c3b5418f8c4a193a0bdc41b0c3505d6180832282e7106423683d282c711a417483d2816301e468c407389ee13d420040718a7a1632028c63d005717fc33e40278ed6008e3a186d4803f008c00f807102e200040398c8f042e00ac0138051038231dc64281ef193a13cc0c8817b0355014602881630356063a039c07303b63212039c01f02e207a40f38d3e803f09240398c8504ae3234058801e82c713bc0cf40738416092412c825304ba096c642807303be3272039c001191a321400f86e90ec61c1c13886450dce1dc43a886e50ede1bb46238c4900e6149c2968c9b1a3a05d40e1817303a101ce0008c7f190a05c40b181b300e6076469981be838701c464585270936127c2968c9b0ada13542668c9f1932181c27f41b182e234ea00fc00118fe058c00f419b87e60fd4248418789d216320c1c5f70846147c30e41758c8a15ac2528d3482e70d641af845082cf2ad414b899a82570c3400e4071804601c410981710256059c0ca84f3193a077c642825903d2323a0b3c21302e2003c100412b842605c4257819500a231dc0ee8c8504b2079c64740718046084c0b8812b095e01c40ca412b82e2084c0ff402b82e212b42598195001e0812013c171001a00540ca84af0409008e0b88c8103c607640f281e118ee3274647807d0d99007e0958c9f003e326c2648174803f) (ReplayFast.packedGroup 6 0x28a45128a5b87360e4c52d4a259c0e03943408739015e37fc08e8141013a28ac2c28a2494b729842c28a5a9bff1c0c0578a4714a235642c28a4a84e317cc34782a70cfa18e421182709bd3287c0aa8da11bfe25fc50f81db1bd22a1c5408a5d1476293422c8e011aed37a650f81db1bd228f451a8a3308aa38261cd825a9bd3287c0ed8de914520e6c5104de99bd235dc05787391452381e22a82149c0b16141bf4e03948e0e6c5274de994aa293c22e8cf10e7202bc6f44e01815e1ce42b54dff88461a3c2f98dd90c3e147c4ef4dfd815e35dc50e4dfb84ba33c26fcc5b909911b4e31882c305921b4c33f4df784661a646fac2871be70a841674deb815e3772390c2150e7202bc6f542718d1e08cc2ff82710e4137c612b8d7711da076c46d4def81ca370a6f6c985146a299412b8a669bd725fc6f4c0e51bba096c5194de7815e35da6f2c4e90941378e0fc801c9b6f1e443c7868f0be6076c46d8d7711b20a9c119867d0d0236dc30f863b0c72378627484cf097533de10b80af0d96295c08e8cf69bbf18e42ee4ddd853237026edc4a10cf5376611e89de9baf33c46eac28f023a1ce40578c949ba71b845274dd18d7a2a22520c9911482294c08e828f13c5373e28581b28df71bec29d819f0f031e0436541dd823a0a5c31781dc9b9b2a6c4c88d6914a5372e6b48a1c9b93287c6e3c15512fd371614a84788d7b179410f40038d7a000a6e1c28b1b83026c0a34dbf9b7a0a1c318868b08e61cae32f84d50d661cac33f4dbd8d1618c423982870cb936ee26a85da945b28b450e8a1b0ce628c26dcc4d50a6212ea6dbc68f0e4136d612d8a549b6718f41334d73813a35cc1ba4db18a3e187a6d7c0c10282020c08b813a932305544c84dad82aa26026d5c155132936a604e80c09b4f02740a04da588e211426d1c2a7094219f26b4c11d1ad136866d088e3081e2a026d0c409080623926cfc51b0389161e2c485870975366633d867d0ae60a2c6cc83769abb03ac6ae4d9d813a348a6cdc6290e153666394854b0289365e16e83689af735ec0a04d9589b60bda3b6c54b0ed9364e2d785d69b2318f43414d8f86120dfa6c6c5850cf527be2ab89ee9b1711341b34d89813a05126c3c3010ecd0906213851b0482187a6c2c2fb09ae0d9a6acc3011ab133fe1d08cfe9a6f128c69b4d83855a1a0a6c0c68d1aff17cc30f4d7d8d0a18c4692c5f30cf516de0fd85b686830d0400145178a2e12ea044c4730aba0ea40448d248e7f1ad439f4d7b87da0dca6bcc38b0ecd35de147811d192935d61bb837507da35ce21a81409ae3012c0d24d6f85d21d7a6b6c09d0e6135ae29682149ad30a5c4f14d6781ca02740828d6589ee1c9269dc3a31a75358e180809d1ac61c920efc1df0795358e38c83249ac31c6419145a7864e0c941e285a693c327843924d5f81ea17fc15882209a83104c2dc83d905ba0c9c6a0832289f3062c30084f89abb04746794d5b81ca356604e87369aaf0abc6aac63d0cf9354e33e867b051615cc0a3837500df1ad436f404f809e01ba6a8c77508a1353e1fe861e9a9b10cc333470d815e085c365c6cb0e191d2620b87489a970d242bf837e9a9318942f286669a8f026c14f814704c611e2372c1ff0dca323a6a2c02f00d134c60448d308e4b1b7439287369a870a7468e81fe9a830fb430381089a7f1b5c33d4d3d8bca11e23bdc5b90ef50df629c837d06951d0e11587429a770c241c04d358df21dd432e4d3385be3452698c34706c534be073822b021134b62f286629a470c041b94d218aee13fe27f8d1f8e2a1d423a3c0f70e8d34763c28d1b833e051a68cc4210d3e125a34bc4210d2e125a68bc0af0e72122a68ac4550b8234366788d0b8a0a0f1a683c2530915069e0c281a69a070f24281873b042933f62f28cfb8c4a11e267bc28f02850be626d82f88bbf0d0c1bf45d986020dda254c5df09521762679c62f051e0992677c43506e533b62ff867c99cf1a2402841df83be0412672c1891a61327e2dc8c8e993b03243644c9b8b82323a623c10909ee1df639e848e8eef02bc3b8c739091d1dbe2c286310cf51da64f9867a8ecf0cf41b8476189a20bda3afc309065d1d7602684008e9b0bcc1af474b89aa135c30b83fd065d1d2623084968e8f03cc00e41bf8b9206fa39bc477188d1cd623a8cee837305bc0dc46f1823a1bc2399c11d0e99096e207825a83871a340e141e188aa0782339c40d0ce51cc614b8cf6897f0e8c25f456b88ea15aa334c1691a59051623d8144891f11d424742e585a20b921b9c47706e50f2e1db83ca878f0edc1e3448d88ea123223cc4790cd1052623d8148828311ec0a0414788f6051a335c4790cd5199e23c86668cdf11e4337437988ee0de21bbc47706ed0dc623b837086eb11dc1ba47158ee21c52387c7710e1d1c163b887048d8b1d7436243f18ed20fc2397c7690ecd1c763bb872e8d871ddc36140758eee01d2389c7770e391c2e3be871286831c2c1a046bd8e161af2183c737060d128e3b784a281931dbc06445ab8ec216aa397c75f0b55128e3a384a28e371d2c25147158e92128a21cc73508711c4e39884388d871ccc21c43f18e5e0fc21a0c71b06810c1e38983068d7b1c5418340758d8601d2001c6bd000532662f286e18c5e04743704c9581d6050e23d81428913103c10ac4750911))) (q (ReplayFast.packedGroup 6 0x197c09286f30a9a077c13581bd000e005403c80e10275077e633820102760054004809281330a1c0aa8da10c621a2c263809911c6239447388bb11b2236c1098d7711be02bc1cc87391c0d026651484c70d1618c414381550132262c5418a4d042629ac22b839904b502660ef8dbd050e11cc34586310cbe13540aa8da10bb612e425b8dbf051625fc07280991c0e0e6451582131445131e6de828708e61a2c318865f09aa120409282a5191209a4359853102de0fec36b82d185b611420efcdbd050e11cc34586310cbe13546d085f303b61bdc2e3867b058614c40ef84c70da20b443c7879104be239a368c7ed15161fac13044c78fd21f9c1308a8285a3055422a8a5b0e41077e21182590c3e1fbc3f88dce81331ce40578dc0803f36840ef801f11ae287c0aa8099151e26345488a8d04ab0394125c5e501fb18946a34099943e055423a80991316264c3d987b5132236ac1db84550b8234542f2862519e2073433187390e761cf410b850303c61cbc33383cb0c96182c30484c70a5203f427186fd0dc6260c18c824b0a021c7468f409981ca02646e88a848133039404c8a9d0d7a2a6204cc455076e039423a8cf10e721cec39e80af0a06078c39786d10b8234541e580cf019a1bf404c8c9904a9026616880af0fe6026452b46fd849228c412ac5e5031e1b8c304826f0986139412a46d181ca16bc54d42558632093628082550e0d007e0ef8a1f02aa007c15385ff049a239c45d869300a21a0446d85850da22382126c5ff143e0a9c0aa824d1516263434980510d02293c2c28a790da302b404e8341852632e2126c5ff054e05541268a8713162a0c22c869300a21a0452685850dfa096a126c5ff054e05541a089931322263c2e0869300a219f434089830c4618ec2c281cd03762624056809f1966093465c434188aa17fc1538341152a1a4c02886810b0a29f41c98db4868311542ff82a714561a4c028867d0d02188c2c283410b82073413689df0a5708bc167434194f6294c1c9825a8133047431481410e16192c04b809d013214ac1a78340803f055400f88e311ca22ec46c802381d633c46f58738803f055400f898d1316264c4c8835d1b59007e6d0847b01ca23ac00f8a81151e28f452f8a8d076e117411585e900be170408486cf0da2008c37185030ed60f1c18c860c803f23ac0728da1003e2a1c5428a5d1476116451a401f81ca11543a5801f144a29945218a99146b0e6c02f822b090d28960728a251c060e6c5318a411469007e34980e5090209e409282a50c7a322433e826904ce15f42c283fb03e606f40068007010201a42288471075e296c703801f0e72017c0578ddd146923ae6d08a2914722a1c51d8a8308b223ac5268a559baa122a51cc4810e9623ac51c8a55148635dc05787391c0e0e641c98a7314fa29161a184be94731a4c0728a25070e0e4c4ef851d0b4616145258a7b14722906147822b016e326a512ce070e721cf4057872f1482326c50d48eb8d2609e409282a50c7a322433e826904ce15f42fc81bd002a08023a5ca95147e2a4c1aecc9b04e3064467841df943e05546d081df11c6239447588e711761154350827111da095c46c81dd04661d2c46d42718d4211542f981db11b6047431482711be236dc46c8423054e2374340839b0ad615cc2c2873911c21c0c180809d06ed09c6240845508ea0edc36d80af0d861ce419d8e070ad60e4c46e84bf11c1077e50f815512fe368413881df06ba287c5228a8715022a245418459144a07745264a45943e368413881df06ba29145144a4785ba0d8a522c455145628945228a470ad61ce40578dca948f07745234a4588aa299c7048a56944b1a84119874b84f237ca1aeca1f02aa25fc1ae8a2901ca287c0aa8455144a37b4350856b1bb21ce4057874b19ee29140ee8a328e97039450f82791b860b3a0efc271143e05540ef82330bee29445418a8b0e96263a528c6a104b11d2e2fb823308aa1d2c536825914a129b63508a51952e0774528474b846609e415082cf01ca1a846788a970e721be605785af853e37020efc271143e05546d081df131a264c6d68dab06df17bc14d866283bf09c46d081df06bb2a1c5408a3b151217bc14e866283bf039423d842304e2287c6d083b706ba2a2c5478a3d15221a8428c845d0c4a17bc14e81df1bb2293c12c81c51ad204741fe85b90db61b740cf85030d860fc43c283c70cde0b741b7832f074629e20efca8f08ba03946d081df070e0e8c1d48a7914da027419e81470dbe1ad42bd837486bb108c50f8455144a1a8428c8de9070e376412c81c507fa16e419782dd1a19077e28c86a1084609e409285af04b207141fe85b9065e0cdc26d803300b205f40ef8471019604ec1ae85a48b5f14643508423058608f42d185a50a621d2c2b885af0c2e1be41fe85f1065e0cdc16b82ed0976004403345af8bba16bc2d882669bd3146450f86a108aa108c6ec8e0704b2071439c873b0e8a0ff42dc80af0a06078c36383c705ba0cd4197805907460ea46f48a43148a28e451b8625013a192c1a980c09bd303946ee4a25952e2a5412b8a3e84e3287c0aa8da10be61a3c6f482a70d0215cc1388a25131a262c4c2898f08aa0e6c2b585850e7226243818dff8602027c1bb4a2583b628945438a8114ba293422c8e08944b17cc347868103b6) (q (ReplayFast.packedGroup 6 0x189e4808ae5190e104c0848deb0d9d10be36f86b50dba11ec19fc09d06020fc421783728593105408341af882a323c3bd8106835b17a447340c98aaa197a042c5d709b60f4a03ac43d087e09a202ec2c30c4e08ec47e822f1556039c11e8b0f0bd2105440c881504e20f0c11482c902aa269404d8ddd0db61b7427b853b020e042410680cb0186017c02e805b03e62b8406a841902c61b2457680c9010a046c19f8075035a06bc0938abe8ce710640b14627845e2aac14c8155134900d601a803907a5184631889ef0ed1179e36b8680839f00dc0e7427182be09c4581822f155608f458786731622055425482c3059a26942e0829919b115d6314864e860b01dc055427184e219cc11e822f081e0c145578b1b0aea2c742f78663045e08f414d8aae8bc716141a185a306fe142428983fd1bb515d62408305047a15d41cd839907262c545728af1148a2bf22bac271047a0c14583822f155e039c2078e070e7202bc6ee854782aa26a2251c39b14710c861d185850b450c6e207848a860b0c1418d431f8aea128a18dc67316121164138840f09161ce4057822f1552039c0aa8ddd13450c16138840f045e08a422a8cf10e761cf428181e30e5e0c142e08c9b0c160f1c1e586110fea1fe41f785e30bce033c18d831f0642121a18dc4c30a021d3c3a884a30e1e189c17285470c950c16678873d0e5e1cec3898739042e02bc1db8271081e11d4339822f04522ac458b85e901ce323c3a186e30b860c1418d83f502aa26ac6bb86cb158a2c7c31e82a5063b1a4c33e431b85fe13ec22a89df15ce0c6c18e430589ca2c5c412882908aa0e1c5418ae70a020e8c1d4874f15fe2bcc1828a73019e03341e280c9010a0d5a541c387063b0c7424349df866e01642694271847a19cc0af823b045e08a448088fd11f623bc48184ed0bd21704138860a8e970e1c1c5839511f223d42c2851d0b4519ce11d815f047a19cc11788ef11fa1d2c4788155117a375c47d467382be08f411d822f0ce61d2c0aa8abf058628ec4ef4673847a08bc3398aaf160e1d2c0aa8ac31bae26a2339c23d045e19cc5548a830b7205544d18c8f0eca02bc3a58d7715792a0e0aa8673134619cc1178aa9047a039c3a58dbd157a32645854673847a08bc22a8a830b7219cc3a581551b7a2a7c4cb8733156519ce54185b9047a36f454284550ce633c439c80af042e1b2c3a58a8782aa2662542c74b02aa2b1c6eb89ac95072a0c1388c8e834f039c27b853b0212084402c81a69507115411e822f0e96055454f89970e6604745598a3b051637ec4f14a818d3a084a51dc68b147529f62f7866294e711542018a728e9709e423982c3059a049431b874a94f711bc53cc5690cbd29ce1cc8d6a94db0e2c535c33d06e929962dc802694c7157c32f4a5f8c6e099a52ec0eb1bb9296e07380e5132d23ae07388ea949b18c45264a59857a1972529c2a90cf9293e2a288de949b197415e86b29487016419846e58dca0522520c11d051e0b1607582c5192928fe2e08b02947b001c00a80e0947711cc1438dbd0c621acc32f85ad1b75277e4d2811d13bd13b620684ec9473017c2434a358856122a516c66d04a608524acc0eb01ce2332276c407082a2562275c4ed09d61002512c455079528864ad840f18551e46267879093bf26945898abf161e2aac47e80e50bca33ca049c55d0abe024a3adc75b0429073e26c81cf1a5527362418481057514b62968ce893272d3c4e6829d186926463058191832208524c7c5e50bd224624c6c5e50bd22d5a4c5c63d11c619f42d98c66931316c463348ed8c6e197c085826a91d703944da410b8392042a474c42d08560992473c0e7004d239618483a3066d238e0928db285e30bc406f817291c3157467f48df8ae616721a0c0ad01360d0246ec0ad0532026c65c48db846617dc528475b8eb61ce245dc25d1c0d1fce237855d06c11fc62118519065d1fbe175855906c11cae318827b054a1cac26446d38c620b0c16486d30d66197432f855309aa1b5a3f5c1fb0bb91fa600380688c4308cc31047e78602359a3dac07d00391e46266803e803f287c0af801e8dcb01bc1bb40998c4a1b9200fca1f0132007a368c62f1b8902666d0815501321bb436887b5151623944c68a91151a1a7407285e50f22374a3dac6ed02aa1ed447188e7117623b447484550d3a1ccc3c888da8f6b1bb40aa87b513162a245418a8501ca1a743c88c9914991ed6376815514561a743c887b5132236ac4c185e50c5e33c439c82171b891ed63da8dfb01ca1bb435e8dcc8f6b37ec3768a570f67047414989e28f230a1c23981250c6e0a843a5c4cb0cbe099c26a8c908da328a404c85f704661a6437681550da2238c47388bb11da115412c8df711ba236c2b5811d052e1ce4057872181360512368c099144e0a1c0aa8a2b12fe08cc2fb869904b2115436880af0e7215ac51046d184661a646f782ce8133026451481550da2238c45d88d90e4223b2368ca270da21d2c22a8a2c8e9705543a589911b5a263c34e8cf109961cf42dc872f191d1d2e31b8125050e11cc3a5869d0426132c6788739015e37bc13385b103bd1e3e0728dc08e972a5c51f872199e21c1e38687388da3055436882bb0e0d1c761d083828e0f0a1c34c8dd9059d1bf61cc839b14b11b4651586990996171c14384730c6e) (ReplayFast.packedGroup 6 0x1e40854a7380f209aa476c07911d9296e08e89e294b3146c3554a558902120c4228873052e1f12526c2971641291624181670902120c4e1829316dd25d64ba897d0532280a4bac29f053625d24bcc47f0906027c04d8978947317bc6ae4a1188b207724f9c40b07ad277e22a81dc93070e4c50849498806381a475c393091d23a602380a88ae30a4c08e88e68adf109c30f44d9852a0a7c4c141c789b2071c2b7869d0ae1239e04e83930eee051245dc57b0cd520a6180838f06e5209620d846b0b9e0d7a40cc583061e0dfa406c46906860e842ac82f306c11fe62378d508feb0e346d44757899a135430b474f88160e3c10a474b8816123a395c3dd07da085412e81428e0f11c4048813a8da71e0c3c286b505fa0dc41ee82148d9706ec0e0807903ad15be29b84d9038e15ba360c0dd07a5135e26b84db007d158e23785630cbd01ee03d80a68d670d6c1d84649821e019a313c01100261b5a308c4031175183634582870dee1bb416785e382b616ea2dfc39f092d09c613882448b77008412241918322183a2a3c4d90c9108ee1cc894880bb103424540218476017401084ad82aa22f219fc375060f10a410a42d3819619ca107c4570429059605280a300390176010822f00ba05544cb405d804208f42a3815f00ba0084138822902aa069c4ce846d02c9069e207839b00be123c2938d2e82cb039c20c8169035a267c0b1c73d19d1046e16984e5060e1d5c2804043896212d42c7402182be017423a8271078608a4313840d02c617a4075804308b2008408d84c9091620b4107411b8042057c02e862702c608ec06ac4c91209008606a823b11fe0b3413883c302be017423a8627081a058c2f480eb0452010c22c848b0e7a13dc0848739015e1b540b282c900420a2c06a8d77034e046c0d641a787ea19f431e8ac0823711b413840d582be017402184590c4e058c166840d04e20f0c11d822901aa069c10a811b0452189c0af805d008610340b18459047609c41e182cd01aa069c10a8739015e03ac6bb88f1054a18f433f858511f20a640508146834f069c3a588f6834f03ac2f4840d08ea069c24540d5881a0cfc06a811b091503563ca879701aa0e4c47c433f81d617a42068475042a1ce439e87030e5e182c2dc849902361e543cb88f501aa0cfc47c43d1813a0dca08dc5e901d61ce436a81650e7a13dc057840d08ea0f0c08d42bd851615cc64440d58742178a021c04302be017431381630476240c206847504e208a406a8ae7102a209407585e90786083e39c873d015e13dc08d40d5808608a4138815f00ba189c16681630476240c58b84c9163e209407585e9081a11d41e1851d02d20c84579820f15fe122c1c584870e721cf405784f701aa0b22021c043095a0af41e8815f00ba189c0b184ad09922bd40af805d0c4e058c264840d04e208a4247816907362ba2264c0eb0bd2103414e88e907ad12b6138846b02c603ac31385e9059a057c02e840d047608a4482829d095a23a424543d182c6057c02e8627081a08ec22b83d107ae2412256c5e90e721cf410b872f0eb2182c6fc88f087af1c1c24543d182be017422b8627081a122c15ec15f00ba09c40b180eb0c4e17a42068475078608a40d3c7390e7a02bc36a84f702ca046e164810901ab0a64010404382c603ac166815f00ba189c2068271034e115c1e8848b057a1cf2010c02113c6051c218811b0232010c1f880d505a632721e8c15f00ba115c138846b02c60b34313840d04761e543cb872b063f295447841a784e20b3411d81a70f2a1e5c47b881911fd0af623582290e5e06b464783f50b7229320d3c271059a069c577846b103a207c31882870cbe15a436941a78c620b340d382870425069e16682bd02be0174318827108d6189c0b185e9081a08a4405880d0e562ae4256828f1aee032c36e872f034e13ec289860d0d6616e452c41a788d6069c69483d707b10af6318827108d610641e8851d063e202c40686b3057a197c308865c863f0ea42ae85a482c70b34313813d02be0174138823b045e08a44778a5b0d962a8c18f816315490f5e30889f30b390c7e5518419027a296c3fc87f5081a08a422b84c91562122c39c873d042e1cbc27b82c90212016416183d715661794312860b0c1e199c2df85bb09f6138c556850111ca1d3c18f8aa687af032c22b840d09161cf43978739015e2a8c20c87f70ff61b0454f863d191219f42f085f90c1616e41eb82ef04be2ab2360c11d0526050a264c45708321fdc3fd822908d60f442648ab30c621b0415e865d0cbe184455646c18fee1fec3598aac899310342f281dd09162a7c39e84c90e5e1b02359c6310d6619fc2be86d6903318c432c821313e60af433f46cb82be017411d822f11de04f452d8627081a1b2c39e88158736123a365c23b045e23bc0af805d081a08a427b86b082c710643fb87fb081a058c06582c909ee1cf43658387091d083e22c845715e506be22b8af4835b1cbc27b81ae82d3106424c81630b72032c0d6416582ca05a4107477b95661da62f286c9853e198a313c15f00ba08f411d8901045e04f44758aaf04e208a436486271bba106420786dd015e13dc39c81070912032c22b816315e11b2e178841908da0ba40b18d3101b20074030830d06611b261c3839907360e4c5788b1515ca2bf428e84191add)))) (q (q (ReplayFast.packedGroup 6 0x296c559828b06391526092813b04ce020c14589e3086a33aa08cc40d08ae180c1388549121e1e643cd83990232245c34e8473050e2364483811d0e66246451d89610516239c48648d9881a122c39c80af098e24644c78d2e82331914476811911b2241c34982a51abb0a0c16745498a922ac41438457081a122c39c8217015e35bc6ae8d718f662a7a2a4c457081a122c2a488ed155115266b8854904f20a0c5194d718b822aa22a4c73b03c6103422b8d710c4a15243254d71953e3576301827107b22aca698c2a70bf9342e14a875a8a9315241264cf78a92192a659cd1704dd2d666b8806896a3120434982a50c7a322435e84510afa16141a5426f925a0a4c1374a2b954e093a085c10b0cbd0b8e02f82e2942f257c12d8b98849f115c206848b0e76078c39c821708ea170464e8cfd0c4a063c17081c7049e0932137c1f31259093639e872f0e76078c39c82170bca18940c786090cce09bc271824c8233246448b85c10231281e1528d5492c31614318867b13de197a40fcb2b136e1ccc5af452d8516296c296481d8d3a132a296c9af0f1e241a1ecc693054a0b3a171c40d08ae0e5410a873d09ee1c6406f82df0b4e0c8c30383ed090d0106020815515a507d6073852c82331894206845708ea122c64e88ed039a1cec1718503038e1ba408c826f03ea03421a7c41903590106569815b0081071e0f1850308be101c2e083c7069e33da06fc39505be342c10a40418082269a031c4dd0bad010658681c707b2103422f848b0e721cec39e80af042e140c27b804101961ba447f80cb00c61c4411489f7160a037c58c8121853e33f206fc0df08da0eec40e881f054e17fc6728d1f02421af43d98ac08d7b120431e8d1304d1010647f806300821af2489c05f1a811af6072840d0d7a2c62031c2831455010622f840d09161ce405787b30082018c1178a0700f30b340284063854e2b0423683bb0bfe1204092863d11c6364409d826908a205c40fc853d00f20b6c0de808d003a33944fb40419582014416685ff054e117c206848b0e721c0c05781250c7a238c6c8826902e207e40fd8a2b036a2c142b985ff01ca327455382dd15c6207c1cc8d7313ee2bec6728587003a05e40468063008123b622f840d09160edc64e85c10e76078c39c847b08be0474314870b069f0d3c32543d9838e103422f848b0e7a13dc6a883d901961c4447f43d99aa2117c206848b0e7a1cbc39d87130e72085c0578aad0bd218646bb860b0b7217045608b05163209e409283bb08da0f64240863d02761c8616e845101060cec67546fb809606520e3c1c7162d16ae6c985d703f6099a0e3c15b038d11e61cc820e841b107465941f3823a1c820e3c9a708f2071c4b0845712c210344898d5d0916131c39c8de7124d071e23c828708e60d3469881250c6e131c0f98c3916b233a439e872f09ee323c3a185ab0b7213ec02c84cb0cc20b1c1668269038e06ac50b41f39a6218dc09280e5082a0a1c23985e51b122d4411586fb053a08340ff81f3019609ac133813b058e23b2307c0e5019604046d741a9882a0424307805909f606a223cc479161a1bb458c8d8999d21ce410b8d6f8bca0a7c6b3447992c2115c376896b0bca10342458739015e085c14f84791ad710dc3904d67951211e2698cd311b7a18342dc828b1ace33a45864d678e721cf4057872f14b6323c5934d5d92c225ac26489129aa323fc1158aac9a871c44293831a9a6715142dc86609a6303945608c99163134be14f809b0eb610dc0a24d2981ca1b82002c005000e029a162c33d013a0504037837283ff039c08382c50d9e10dc10b81fe9a3f036406f801c9a2b02bc10b8145086e34f2686c5090a261282681cad70b822b3a663c2d9077a1002662c17102da088a186c2030445015e186805684a33314663825119ad33de1db845b0d851f0608e8d9a8f7b1ef43e0801c99e71f443e9801c996703743664a3b8dee28ea553c40b1a6519260758d428a6f08f4553402f805e19220e3c537038d28862768a20993b100c68a4743882a1d0a2d5c4151a5d0ee61dc85aa990f120464343cf89b60f3a2dfc4630b7d16d62388d30897f120425f45b38b6612cc257858f0b6a1a0a34bc40308aa340a230c41708c1119623286968cff0eb42c745fd8d260b3a1bec5fd0bf2128412f867e804b0eec0124371871e0c041b8407f88a201fc1be4c91809a0ca418a4c2b85ae12dc255846d1855321e1de82d9084e17cc2004c5f84f204941528db28d8311b43604c4b85ae12dc255841d1857175c1af4b2188fe2a72583c4ab096e12d425888208b1b16341c24af3814e0e1245ac57b11692b9622a875a884b0b5c16c84250669050e14b847907de050a553c51b03512a9636581d2951b17fc5464a9d88e60b6c1de81250c6e114243bc2971b111fce1d087f290eb0e1c3f887f310ea0e2c1ca887690eb222c1c788748fe70b5c16d87f28d8310743604a9b8c62120416d83bd08e6047c2284a9985b60b6470247f185ae0b643f84a95883611b41e94a9388360f4a548c427077a0b642fb8a8d81de1002308c61102852a2e3468d248ebf0e8c3af446188c20f4a1e7c3cf05f519562e784ca8a2f143428b464d8c9a10ac32a4a89885610dc0fe46b388fe11f462e8c5f0d66312a542c2931329042e0858268950705c40b7826a8217) (q (ReplayFast.packedGroup 6 0x2c4c0838aaa8353009c2dc881c820f032c083822916221a746fa410781ca105408386f90d9d042e08584bd16221bb4555417f89ba05fa085c31f0d262aac08582a70bfe026c65c86810b0a02b20b9c29f05262e82085c293157d000e00189a50216000c020817311fa06a434982a5012e161446e41a984222c4c0d4872f191e16e440e8b10842308ac0928279040e0d34301864505c61a4c50383fb16a211b413884a9147e33420d4c6dd0f0104662c2811882e705cc47e41858c62197a0b9cabf045603ac2f482070c060a3c2dd8d770dba1cbc27b853b042227d40c281a88217000c4d2800311fa000c020810b155605cc15386930dda17fc0ef8681173e0bbe2c2834082e70bbc25e82a116221a740b944bd81ca2afc64c8b12872b179469442ef85060a1c547410b9556042c1778279063e0a9c34985ff0d0216140728abf15c22be408e834f872e0c8618082c4863f2c4c3788abe85df0bbc171408588da021436642ef854e1a4c0b9c52b13e9042e18f8abf0de22c4c3228603054e1a4c19084190dce05cc1778c2b02150c863228603095228fc1498cd8863f077c171c2551625096e0728d4680070104001825b117a0b8c0d3899c85c70b8c073822b0bd226ac674869d050e1ce439e89730daa1cbc27b802103520b3c0c2828b04210b8e073822b19d20d7439e89a308da0d3a12dc003081a07c622b848b03cf1ce40c6c0af14b9046625f832108960d242888d3e812f0a946444075881a115c18f400380ea22f403a80410006265c04b89ab0dda138204bc279054226ac34e818c800701d40208003132e025c4ce8399133233a402f8629154e1ce439e89731346085c38c84f7045e11b46a081cd04da34c44d685e50da1025e13c812503be26742068457072a08543a286c70e72085c4d6805f0bca198c3128aa70cce268c236813b010607c406040758082000c03a8096819f2d640d54097881a115c47a8395042a1ce405788ef019e12f448240938e0a1bfa03ac0410126000c03a80cf0732025c6748739015e103422b84bd08ae096c56340cf87320d3415386930bfe1a042c283af015a026c660409784f2077c67487450d8e1ce405780cf08da039402f8096819f33a439c80af081a115c25e8ae880eb33a439c8217015e180c03a80cf03ce2c241718ae680eb103403a876916162a9c57440758c061914254840d054e1a4c2ff81df00ea1a042e08585157a15c457b40938006024c1cc846d1546017c08c45499ade2aca08ccce90e8a1b1c39c80af01ca286c1418097813636ba049c11905c62aa2001c003132e180c04986e702e60b5c177810b08da025c270c40d08ae26b44cc83990bca093e3178d0a82171bb408585d681270c5c04989ab0c06079c37682870d3a103422b89ad13320e642f2862f0eb60a2c0c6c52b12e5024e04989a3049e26b2049c2a70d2617fc3408585015a180c32284a9134626842e0809f198501163498d8c8007115c3018093000611b4373817305ae0bbc04b8045031a13842a4855b8bca1034126c45709161ce41cc824c8a931bb42068457196514b639c80af04dd1386301892b0bae1ccc0858970831b180c32285d7021610342458739042e0484482404599d21ce40578217008a033e0c68287019d01166748739015e16e418b86030c8a175c085831d19d21cec0f18739015e115c022431d8f662b1a085c5fb097212bc3498da2812f09e409282a1027616ac34e86370215000e0498003012e0c7422b890311e21bb43998904863b103422b860303be079c4b883990bca085439c824d815e34ba0f3c2a1024a09e434e8473103a18dc32f82670aae07ec2ed4097812e23c447688fa812f077c4828a2b11f5000e049831719d21ce40578003050e09e41418097031b1ecc5624097812e1704513400399d21ce410b80af0126000c08080cf819e17946b48d6705162b1434e852b13d1033e0c68a5b0516033c34986ed0a5627ea0c6cac50dda2b1a080cce90e72085c6b781df0542033e58f869d019b14ac4fe400399d21ce405783170006025c2e087b31579025e3018645095233a439d81e30e7202bc22b8075012e01166b48044812f115c1cc8a1711da2b1a03ac2a70d2617fc66c86810b0a02b40f38cc2800733a439c80af081a115c0ef84e1063a0924674873b03c60c5c22b8003008b189467b824c8007007c67481df05421cec2818317081a115c419882f161627f4418882d076e1ba406680cf045e147400186eb00ea07ec0fc81b7036a12ec0c6818b02ee0692001c1250276020c04680870e8e000c2f08ce51bc60882001c39919d21d14363873d0e5e1ce405780e5081a11d430586090dc6040430784e5008a1fd404b8002863b077c6748739015e0c5c20684570a220c74270c5c116160e6425ec5e51a5d0c7625e81df049233a418e824d881a115c126431d803e156c301864509522c2c4fe8c9d02f20b7427041df8d260142049c317023223bc0b982ef05ba1b9c2368457081a122c39c80af0c060c74049828704f2175c6c9881f0b5a1a4c296867c81271b9c0b982dd05de0bc422b840d09161cec3898739015e35c4236834d024a04ec2a4869d0b9618dc32f855f0126077c53945498c06175c6c985b10a910c7622b840d09161cec3898739015e180c32285d71b2616c42d6831d153e09e42a4431d9ad2) (ReplayFast.packedGroup 6 0x11c41c383930736309c60083430fdf0ba4339813306c5014e36a83fd00a60112292c6df015e1ad439c833e87070a9c2ff86810b0a160433e844b087a0e1c1c9889d11360e6c6d187ef17cd014e1d0844b0b0a0e0c36a8819097e2a6402980a70b42168c00b85591a1a149236ac343074238121e5c471078e0f2c16e80cb0daa0d8a3a7c38f11da1d3a526c30f0801009e22b8026948318c4343821286fb0df433e476b80822eea3b2c125150519a62ff8d82807b0da401e83ce89371d94334876a87a71ce43a542f987a60be424d4a3f86021d2c39c87031af128ee6488400946b097452d4669842e0bf43344a2b8b9616da02bc18900ad049e0b8816f024d05f626b817c807700ec0bf4a1b957a19cc55c46598d0e18c432c407f80fe182250bc30107120c8a394c7290a9605024f8c29f17a927a62ff82ad04be36424f0c28f03f9264609e800315dd07f622c81fc8deb11646a14669946a34f2069cd8506c5030e33480c30dea1aec06980d1005232724c7c1b504d5066e0cd8585074a10ec21e837f07fa19ea4c5c3891b0d258620688d89233117425e490f85d21b02483c3f908a123d6174833291db358439e48dd8ac202441b348d988b2122a418c40d13211f0602887c10d5d20b63818d728c9b16143cd41078c9a0574083481f853a293240ec2df1591101e203845b078d1c7e2a5871e8d37027419e869a8feb026c14f8d148fcf09f409d47c18d52166c3cdc5ff055a3642366c4730d9902c605882688f330a242d547818c621a1c159867c8ef72c0c2e08b108edb03bc03282351a111b3609282810275041e0838ad08c9b041c32686cc8e6710b4215814504c634f234dc14700de1a6a37dc63d0d7a09a42a0834a8daf0ce4228469b871a0dca344c397067a3672326c03511e514d629e86eb016206f41dd8a3d0275139e20b84e684970fac3b3412b85b204aa0e3c5450c9900d601a81c708ce1db2121c22b1541071e01a80e515b22b4c2f2870101fa2b5a03fc5e515b100d612581c70ef6071c09286fb049618f4541846708fa0d34301803519ce2a7434482430996197c62984d508a214d436b867b00fe026c65b403584961bec0e38125082a119c1a6869b006a032c5648ad3072e017c0cd87e715991a6e0e3824b0c0612a46818ad30d2201441218cd08497071c12586370df6119c569869b0cbe157c50f403588ce00d2230c3011ab500d609d8417006a118237dc1c708ce1ccc37d876d86422b4a399c1c70eda1ccc3bdc22b15a61dec55047338eda039420a846715a62b240cd839700be1ccc566477b8d2201423b6c1c70df70a04125c0e515ae092c56c434f8b7206aa0e3cab5038e047407284670e0a2b4c380819b15920d3c5664087810e1d1a0cdc6910b0a0e940cd849687c711ec19e809d071a0b140a083e30d861b6a0e3c1c715ad0c8634886b8838f11ec1908ab5159e047431481c70db61bea190c70501ca119c55a811d06422b4a37dc6fb13c50c8634887490d720e1c1d28ac906422b32399c09d06022782382c0e5156a326456c46ff8c4a18a45b746fb85262ad2375cd130371163621e858c8c9f170432746d5889a04ea366c1070cdb04f40b045d78ba6159433045bb8d0e01422d5c6310d0e298a091cc7d0102048c228458d889e04ea01bc03702fd15262e08b0a8a7712c416c84b505b61632083c15b020d14ae14c8b568a4f011c05345218c0217ec2aa4461882e139c17c8460810302040e0451182d605bc0e844e18d16197a0d5cc8f0eda35da0c2c68b0309068e0d581a309de148225ec4070dd10d06092863d04d10c7e1158ab2863b18f413486bd03710b260238066849b0a9c67640f3843a08940798202834b069437d81aa820f057c083421181ca369a0ffc5ff0d01041e09e8002820316c4031407588f61f02013c33d071615ec369866c8007000c0208101004e07fc0018101004e032c0838074841f0e2c10741ff8196041c103821101a906a63498118820f03ac674822b0a4e0b22013c8fd0082000c080810701d617a406584150456009c12681ff035109361038210835306a461f421184f21a4c152898a804f040411584150082000c08380cb004e07fc1084027845603ac2f482c9004e1b3c2dc80af1b7a35dc5cf4211845603ac5d08d7719f20b22083c8fd01960d340838211024a09e41158415147e0eec2368b51162607fe14e81fe842317a411580eb004d041e065822b082a290455f410180060104083810111de0104001810702021034108831d0bca093218ec1df120908460808457042207744784211881a23c44828693054e17fc3408585026f15c447c410199d21ce410b81370422040455884c70a91040613c8100842304dc20680cb19d21cf427b87110452084413c840d07b21dea108c40d019633a439e84f70e76140c22b86e901ca041439c8703015e1da410842e3836a09a2108c1df00b203944fe8b0b0732017c57484190a3a2394580809b1ae607a40a34137881a032c674873d09ee1c441148739015e039409b821119322a7a108ca9f1566296c349828b1aba286a09bcce90e72085c6b78ce90e721c0c05780e5026e1a4c15385ff0d0215cc2c281350a5627c41cc8d72826f33a4085c739015e0c72083c8fd000601041a6810b04f204940838693140e0fec09b8b50820f0104001810b05c6))) (q (q (ReplayFast.packedGroup 6 0xb94304409782b602dc09e86030d26014c20681df026e23c2047c48502b604f405b8003012e153434e808f04de1a745c3888b035d023e05b854d0d3a0a1c239809701ca1034301855d042600fc225863314d204cc047831f0e1e2ba41d4867306c2135c2ed408f8a9a11cc05b82870d3a157401f821314d202440478133012e03940ad840d019a19cc2e98d2b0bfa08a4417883313fa1dd428480ce819b1a7410986330896157401f840d0c06176c26b8361070e123c39c844d0199153604b848502b604f40018af5012e056c2068471163e236439e871909ee15341368279050604d400f8673158e2ba4314839b122607322a6c0e5081a025c58f88d90e8a1b1c39c80af08e202dc2a6854f019619cc2fe8ae901360e6c30745fd8e1e2ba22a7c0e5081a236439e84f7020a016402f89fd15d20ea428e88f48a9b056c04b8b1f0a9e049420688d90e76140c22c889f0a99153e20688d90e7202bc0f98ac68a9b1ba4585438394ba2cb2177c47f06860e8440c8cff0ab2153c32d42bd872602746d7427199e2123c44d8c34812f12140ad813d016e000c2068693012e11cc1438631098e138452085ab109621242a6809b13de0e4c551409785de02dc349848502b604f4001840d0c060e0c04b82bd04f2281c1fa85f904e20f6215ec40d016e12140ad813d00060bbc1c1809711b21ce4057878f051602dc177848502b604f40018383081a025c46c8739015e1ccc2fe8135153e069c1ae8a1b15ed025e34980e5081a2b1409282790c7a0a94503809711c609a42fc85730b0a15f41008c67057a0054601870703790e0e08e8b03023a1a4c2068603027a0e0c02986f5051e239c57f46f58ae22d22138c22904e21bd406580848b5718341458693081a047447385aa8e6729744ff45fd804217f21c1c40d1686069c08e889511262d0c5ef828f0352239c60142ef816e1a4c242815b027a000c20681df0bfe0a9c37686810ae61614177873311b2123c1c18b848e67039439c80af0e062d6455d42ef827a1a4c15385ff05de1a0205bc15b081a02dc3f7896b01360a7c3fa87390e66122a3f7c6bb016e2c6238dc343073a1fba387c39b00be311a35dc5e501ca087e206821e8d2f19cc24c80cb14c914062648970889b0a2c057878e825f11c4226812f06d1139623880cb0266365c34b43c988e2032c0998a47079102de0ad80b711fd0c665938b5885cb116420683b70dd2327437180290986139418c850105ca1c3c3a8460b813a20a22b3c6bb0e3514d652e890a816f056c2428991081a159c46c873d0e5e1ce438180af016e049431e848102b611c429a8b3f160a323c5a683bb08a20d0c5a383931ab60fac6a8860a960b2cfc29a85b9155a2c140d3849915c52cfe206856711b21cec2818459016e049413c815b07861ba444fc0cb0e0e007a29ac40d0ace236407287390e0602bc05b812504f218f4152826911c62a0c263815b0c06014433481fb059a15cc5ac8b3f16fa227c29a8c1496fb238c0fd863d0cd217fc238812504d22a0c24083bb0d7a114416d8343191608941fb80f71a3e021259fc471081a236439d850308b2120437480cb167d2d661c98d7296a302746ba4567816e131c58b453588e212041a185870ace14d259fc7070a6902de0ad80b716a22cfc206823b15e52cfe5a880b716b207cc36e80af0e5e1ce46748c0d0dda36f464f8b3e96b32d4408e8b0296a312140ad80b7027a2d42486c90d0dda25525a8c00317012c9e1f683769647183c0824af794ba2c8a2b3c4710122159c0eb84df06d102de05b815b15ee0e1c1c9839b15821034593834303e602bc39c88d919e22fe43f78c2e964f0474610895116070a4c0fe4af795821034579c48f157b1ce455cc0af03e52aa61a1839d1b1d29860f98a5d164d07ce14981f2816f18341458dbd0b721bb40ad840d15520e1c1c9839b15720d0c5308927164e0394647822b016d298631884710d160a1c32f85690c1a0a2c6de85b90dda056c0f980af0e7233c447f81ab14c21fbc5a64ab992a22e2c0d58b469553183414586ed081a123c39c80af14ba07cc593403d868611cc2b480910cbe00fc1b3839d00792a9e1a1839d0fde007a44bc4730aba0d0c1d08cff10320d9c09c821309ae1dd2183c6df015e1ad439c830706e51e4623f88190cb5155e114871084df0a1c23986370cbe157c1098a74835f09bc2258287035e0e1c1cc8c051132225c40c87750aae1e442d241af8136047420681af129e115c2968214835f103407281af028109be14384730426197c2af826f073229d2137c09b023a2a9c0a080e504dd2a9e1438213081a06be0578739035e0852534c44b06ce0ea401ec44f089600f409d488b881a047444e8af48a9b183431884e116fa153402245ab8c1a0a2c20681f3015e1ce423c860d0b5618c410984e1027a15340228a688a9b15342ab85ab07fa19e431387e313de006416d8af311152a8e33d867d0ae60a2c2928145085a10d410a873f06e922761c98457042a1ce4057870311392a6608e8393081a03ac6bb828f0c2210bc567880d921e2b2236bc80d0dad2a3e1d08343103211fc1848d4b0cb615641758cfe8cb712ec19c865a857b0e4c04e82bd0a4a1ce40a08a73885a085215ec09d015e1c0c0a382bd1ae523b62ff82a70d01227619e809d1af51fbe23887ee9137) (ReplayFast.packedGroup 6 0x1d4565855b15b10c5e2038d3306a90346068800315ad034600180d108b2103406588d90e76140c3748485027a058406e8ace81a301d40018485027a03440b040d788ae345c0f940d1881a0c5c39c80af01ae0dc420683170e761c4c39c8703015e180c242813d069a0d6431e80510f8219a435785730b0a02b41c78399143e0344254809b197d0e3e5dc809b07260c621b8c5b9041a340a1acc40d062e1ce43fa8ad8869b103418b8739015e0c7e52e8aa081a318f42408125077611b4360872101a10c5e46c848b08ae2ef210fc63d15060c5c10f84a9063d0cde2b08367068a02040ea431f8ac217fc31e87c10b6e0d944f484df03ad0c5e2ff848108e20144156863d0f82364413485950dd611141b342d1877a0b4204bc585012d0bce2b0836685ab11c409286370502132c32f85630aa615a42ed83bf0b6209ac0de86eb00fa026c627423599e230ba0e6c8d919e230d20e5c6cd0996032c2dc8a24807b0a2401e4075881a01d42478cf111b211c4001834d04de068c0e5855d021e243c5e541cb870e0d941b383430736036c17483931759068e5e7839b02271b041748bb48223236456b410f87362ec206dc393178101d6001807502221ce2047c36906ca0d0c1d94075811e000c08980750b762b4a03ac1130c6e0a040928075062e09bc04784710006180c24280db0d5a0e6c265865f0ad2283411a81cb0d9a043c2a381a283971514041835906b61acc62d845081b7044c31b828100ea0c5c137873b0a061ce43818471000610342ae86610b720d3436680cb01ba036c1e78a2506d233fc5e0833b0c15044e03a808f0e721c0c23880030c06121408985ff00a20ab43e0863d0d5e36442b985850b2a02c40e5411380062b4c001812504de1cec0f185030e7211c417981131a0607340018d03081a032c51287f517a1073609d826d15b22b5c0e3c459031d044e09284710c06083420e80dd189616e4042813b097209b40d782d50fea2f6a03ac739000601d4088c0af01af07cc55a407f83e62d9a03ac075011e09bc0778471024a0a0431b8a8300fe12042ff85bb055a19a454e88e304d207ec29e80d70d9a044411284f3191633d425d83430cc2136c1b440d78c6e19a415680b080ff01d4140863700061ce4137873d0e5e11c42068603090a071c366810f01b6035c089807f0d5a022632f8569143d01fe09282810c6e2a0c238855d0cc216e40e68089075204ac19b84fb00fd071e001808f04de04cc0e341cd8fea2eda0e3cac90eda27aa03ac00315ae000c047826f101a180c2388485038e1abc0e68051069a2b3c03a8ab4839b000c39d81e304de203468184590a0611c418f86ff069a192c0e6854504da2b3c25e8c9d01960b74097c12f02750c7e30180030e721cec0f1826f101a12a46818485038e1abc6308c6308b2140c238812505e60dc41a184510c46192c0e6854504da0d9c09d8387073a0c7a1b8c4590006103416a826d0276032c3748bca869b000c17940b1824a04e404880b0838f000c39d826f101a287c04881c6863f13945d742f38122287a16ac459031e07340678bc8838f2b240e38ace84df000c242866c843f014431e82ad024e19a42ca82670b0215f41b281fb05e612ea0e5c36706760dc456640758c52116439d81e30e720edc2e08c9d00ea192c16e8490838f0ea422a81e30a0610342e08c9d07960b7413681c706c903a664788f2811f023c0018ad281a304943f340cd8c52116446c81cb0ca1030e22a83c6816f0d0c4838384811f000c04784c9016e04f4242816101862b643c083fd0daa17a455a8a991599030e264828114822b6205bc00315ae103446c8739015e000c06180b70bd22a82061caa11aee2ad205bc40d11b21ce438180af027a1214001816108e20d34301847b024a023c07580cd159e312c06e867310062b240d7839b1ab22b32047c003154100a64368bb5035e0e3c5e34003890a04f40ad800304de00a40ad88f6805302dc014869d050e157401f82130c66112c238808f081a180c06885db09ae0d841c380c3091d034623880b700520a1c34e82130aba00fc5348637026609bc04785e502b61034339809b0fea1cc439c8815123900a6137808f02b600a42f288f101361cc2014c15b016e023c137831f043e1134014895d19e2030e3fa8738805303a41f3824904de023c26485e502b6103423d845911b218943318739027e085c385866705aa14bc20688d90e7a1cbc39d850305fa11643c988fb0dd232742e080c3005218241dc80d109c6130c2b3444d84f20a84093812508e21794206829f0fea198c39c87ad091e06bc1c98954843f087c047431f8992179420686c9122d0b9628e832e84df1aec047421f8bca087a04bc3430e39023e242815b027a02dc001840d011e025c143869d04de253c3d887af0426225c31b89570ae224b2137c097050e11cc047848502b604f405b8003098e29042d5891e812f023c242815b027a02dc001840d012e253c4a688d90e7202bc29a81df03e6247a0d7c3bb08fe0d0c1d088190dad033620688d90e7a1cbc39d85030e7217040664097811e056c04b8904826f11fc36c40cf8726027438180af086e10cc6bd409788e202dc0ad84810d26025c067812504f218f415288e3140e09a41fd85f90dd6319c38340cf881a240c46c8739015e23c46bb88ee819b)) (q (ReplayFast.packedGroup 6 0x56c0118ad281631ce46788bca805302741c986d7091a0a2c39c8683015e1c0c2b98318804700a431e81df02b6049423880750162008c5eb85f30d1a349412085731416087e33e828b013a0e4c55183e107ba354c21a86e48047116401140b18b0a06e2011c0290c7a077c0ad80230be61a346928d550482161414586d71415008e23881250052120431e82d103be056c03a848500462cd415686690f8202c410f817584fa287a011c07503be056c23881250052120431e82d101d605d40118bcc82eb049423883c3121e153432a8bb28053077c03a815b00522b640ba8ad515ae109c24286ab057217dc11c861b0ea6133c1e980ef198a049423883bb0d82243c16b836d08fe04dc275833885730ae41e9c6250d662f2a15cc459121e043c24687390e1a2a82135c70d0bad05d63368ad6819f0c041834029805205d403a8b1a8053077c2138175019e056c092847100ea0f4c01480ef0bee08e43a982410c36331412c85070a1e1fac1118193001a004c02580551a220ce408a8133026a09ac2ee83bf096610040de844104af15841b4417583be05d407780cf02b604942388075027a095c15c85f70472096466284b906d9101e06581e0857301d40ef815b15a9095e077845915aa109c2fb82390ea6165430d850f0fd6088414586d682eb033c0ef815b024a11c40ba825705722f24439887107422a3c35d8bb70c460e6c62d81368573049423883bb080e188c09b8b0084af116437486d682eb077c0ad812508e2189428284070c4a095a067c1df02b601d424286a905720f4c5ed81df047217dc0778cc5084e056c0928471019e05d20d7c50f0c3905d6437849b178d033e0ef815b005201646788bce80b31ce406783e8805308e42fb80ef198a109c09284710d82037448782d705ba04540d7805915fe05d45da80290e9505d639e8719176a00a4205817487a7049423883d3085630d40118b5e885710ac26f873919e222944538c19151e15645f6442b827a137c39c8cf1169e264c21544df8e1a2cda1e9c12508e21b0448782d707a6137a2acc39b0e950f4e59b8bb500521c341e942b983be056c24286a905721b242ca82390bee03bc6628427024a11c42ac8cf10e722b6432dc62507d115664318bc1093711fc1a183a107ce206432d850f0ab2126c30e46d7872612341e587388d93077c0ad866c8b2b08e42fb80ef198a049423886c1121e0b5c0d7866d06db11645d68bc90ad618942ca42b983be056c09284710572188c203836d0d77095c59c802317a1095e22c86c90dae095c4308863151e1aea36bcb310d6733c42cac3e90e710db60ef815b0572188c203836c8a9f049413e870686db11641b644078d82243c16b8407024a11c42ca854f08b20f5c2058ac88b2b20dc0d78b2e880f2b642038aa08573077c0ad813d0d660ae42ca86d68c93026c32446d788b20db436b4595824a11c41a183a10372165405883668d931b245e0436d8dd20db436c87390dd70e4c1e546e9853e0a6459c46d999e2036c24646d797822f24364c257165d1aee59889f3175d1ace2388125077604dc0ef815b159a19b62828ad884e3103c072829f0af60284138465587260274205856b06021ce418387030e6d183e28385a48b6716cc63342e783aa0b9c0e843e9842e02bc14f83e90b5d182e2fa861e8bfb0b1c133442b813a0e4c32483cb0856175e39c848c8b77006c00580e08b5718dc34c8a788ae31a6432a45678a16187a2adccf11859153e43881af179115364348bcd035e2f122a3c0bb194d141614f85048a6b31141328b5a84030f041df820089bf2c7c26f8b1c8a5f028457e451d8d1a0142282c6251176138c3c283e109cb0bf446c44e391761e140508d1a89bf18dc14086f2897b0b74061433f8af60e4c19f42718a4a051a0efc27100ea121409e8161098e076c58d890108b20c6c39c80af14ba2abc0ef8b14893b116422a8c30833f0bf40cf831b085a278a132c40f01ca0a742f783d7151210b413241cb99e214140e5427184e218dc140813d090a0584540847100ea2c5434c86550cbe15a400f444d88361272138c27111fe03942268739015e16bc58c444d881e236458b423591b208d220ec0e50e8a1b1c39e84f70e7202bc591810884e304f4242816100ea09c413c82a1024e0494238813d097a33c420e838707260e6c2268343079e06bc5478ade897b09e41508739015e12443508233059d12e623f8343074220641f383cf0cb6143c2ac81c50937136c1b04491963a0e3c480427189221ce424d80eb04e2240c48285ef01f909c6075840f06362364138842b0bde351a24dcab104de23ba248c0af14ba23bc3c7829f1565113657f826f11f11076247848d081e11644814407813a19221f3c6410afe06e21e7c01300320b64053838087971c0c057809d0773051c0a283ed19dd0e3e14f878e86ab03940a3426f881e2362125c48f091a103c22c896c837311fc1a183a1120e177a068c38b049501d6068835500ea000c206826f03722ad406b8aca837306e42428acf19e21ce4057831f0b761daa0dcc1250c62120423983bb0d8203740dc845105ba1b3419d808315962a84675871f14b906e62408473024a18c41dd845105022a0c54e82ad0bfe19a413486bd0df628ac2c385d70371090e12188f286e311545754359881a126a1aac003069b) (ReplayFast.packedGroup 6 0x4f42428161060e04741b180cf0e36341402980950282050e05787390469033e183807506b6033c0a18380819f01d4183835b015e1ce436e84f706c6103c07283a9019e08541c7c39315f9033e2078459093a22dc067435b823a03941ad4363860e013409e848502c201d41b18053066607cc1c0c0af0e72122422c8c4086c70474072835b015e1ce41b18be518460db622c856a86c702bc39c840f07260224244845917f90d6e297814086670e6c5fb4307804601d456142f181ca013409e848502c2008c03a8b770caa2e345d180538d26014a16ac297023a02741c988770e560c1a138c0af0e7209c41cd808912923062138cbe701b22fb20cfc41b081e17242f8844d0c36032c2ab412b8816022206cc3931291033e17482f10ce610642da80cb01b204ac521810481130e6c04e80ce80b30ea4379855d088e110c225844f007e183c2e687f8809b0164026808904e22c640ee862f052e043c22c84550e7201bc0cf88fb0e360ba44128954833f067c3c2866b0ae62aa460a8c210b9e1262138c089009a016409e848502c2008c13882d505df2514296855885ab04f4242816100b20134044827105aa0e6c5fd42d5881e2bca138ca3903ba043c22c84550e721564138893f1212250c0e6c41b039909c608787390ab2077422a8459147203943708b3b17d62fe42f0823308361a646244089809a008c0448ac704e2008c5c9826f19e109c6011871b057a09c449342bd87262e2a138c40f04de123a044c023158e008c026808904e209be39c81b9853e06e20e6c6990b9e1882044c39b16e9013602c813d090a058435080890e7233c4137804d07521fc401788db039a0f841ef840f0dc2257a0e6ccf111b2123c1c982bd147222a40e6889718350af65a7883f112e2d12026c26f01121ce42ac8cf1027a12140b080590d42013449f8bef10f221ec207829711b201bc5f6889717c101362ac82bd009a077422c8ae684df022439c8cf100b204f42428161004609bc01788db1732248c1328b2484df1564199891d057a103c46c8b78811302bc0f9826f00b204f42428161004602241d485190fe2108c16a834310323414554875f11ca15fc17582ed0592149c11e801709ea294216ac2d519e2248c5c4840f11d50b561d4813d090a058435082d5124202741c980ad19810b560578a5d081e1cec28182d5047a08cc4ff42d5884614643508a51038a0ff42fb85b9065e12f4592408984de04f4242816100b21a84011847101120d0c1d0833305de0a1c3f982d50f3a225a199ccf10ab22dca177c02305de008c09e848502c20164137808907420d0c350847105aa04e455b836301a60e6c02f803319410b5620780e50d420d6c1cd805f0e1e10746508229012a01b41c0851b04970fcc6a74089816e092c04482870de6188c1f44089811202dc38180af01ca2adc6ac8aba84df02bc0f982d4809b15644a2826f180100be20d86a107521464174867306660cbc1fe804d0c3e08f401742d5827a12140b08059057a008c16a435b815e24741c78b7a85ab0b54177c92b0cb624b216acac701ca1be215ec6a1050e15742e7803e84e31564247840f1239092e38180af125a2dec2308b90816f0e4c1cd8b7081132484282892a80b304f42428161004601d402c8089016e1ce46788b951142228c61982970ab601bc34e8897182d022603a8089016e1ce42ac8bf70e3625a40efc40f091e050e1c98c1e816f02bc0f980b6821f047410b80af0c5e050a05bc075004602bc494838f1751022609e848502c20164143802308e201d4540855d0d3a00fc2e98a69026619cc04480af0e7215644418bff16ee220414b889700de2f92044c059027a12140b08287150218cc31a844b004601d40ef85590e8a1b1c04480b7021e0e8440c8820821f30946b48952811311c409e848502c20a1c540855d0d3a00fc5348133004601d4494885310aa02240728897057a2e3202cc02300ea016424e810f0e7233c418d895a821f02bc0f98ba70cb62ea202cc059004601d438d810f015e1ce42ac8bfd17fe28445bb41df97fe25046b48b76821f01d42484059804601d402c839304961ce405780b7125209c45d440b7813a047443b814101ca25ba044cb7700be24a202ccb8d184a28446114023804601641408a4103be056c03a8bd3050218dc2388685011101c61a1863715060bba02cc0b700460a0431b81df02b6049403a82d501de016437981cb0bee08e4038828b016206e45ea407184d20894279807080b3049431b8281150611c42428bd910d601641a181370776043c177c55d07420f9c177866109b61e4216ac0230c6e0a040ef815b00ea0b5437981cb06b602c216ac637024a11c45ec8b3500b21c3409b8739077633c45e641b9815e35ac1f4410f8d5a0b52037c09d07261b5c247842d08520f740a2806f07a102de01182810c6e077c0ad812508e201d40dc86f303960db423f8aa9016e043c04a83c319e21d2c5d743c383be056c39c80af17aa27c40a2843707d10db60e582810c6e1bcc1b680b085730f8415c436d978627c4375435b97aa1c3459941cb81ba0f520dcc2810c6e0494238848517b2016409b81b915520fe41dd86ad1766177c5e6865f08160d6c0e54059978a0e4c02c8cf10e960ce65e6890f1765016602c8bc4863310b424642b9813a1ca41ba402383be))))) (q (q (q (ReplayFast.packedGroup 6 0x8c03a8929008a249a017c04f005e012c1c9839b02b6008c5b28bad1786243c28c80db0416109c0578d77165e08e46c0827080b308e4662404b80b2012c017815b009e2ae439c8949057901ee130865880b3008c55d804b80a6013c02c802f02b60a2c37b804b00df2524246855908b2044c5e7404b809e016414580dd051e047404e85f3005e109c0ad802308e21ce439d80af0e0606fc0a18503028215cc34680e307c20fb43418c8706e6111c225844f085219c403d807f00960c2c5998239198a088403784a10c3a0bac0d884d5022a0cac1b0404b85160a3c0ad848507660f2455085f30902109c11c8225022a012c039831480f701ec55040dd805e056c027802301ba25245b381cb121e2db41b68b6081bb008c017815b009e01642f9873902861a345b4406f8a2a142c2504059805e056c027802300b201bc06e894905720b4c60d81cb121e309c1b68be885a704743178755091d0af65e081cb121e2f1c1b68bac85732e24487855916e1037602c873901ba043c5804271821e2f2206ec02300b22aea037cb65052e2f2202cc02f02b6013c01180dd129201640378297051e2f4403d8b3880b303744a4802f02b6013c011805900de01ec5b3405982b6008c02c806e843f051c0a283e114e5037639c80af03e6008c017815b01ba1ce20dfc703015e2d4206ec1b916dd01ee11c85f7051603bc1128221084e0eec360820d121e037417a85c904060454007806b0316291451d4059903e2dba017c04f002e121409e8161009a1a3c03d839307361e943d3893d12a200bc143805880f7013c02685f3090a04f40b0868f002e11c40df821f0c8a18c437b82871b7a1bcc4868d2505160b0c32f85cf01d614c403d421f8046005c02781bf1242255422c8abd091906fe02685f3090a04f40b0868f037e18c46928573043d06fe0268485027a058434785f302861ce400b802300de0a4c0df42358dbe149435a83dd06ed077e246848f08520ae20dfc92b033f11642464143813a02bc38183cb05161a042b98d74809f01d41c7804f02b601d45e280530526013c0ad802300ea2daa044c39300a70f2c39c806e809f005c03a8485027a0584026804f0d1618c4143821312d1013e00b807512a6005c03a896d08b2008c49482930dad005e242813d08e203ec0728161009a014c2f9868f009e18c437b82870cba1bcc69284e105160b0c2e785730a62087c03d83430b12005c044838707360f3c43f81b2802f0d0c682839d079e06cc008c011002e029a044c40f0eee03ec0728053009a17cc242813d02c21a3c02786ed050e18c43798d250dee0a2c16184710cba173c27085310ae6087c03d840f13c610b40df821480f7163c274861f0846067c6e080af0e72252460a404f81f60134242813d02c2014c34785f301ca103c0448343008a01ec6828aa9073a1c6c21180950b120f3c027867d0516050c0a3404f8902111c02780a7002e16d417584a080f704f424280fb02c201340298089008a01ec1cd8ae280f7103c247807b011f1ce405787b280f704f424280fb02c201340298089008a103c011807b054e077c047821483bf11645d241bf81f60134242813d02c2014c0228023011f1ce40578a6080f704f424280fb02c201340298089008a1a3c2f98481004611c433e8681089e18e431d8589011e116422a885710b22e5c0df84a108361d32029c485027a03ec0b0804d00ea11c4029868b0c620a1c32f82130ad2077c03d8aa7066501ee07d804d00a618c4242813d02c21a2c23882870cbe077c2b48aa701f601340298485027a0584306828b081e01ec3bb8a5a80f703ec02681df00a618c4242813d02c21a2c238860d050e158c32f8553068601ec33d85890cba008c03a885510a60bc425d84550b962e5203dc3f507fe0fec1fe86270cf219d403d838483bf01d407d8053009a18c4242813d02c21a2c143821301ca1834145852f028e02bc39c81de8187100c06141ad8bf616da040c541010105a611581ac819f104c2d340b7845605a204bc391085d023e072802308e212144288097109e12ec05b84cd09a2023a05bc471038a135426d808f811e04e41674097845208f42518a04808b17cc34786d5012e161402283f305b20c443408639014e0b0c00b81c30c3d022602680530be604f424281610d1e103c05b80cf0dba02bc27b87390112108c11a82710586187c28f8a1308b2260c2444271884617cc347840f0d0219f431c863b0b1e1294285861f0c2e08a438882d30bb908d621180af0e7217cc347809d0726149455182150ae6116434082c30c3e145428588b111661282044c0cf015e1ce405b840f0112067c10a84591841022605787390726022410a845917f1033e05b804d00a604f42428161004607cc2f9868f057a033c5c5419f87362f8a05bc04d027a12140b08053005e02dc1c9839b15b902de207813d090a05840268053005e02dc05787390dba13dc347821508b209c420d819f15fe02bc39c821508b217cc347809d0112149444288870ae6070c34082c31b0102de09e848502c20134029802f0be61a3c011847103e602da017c5f30d1e108c52883a9005e146416186170b4a19f426a8dde816f103c05b80cf171e2dc422c805f0ad6026c20e82831495033e072809d0282051c216828b09121a0439c85731059014e20780e5009a) (q (ReplayFast.packedGroup 6 0x32140f58c76851f017c3ec421180ca00bc2f9868f021a03e41fb861f096a12c41084241896a12c43c682118a36163a07cc0650026006c119815501f1010e017868f0be612040328423198e010c086c01b002623b434082a901f1010e01785f30902108c663810d008507be2118210828300bc2f9806509ea002c00988650d1e050421181ef00ce084611e8db083df108c16b82d9066a147c3ed410d88460b5c00582d914a2146411e810d0669050627a802f0be62194407806502820aa43478a53089e07bc42087ab00160064009806910fa017c055809f051a31ca0f7c019002603d40a8c0ab02a1050634785f30902002c2588013028215cc47684470846065403487db0a6e22aa0a0c7cd0f56039408e809d02821b7c35a81ef07f221f446d88aa83df1eac3e680e5023a2104223828f08460d8c43e40df8806037a017c4f5106600bc40d845903ba0562017c4f5103620cc415880f00ca0b5c412802f0f3e1ea4201845505aa05543c5402f881e0b5c412880f03de218c0aa87cb023a0a5c072889d005d07be207845505aa056640381550f7104ae08e821081db1ce4107406f81ce1fea032c15b00ca13d440782d710ca0e4c03787c501da0f2c31785ef05221b04431840315c901be4328393051e014a032c42709ea092440783bd05b20194432883901de0e045488491079629543e2862f0772011442f4065884e13d4124880f096a0ef416c80190962004c037812b04820e0454885f70922056405481c10b2201941d981ef072622aa032c0650a3e10920f7cc59189a07bc62842418516203c005801b0032004c420839300a6142a095c80f09ea092409588410726002c00d801900260c1a095c23f096e006c09541598d420902037c23f049212dc00d806f0fae04ae07785f7040501be18686a1047e13d4407800b00360064009828b025621041c9815907fe03b412c87bd00de20ea0acc30d025613d4420828b101e002c00d80190026321c421862f02b201ac3f883a9107a142c1dcc457067a0e4c23b811d013a0ee444e83db0d8505661c9800b0036006400981590f7a01bc41d8519084904ae350823f084e002c258801301de17dc46d862100d6064c0958114861b09241864307860e142e0ac87bc860f014c06d82970ae6210c3478306861b08fc25b801b0962004c55680ef0bee064c186450585ae002c00d801900261f2c4128cf289eb057c40343e381ca0f8a017c2d7104a00bc448888d10ea1842275c4210d3e16a2272c2b10ded137e1588019002603d426f42d188fa119c09282d089c318dc26d44df81560b9a26dc48302520b42018c1a1006112462fb848301ea331a1b9c0e50921094e18082df067a285c3a0837280bb18bc69e825300b910be21782d71049135646c83df19f510be20d842e899b103c53e44bd82be287a218c5f70a3608dc30f419b8d22066a1f8c6cf05e10ade16f82b6829302740a44097812e0fc42188da6897310c41f8449b882615b20ffc2b103fd125e04e8391060203946b282f08923104c02f8d6288d711bc470412b81de088c15081b080df027409586eb00dd11862fa85070c3d11362fa85f10b4a36e42d1420384060882223c013003603e46634443854e0892220c41b0c3d10de2f983071bca19f221ac5f3062a15ba217c8250b9e11ac26b8d34885b0e8c6c7410d80920434033442b8abe0c420b4c0e702d110763428d7e87731c8c36d83b887fb108c2fb82371b610fee34e828514c50a7602f83910181052607585ef053a05221fcc30107220dda1fac5f306e60dd417f85730802111c54543ed88e61e621f4c45508b22c221f3c40d0bca10cc214875a820b11bc2b48310820715ec33740ff9a82032c08181050c0e03fa0a2c09b053e05120fec11d03f90876268861681c711cc071416d82e205b410e43dd8abe1a5418843d388d20ba41b043d182f6296430e43cf812229a21e5cc8710e50f264ce82df13450f0e1df8202871f24644d14149812e05221b6c36d13550e062408a8c86f3340c56a436d8b82268a1a5c53906f60d2a171c01d04360b8a1b1c30107220274372435b8b320c5219cc14d01590cce38182170ece0fac333432b89ca1de2026c28500990c662068d2c80ab01540c94315838618e454543118c6e09fc32f430b88160c043a743078be61a0217dc4d105f50bd6227815085e3104c35842eb85521832173c11f02a10b4e211842107690af60078015015501f6003807d05cd06462068190857311c41a183a111b909c631886870055087e03e81c084170e4c0cf40ff88260fb407f832483bf120c08f82d08397103424740dd8e06085c06e40d1842e1c0c2bd80d10ccd068e2108467092d0606213861a806300c40c0411388e618dc140865e81c7163432f40dd86ee0dd41f58d4c81b70e4c0df87390632077a058c147028a0fb41f78435086e0de435b866e80ff0e4c375823500df1ce410f40598c7a19ea027c5f30d1a0902026c69d059d011603a802f008a013403f815b0046156467880db01ba043c0ee8a3908b2013c03781cb01621a5402c406f99e2068c03740dd976e243c5e840db96c2243c5b3407f82b615646788338808b1ce405781f3008901663f98896809f20dc07785f700b10116011804502b62ad2025c4710ad20a2433040458e7202bc0f9804d090a04f40b0802f002e) (ReplayFast.packedGroup 6 0x1840de4235884617cc3468a76844b08f428b81c4843b106c2004203944213b4201840912c5064e1468293132d03ce31c863d0bfe03cc47684f30326003c07b8202842b18e431d825f0bcd062e0c58224840b106c10285d10c2d083e08e89e084170af463f41f5846607d4310420589a2133c1af406b801201aa0fac4cf0c3d07ae1e083c283bf13645428a56837f0efc1de8de0835b0e6c5ee401380260064053405980b20aca0cac40303e105660078015014d054617b8d950439050e1d284671a3101f6590800280ef01dc03e407188de01c20a0c4130e1d04fe34a842e80f7048c03d40a988de02a206fc45701bd04b6343876e80af03dc02b41298a76000a091c7f3000503b622d831681b7027c19f40d18a7a048a038c7f300e102c620781f481570e3416240a984f616aa030c12d0d79015e03080568143129425785f50a1a01fe22085dc80cf18fc0d6402f86ce0ecc176836880170a7c271400380ce0284124802f0016057c0ad807f040a000c45687ab04aa22ba03fc02f0016000c0af802f032a002a033c0a1049200bc09e800b0c06203c25b80190956004c03f886f10ca0b440a0863d0baa218c2e081070152217c04e8cc30d4e0eac0ae8cbf00ce0e4442e40a1849218dc16880a1005e002c03f8107111e04343f640a180fe092431b82d1115501fe0178075001500be03f802f103501fe0ab87b8805f1ee40aa87b9005e1ffc050846d03be188c2418a9d0016180c615841907ee0b5c360807f081a203c00c8013072602ac24786ef05ce1ce414582171a7a1ec444481a71085028600580d1014212dc30184ab09c21754242807f0d52218c058886e81a301fc41940b18b82203c25a84b10af6164467140a180fe21cc238800b081a120c4078a9d10be21bc107862501a21ce203fc63d09b611b41028a9b096e002c30184ab0baa18f426d8453081a122c26f873d0e5e121440782d705b2054c03f838b01420fdc1ff8d57093e1abc2b9859b0b2e28fc19781eb10f620ec64d888681430abc09480190026054203fc895107a1e8c1ae888c8017201c0af800b103501be06e85d680a7102c4c5870301d9002e0058823005e203c05080b102b2027c029857300de036c3e1406f8ae6203c1c9806f0be61a346aa828b00fe1f243e98a6b0e7e082a037c573101e0e4c06d87c90fa61f5431281be80a70e4c02987d310b208d403788b880a7085402987c3046a1f52029c4590726050c11a889910e6014c14c884311b622242058655027e227211ac5f30d1a01620a1c39310b617cc34681430e72093a10ac39300de18941c987c90af606fe22b833d0da60ccc333873907be08520acc0b1002600640548485005e203c11a83af0a32027c0ac81bf0f85056634a82d7104a05640dfc695189e2a720acc393109a252439c81bf0ae605643f0423585ae20941c987f1046a027465d8c4d153a212c42682df108d08d632282d70f921f0c28287c705be315454e40b1901e02c411a84850762004c00c80a9101e0e4c0178c4d153a214211ac235101e00bc42882410be618f43e7889108ae00a2120c4850762004c00c80a9101e0e4c35580b1198108d624283b100260064054880f005e12d4258885103b6162c0588393116a32f2058c09d0f9d02860aa8823001602c40508483153a21ba07cc4c309fd02c60178155108902860aa886702aa203c0178845042211641c9848d0e72217c439862501a101be050857b053e08d4058400b9046092400580230492054c102880f0faa1f3c12887c708160e4c04f857b07f21c0c39c894911b21412005c797101e0e4c41182d7081e002c14780f90836090424880cb02aa123c42e873d09ee01bc24d40f9801609240098019101203e440783010492002c23b82570522156212bc25700150a46102840f021a05543ef873905220edc431429181ce1b8c2f78872851f208c005825104af0554433400b84ae002c009806904920064054880f090a008c0b087c700be1f3c350809f18f5095e124825100461f3a127c39305ae082c127425187521fc2127c94910b220944264249805e1ffa120c469152508462f9868d1aad082614d84cc840b18f424082db077a04946d240f981561bba017c0f9005d07b62f2840d049d07ae16b87a30f421eb43d483890b820b7c66d41598abe167207cc0f909ea206a07cc07502b1019e16b800b05b2004c20f80f9075a019a017c02f160d0656083888e80cf019c1984141882e30aa086c47105ae0b6c048825681f30b5c16c841f075a0b92070c11d01ca0b12032c09f06e9010e158802b01ea0bd2017c80700ca03843c680f900ca002c009804300d2203c0a08393005e13d412484b5003212c40e081eb013e065408640e1849213d4032802f0282010c07c80e10be6002c00980690d1e203c1c984b5096e006c00c84b1038207ac10281950a6e0ecc2c78681057e09420f5c23d0be612dc00d82a70405043600c8013015612d425885370766163c6588caf03da32f2070c5f30902331c20d800b002601a440782d70036006414780ab021a1854070809f18d631d463c83c5102504362588013032612dc00d8443040a027c6388c6d18de08243eb40f980ca002c009804300d200bc347880f02820e4c2f98249096a006425884ab07ee043407c861f048208442918599038202ac0c9828f1902))) (q (ReplayFast.packedGroup 6 0x122c39c8213021e1c345944213937603fc4da406b9332265c07f89ac801f003c03541e584ee0d820e7c48b0e7202bc52e81b916bd063e1d1818e83531f443e9839b072627140d489ca8337122c39c80af03720e0a0c7c6a114a21464154417b91a20dbc45f417585c2170c061406f813e01ba01bc1cf006e00fa037c3930af601ba0b3c3091a76108c39641038bde0a6c08140a18a1a0282091c1230425054632082be829317c40bd41238246097a09cc5f50e4d03ce15380f28263115c17a412b883205a207fcd070eb1034e51c8b52813b16e4042409788b20792042c459065615d201ac05f01fd00160af80d315a6119c01a80050596055c0ae86b90842066c4cd88f30be6025c5644005813a119c1658035000a11f41dd8749082e04c409a8085095e12cc2fc86390cf611441bd8333000e19fc17c409d813a2c540ab809d090a00145658107137d027616584670d7200d40cd815d000a02740ab899b04860ffa04ec4670d72066c0ae805102ae0274565403582be00d2070cd950ec2071201ac0e1006a04d4140815702ba0cbc1ea846515a61c041d2809d91e6266c564809d15990386095832f01c2057449a40e1806a057449d82cb03460e9423386b902ae057449c892f118624cc198817507f1027602f8301013a03841298b6682570cbc569812b059600d40d183a502ae00145ed817507a504ae165803503460e9423386b9084204e409a8157000a09b40ba839108be052427385b9031e1dcc057812b159905261c8845f02ce266c202854502a210c40a4415181f60e04036835306860ad42fb815087230f444e08bc716da0fac0704317862e31a21a9c0fb00da324c02f89ec8687325c6348353194500d60af815d00690cc618086890d361ad41f7878319f500d656a88f3065e00d41f1432f959600160ae815f000a23ca04bc2c11599001616583a702ae0cbc1a18bb1137e00145e18497012e0cc41148bd309f610846bf42c1892e0b04198434385960eac197819b02ae0e9c4cd8ac900be2b3404e8391194233041e788e8865f0cbc2758ad2865f055c5698343027204d41d582cb0e921914254832f163a0f6c67080bd19590d0e25e828915ad034e14484bc800b0b2c2df83f31a1e0e7c3a4846306860e9c002813901a5025e180839108ee1054072809d092e0cc43928605012d101637f8ad90ca21dcc0878ab487c7055c4cd432f95aa266c136832e87a71bfc5df89c316de2f2422f811d07c504ae55a812b1335090e1218ad487430f4c56a42cb87420b2c5694149959e2ad45508ac9159a101408e814887ff2b24566849711e50fe648d829711850d1e58c8b1711fe269c3788ac081170d1c04582d487431a7c3518ad50d221a8c56c815d02ae1a8c34f848507f209f41ff83a1133617940838d2916c50ffe351899b07f20ae413e85e50d221a8c382891b1ada24ca1fcc6a3143d0cbe14f832e87eb02e405e8c6487b716e42738548865f33f4312877f03c60cbc56743d39336041c56543a18742230a1e8c9c11a522db2197c45d0c9d0b2603682c9084600cc19743cf801a1fa20b0c4730276047c0b040638b5a018a024c0490eb90dae21e836a879710fc6c5421d877608720bdc5c902f5028605081c4879313c42c843c38e8e088a1dfcd2706d101fe0e28d250be618e403f425d86aa097467441ad873206b2016c02d027509262c282490cf5087e29f821e877b026c04f89bc8773302c0838c3c875b2cf40838b52874324c40838936872b251c464810712c50e3629f864287170e544d24389903a2b2a1b9c38905860dca1c4cccb058e33221c2ca3915890e0602f8a0886fb0d0c1e94373859a33521b6c2771be50d9e2bd8afa86c7146c46f43618d420b3a0c5c601031506960bc81a486bf05e40eb427f84fe157c680431184fe0c440938554866b158419a4333888a0cca148c36d135105ae0b5829083eb17dc0fa40038b0215f42c28003097503fe20880fe869712041fa433f8d1a10d219ac43d079d0cce21d834a806b03ec01a40e1871a0382198c39106e50c5e0598c7a858b15ec16242bf8afe06dc15f430d88fe180452642bd867a0af2174c2e906c909ae1cc826a860f106c2e8850f0c2d06be20d85d1035d0af61c48d2281e30af407842fb8b0a2a2a17ac38b05ea29b217bc5f7083608dc1e842f58e7e1232129c4050712094a16ac46305a90bce2dc80de85db1464211875e85cb08dc6cf42db94722e6a02ac055044501ce1e4899e80ab10040398054843703dc3a3821b131d0696252851303490b660e9803703a907960f288d885af161c05642d587560bca168c59f092a1672162c09f07f10afe1a4854283d30c640f48d4884f710ec225865c84c7027418083911b31097e1d0846b09ae097a01cc27b0b4200e41a182be828b05141318120807316941b0803906cd085610a837c830308e42fb8180857f0d142c8405d852a0172159c46f050a15a40c242af881a1da2154c44d03890a460b781d10fb90a3e56c88f315a22b5c1048aa0836706cc01f428d800e05fa13dc5a109d21692130cc7d0b39097e22588190ee9061e2988593030d095e28381b2807300e417d40bf817e02d42a34255824a09a2128c041141d03ce0798cec849f076c1224249889619dc1c24241898a34da0e5c261046906f61c381ca83771ce439a40618376) (q (ReplayFast.packedGroup 6 0x4744fa81ef01422b84586851b034a01fc250858504c62be203cc15b000e020434781550be6076c240809908da106c10284470c3e02ec477840f01d6103c46c8739015e01e40c98a5b132d01e64d78835013601e421b40bb800e02042f9868f0132106c30f815502b6120422381490176034441381c3162d0346207815503b6236439c80af14ba1edc0e180d08177001c04085f30d1e026420d861f02aa056c240844702921e540e188fe8133056c040815503b60264477840f017603ae08a8017136d02ee20788d90e7202bc6b889968133020434781550be6076c04c80bb081e08bc003848b0e7202bc0688a5114ba268c4cf8973133a03561798d9e81a32b046bb89a6817702640ad815501a102d618b80b5017632a2068c8f711f6065445e409982b60a0c040868f02aa17cc0ed8471012202640658a3d0b76034447f80d5002e26aa06ac0e7081e236439e84f7002e126c4b981ef1339034634781db0a22158419b81d506b6098204cc09108e20a0c0aa84810e0e163408b84490cfa19ec14580d103aa0fa42b088ff081e122c39c80af192a269a040c1550102056c04c80d501f9034e0698b9c81ab02640ad8081024e116406a80eb081e084c4ee825f175103ae46681cf1251035622c80d5081e236439c80af01d6103c46c873902f2103c46c8739015e11641eb820281fb2d4c4ac8c3b187a18942f7825081d708844da40d5919a008c09440c7812206ac383409981022c3c0408b1b02b6020404c8901081e236439c80af018e04dc4da40c782b6020404c89011586083c4d4409984622c52040c155018e03544c6815b028e03544d280eb01ce08ac06380d5131a020404c81b7187e1a5c38683f117e9026607580d5018e056c073822b131a0a0c089837301322c4c3238d4681d7031c06a898d02b62594464896701d603f206ac1a9010211b406a80750256069c4e28419016e05a40b189c881ab1034063815b031a05ec0ad80d5018f031c55580c7134a031c083815b010223f4073822b08da0a0c00382690d260f64167828b005e026c36e8cb709ee05a405682f108320ae456d4269961a031e06381a980ea265a063c081018e01d4095840d08da069c4eb89c5083206a40b4877c825711b420681a711b21cf4095899c818f056c06342519a8e273a0a3cb5516ae26cc488862504b500be52d802f028d08861b7820394ba2772100c1f1182106360c688ce835715841e5413783e62ca2040c08102aa056c1018137161e056c1018155010204dc3bd809996222aac47e89a501322c4a09bc201093a122c39c8217163626a455786191639020609b815502b60204110839502fe2c3c3bd81ab1555088609b815502b6080c1008af11352035c5614081826e05540ad828308e2024412882210ac2075c0ea833701020ea41df4251961e1dec55f8aab11fa06ae0d589a484432c54100c075135622f44d1835d132d04de0ad8007024a317c11882a5026e0a940aa84a9040608041ca8221161e1dec1158251199908060aa822f09161cf43978b1500ea0a4445e8c8f132d04de100863d08e2153c09b85b281a7034c4e74127824e276a08ac9b7022a2caa129c50d0c15062e1af818a84a32aac14c89a4849f001c15181e4848b0ea4174423f800e0db2118c277046108f62fa84230acd051608e81448463001c1ec4113853614ac4e9402f813626e2010c3b913a5001e0108283022611cc01783fb0d3a157c01f8635000e0032117c45706e100be017823d13ed00be010802e814f01044e3402f82be00bc1288a14805f057c0898473050602442b482cd14f600f4053844b005d08861d689b28437103c12940d381a630f20e7c45903ba097a0e4c92900ea23020bfcb9d02fe26e2089c1550226001c11e89fb047a057c4fa8233047e08f446981c913ce083c4b941c9881e236439c80af13fe29744bb411382aa044c2f1822f13f106de4e88107181105fe0838b7e82430104577411382be178c11789f500ea25ca063c0751179003616c81c1051a1b2a003c2c30242003431b847307f6049413b876500fa001c13482670b62031c0aa82cd020a044c18885650392057c3668c67046614842ed83bb1a3e0f34189830d080202b41d88c4f01723172090c00d059a132a053c03f02fe075a006c15f001901e6145835480730e9c1d5856108c600e203bc077014d0036006802113e90056468807512dd00360aa800d004227ea006c00d004225ca006c079001a08cc010801501ca116418d8739015e085c09085af1431048609089fc80f300341188903001a08c445e800d046608c4011801500f21cd439c81b9120901e64a782af1295005603c800d80420054500800d002a00840db897b004606ee20781cf04ca115c60941b7801a03ec010824e801b0054010800d047e23520c6c50112d900562f181db002a06340108997081e236439c81b91405063600a85e303b60084207897511b229f439c818d12f906c60dc81ba802b178c11f802111a500360ad8244800f00640068007002a06c20bcc1b916b904a64b7891504d6252a093c53512d90406009812880c7049c0bc81770202018c6c9821b0441062e09381d503ae06d40db817709761d1c0c541b1824e0b8a08ac0d71685030604d80c0801f06c4646800f0229097e4b7820f16b9025e2dc809684a72e0c0f88b288427) (ReplayFast.packedGroup 6 0x344d4802300761bb40068015002e020200ac04500290036026815b004611cc01d86ed050a0034020869d0abe0fec01f833500420e541c5817e80832c4c2f289a501361cc45cd400d809a0034011847300760a140038637054204941fd826703f6010403e80910ad2062a026c40d004611cc01d86ed050a001c033869d0abe01341fd803f0516188c2dc80790bca0d6469e86090f0a13ec17e81bd0b49019e03a89a6801b27d403a802308e60a14033806b058e269c2af83fb007e18d4006407980ea26b2035c0750046001c02689a680cf01d401184730c6e0fec4d3403b804600ec033815508e6269c34e806a80cf057c01182eb0cca00ec1f6806713a9012e27d83870cad00ee025803b027a008c0038079057601345564079807601e401182b302be0eb2025c03b00f2012c0af8b52807701e409e803b011202640af80d28133057c01183ed186d022601d807902be008c31b8473010f0fec61b403b80f204f40118007010e012c15d804d02be00ea025c15f004618dc0928473020e0fec6038637050a153c082804b131217f2043c07902b6008c159815f098e04f41ca8dbd069e05fa03cc15b004601d403c8915002e2d0439a8739015e03942d787b316ba131c594407982b601d40118079098e0acc0438d77015e1ce439a8af0810f01d409e821b039101e603a8045027a00542078265040101ae003804d08560aea033c0a705662762031c39d06f900be11780bb005e28d418d403b85b630e2009c1ad00c50046008801305ad008e0af802302aa26ac03c800700d60a0c033802302aa00ec1b0828b02b61a8422c8d31117a103c24587390e76085c0f189730a36367c2dc89ad0c4a19ac527864a80f3055401189a480cf008c0aa89a6807700ec0aa8023135100be5c3809b04b9008e01780231621018e5f88397180d00c60468086805f018c03c80e5004611ec03581550506001c03380890d42236c1b0823f051600bc36e86df0a961c6436287871626189467d866b07be0fac1f2857300622afc5708aed023a017c22f839708720c8c1a880c080631a840aa828301220ae42b080ad0b3a075c01880b48113008c586407980460262031c02300762c3a011c03b00d6018c068840f0142022401180170cca03e403c810f08ae1ce4606855911b62f7a011c06b0542001c0f2802303623032044c0eb174e077414b84571882022460782b9184503ae01181b1181d028603180a1163e01ac141806681a3018c068866501d6011407e81dd01f103f622b815b129903e60d88b8481d7008c0ad81b11299034601d806300d60a0c58d80d100cf001c153806681a3056c4b840bb929e257c496840301ad018e050806308b202ec18d873901a206e422c810b0635034622c831b0e7201ac0dc80070542079458c40bb8142018c22c806b017603440ee80450362056c48f40d181a2236c0ad82ee81a3056c4b540bb80d6028400382a103ca02ec0ad8023047609bc0cf40bb80c6056c48240a18142018c01d80808143018c0224081963a06c4578401582b600540d8894a80c701ac1418007054e018c033c68f059d018e01d828300d6028458a403b80762c4401d815500ea26aa01dc06702aa00ec03189a502aa180c01085e50c4a056c12d839480cf01d40318155081a236439c821703d226b2031c28300d60284090803b807605544d28063010200ec0ad8155017603940b9802f0a961e1c67e8b1280c701ac150803b0122180c141800701a2158408681d713ea018c033818a81a301ac04080d08177259c0a289248133056c47e408180d600ec14180a11619015e2e0845d08e2140c0f18080807702440aa840d00ea236439c87030176026401d80eb0ac20ae4122805681d7056c0aa83468077026405d840d11b21ce43818075012201ac0aa8283000e0a842a7816d01d6158415c810d03ae075405681b51a3e00ec02bc99d135a0b144d0403b8932015c01d40eb80d6034630186a5047d02ee03a806b02aa0a0c05089a681330a0c03a809102aa026420688d90e76140c2a780cb071d02860038d308133026431489a3081a236439d81e30a06116423885c10103020448c409980ea2a1a040c3c70c96032c16e8545025d01e624587390372304c06b8baa80830104603406b82be0554035808100f22d544db8045168606c45af408180d62aac22c806b00f202043018283000e026431280a1081e122c39c8217155a1a841b0828b0cc619ac2f083eb0bda17ac12c840f09161cf438c8739037215dc3df87bb13620e6c02f832501f20c8a050caad0506001c1b082bb02b622fc0d88023121502660358079156501ae0358b1102aa02640358079162618942f7825b134902660aa80990c4a01ac0ad86491191026603c8b1300d705540358099135501ae04c8079014202ec0aa840f08b201aa05dc09902b612b2050c0bb0412116404c80810506001c05d80a106c2093c145815b0f1229f43c5840b00de23140c788c6817701e404c8155135902860ad81551195026609e807901020a0c00380a101320aec1b080bb04ca310a05dc459081e083c0cd4099814201e401181bb081e0262050c13d00f20204141800701420aec1b080bb070a2c7a05dc4591582077458c40a180f2056c0118905036223da04cc1e711b101e604081db00f2001c34781550be62afc40b89a51036)))) (q (q (ReplayFast.packedGroup 6 0xbea014c68d0b0a07fa009c013000a001c568402380a20c7a00bc0291599004e01180070086029c0098ab515aa005c56b840d04da2584042873d0b720de438c84f700962b241cd846d02a600d4479404b826a1b9a021c01300ea2b52009c0610026001c0218ad9002e284456b40438062018400980070526006c56b81fd11e600ae02789ea803717cc01d8d7d025a01ec0368573159a2b2c0298ac8802701840188007014e005c56b862908b2054c479803b000a09b40098ac90a32006c147868d046a16e40258acd0726027c24487390e761c0c0f186530a8a16742d28573075229b4565401b814e054c479840f04da27ac04e81828027001c053801715ae11640a9856b0e76078c00989eb15ae029c002826d046e00ac56c81c700360152015c68d03fe010c0158d5f0b0a082a009c00715ae11642b587390e060e6c4798aa101ce128c4f582290a36001c002828f00261a3403f85730b0a37fc5664065872615ec0324061956a01cc030815b11e101ce0aa80a680c3103c55a8287158a116418d8739015e06e4563806114ba2a7a030c68f007609b4119824d01e6188c31c863b012e01ca02ac0a70046054c02a815511e501560a9805504da02cc0308155156a2b642728ad7010a16e4018868d05ca27aa030c0b50166054c02a806102aa2b64054801715ad02a655a80e704da02142dc80a9159208d401840a98b7233c439e84f70e32017c1cd80cf028213ec11480a9038902ce05980b582aa2b3a059c15300aa09b4059806102aa2ad46788739042e005c56b80cd010a16f42e286d1052a17dc07a8801100a17b46788739042e18bc33585290e2a1d441f5873d0e32180c45d803104822b341cc82b7159213f421185190746315c4f240b388aa02cc0aa8ab48167054c02a80fe80c3055455040558806103c47d400f8bfe1204077803b009e109c11c80610d1a36042be818104b206fc007805481531a3401840a7800e266a050c63705020952009c1a5002502660638012807300e4009408b8116004a049c1510025024613f8012811f0b54009408d8e0e004a044c1770025021e048801281030234009407d8aa2004a03cc1d7002501de0e88012803300640b2407380320892036c019039501ae00c821480cf00643b1406180320cfa026c0190629012e00c81188083006468f403f80321dd201ec0190975007600c801c8077001c401403783a6004a018c00715a500be00c816f0f69008e13e801280431584009401f8572004a00cc007100d005e1448012802b07540094007800e004e009815b143d004e00b80150026235c50e840f143e0a1c51788d90e7202bc0aa87b312fd005e00a8279143d005600a8021143d005600c8a31002a005c156879b068214f400f83bb0045007e07d801e804711b40304015802e287c00a8dc9143a004c20786ed145e023c46c40158032287c0aa899514ae004c00a8a2f03be07f200ac0190026103c0118cf119d20052011c01902aa023c4ca401594ea289c247855907262a5c533801514fd005e50f80230026103c07d8155003e00bc6e380311466005c06b8a368063004c207801700621bf42478dfd0e7100c6009840f03e2004c00c8a490fca29c453a87e3041e28bc0e58a6e805f11b400980751302069c4c28419016e05a40b18986804703ec00c801f146211b41dd812509020a9418e402182b6235a00cc01912fe004c33280450362288a00dc5b905ed00660aa8a1e802b15740314013897a28a2008c393081e03743b8400d86520cb4200400b801602cc05c8caa801732d405e8ca48013002400d80c50785001e00580230d320a1400382cf002217dc37681cd0516057c2398015001a0fdc66280190c26004c2af83fb066a16943118635006e2a9440d88330042204a009c00b001a008c2118699050a001c1678011040e057c3018645005e0ed40098ccf19ae08b40498274805f02442b48a7b007a0ecc1b540198016003421183f300461a641428007059e004437681cd051605540ad815f002a071401f827b0abe15a40c383b50026038466e837f19be01cc5868367005d0036011800b0d320a1400382cf002211cc00a8621001a157c218846107f60b6431a816f038200640d9400d8016008c34c8285000e0b3c00886210b8e07d42fb861f0dda07340aa815b02be11cc00a810100760104006823d04a613bc036822301ee00c403b80b4808320bc40b88110ffa277c3db403b8b8e05c4646803b001a0564627825312f100460aa815b0016057c0118473002a1a641428007057627341598d7d07da36f40c285c70b9e173400880410096108c169801301c23374660809b00e5012e2f98631083a111c0ec85548083205c3fb8811101606543db403b82e208640f58139001900de2e686350eea095c11e859d0b060eba00ac0150046002c0ed80a90ae211cc0af815507ba00dc4d3803b15d601040d88b4a80831c3439c8735185100ee556870d0e7233c45864037955a2c345858403135a2c340f88af4804300fc2dc8cf103c21ce4065821701c619ac1b18036802b008c6fb800b82be002a006c7750191002e0aa800d002a273c0ad896301ca008c01d86ed187a11cc14f81b90b5e1c5c2a5878700422e7461b8d290c5e1a742af83fb07be0fac005866b089630742b9859d0b4210b40258bf28043008c31b8086802b) (q (ReplayFast.packedGroup 5 0x55c2338143034605744cd83bd0d722b341c388f308f62b24072830108260b0439280ab0bc212e2008c01115a2055c0088ad100020e82008cad50026011c5508017133603d408f815311e600442ff82b105ce00942c2864d0d0610f4225821f085a2b24016805f190500960238aa115aa005c4cd80f500220ac417385ff02a6004c07880250ae61a0c24f821f18fe357c11382470312065c1828076804b2b341c98ad5008e2a8400b899b002209c456b89610e721c0c39d80f505620b9c04a85ff0906103400985d906ee04c41ba8ac905fe2b2c2198025159e021c02b401195aa011c55080171336054c47980f515b2009c14582e7012a00bc0088acc805f011c5508ad515b200bc56b89610e72085c0f4402f802e266c07a802705160b9c05280a3052a2ad408f80130076297c05081f9005e01045678473012202042dc84070d99009e2f280171336047c20688051002004c01d831915ae11cc0258acb0732115c39a802703da0f9c3ad8a2d0e762b3455a86230c5618b42bc87130a060aac377825514be028c05281f9005e0104567817501da1afc1c48709074609cc669404188e60104040813a8097179400b899b0aba012c55a805d0da210a422a87830f0a2b3c35a82fd00ca156456680631591012e0a988f3023e004c03886ef159a0254008c57b0021005e1a6840d00922b2c00985ff14822b5c22c89610e7202bc0f98017156901260d8845701ae2b6455a85ff002f18f43268016808f2b542068013008e266c52e81f1099202bc5658ad90e722904088404795aa17a41038485081a11d4009815311e6090c07381a71592011c565839908ae1cd405881911062121c39c873b019613042dc805b0e261b9c5678379076e0f140b086e301060d5c08d404791e6069c56480e70bd2103423a8013016e2b3c1db845506ba33c42698ad70e721cf402d8a410dc61cbc56c80e90e8601bc2e1811a807306e439c8038800b1a541728009000900fe2e8820c805b011c016401d8d1a17cc02184a70eae137400e403991b213541f08d1c801f1474007403788fe059a00ec6cb006d002e03e8092800b171c2e680048013160c025400580ce00fc32f400182ae007c01c86a3015a014c27583ab000a11f40ae80510042022c0438099009e124c047807902d600042228345034206640ce82d100160f2412180490012007201cc3ab0e9200e4029c3ab0d221d242318321000a021c01080531a4e01e2029c08700420d92028c3ab010e00841b28d39000a021c0108078809f02040448078805b3514016806880970c3c28484f88003012c05f8000809702fc1fa40438d1a01aa01ac4bf0896) (ReplayFast.packedGroup 4 0x37c19383eb060617142de8d210ccd001656c80230e7a13dc0008ad1000623cc2078011002600ec0128acd004e2b2402f800515420a3c073813f024627ac0848acf159608a406a400595b200945668011002600ec0158ad708e600144f5402b804e2b640128acd00461cec0f1850300022b4400884590c4a27ac21882e5083616e4567864b0186151416e838908e233fa013cad9004a2b3400b899b0006000400880130076108c28c83a3061207dc013828f0bee03d421882c9006d009e17685190746108c0fb8033027e048c0be402580461ce410b870300022b4400882c500ca2b244f5843307fa040c550402380022b4400188f3081e0044009803b08f223645658ad70d2a04fc0918acf01b22b3200bc00115a2000c479840f0022004c01d80e5002e2b642d786df015e1ad439c847911b2036c5658ad7159a1a540914017800623cc008868d001e1ce405787b300462ad2007c00115a2004400d8ad708b2000c479856b09122b241c980351599000e008802b00062b5c0a9899b013600045688ad9053e00e2001c1531336000c565800115a2004c5208044800700ec0088017159e054c106803f13361724012868d001e17cc021800300b100960008ad103622b6200bc00115a2100c0a9899b03e20124550400180022b2c00884210d3e))) (q (q (ReplayFast.packedGroup 3 0x1c0c08f80130076002456781e101960234565833d0696053c00e4009806a17cc346803b060e0ce40354005802e266c241800300022b44008803b15b2001434a8ad7051e11642fb80f500de2b340048ac9084614641d181f705da003401b803307820062004cad9000a000456880110d2a2b5c22c806f159a007c56589eb0022000400180050d2a0a3c11b8ad915a22b5c22c806f159a0024479805f0736005c4cd80f50bee008c39e87190e72085c08f8483081e180c4028801002600ec0128acf077611b40d782f7043a172401e82ff0a660d24191845100160b741c68a9502660052012c05f0736189420782df056e) (ReplayFast.packedGroup 2 0x1b1c39c87030022006c56b8459013e0c2c14e82bd1a460b740418acb067611c40108368801300140088035159a027c0008ad1072608d4211800f0e721c0c346801713360844009803b001233041d4801d02962b2c19e834a8013004400b899b000a08440008ad1046a16e401a8acd013e0e4c211800f0e72)) (q (ReplayFast.packedGroup 1 0x17cc007873d09ee0024564805f00162b342c280290d02013455080e7021208a4125814d0491002e00188f300122b2402f800115a20e6c002800f0e8a) (ReplayFast.packedGroup 0 0x62001c01d801100022b4400188f3081e005c4cd80050d1a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23230 : (runProg 6 (evenMask 217) (s23230,get4 s23230 0) p23230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4461 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h24 h26 h64 h78 h80 h87 h90
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u88 := (R u24 Z1201 24)
  have u22 := (R u24 (R u23 (R u8 Z1204 8) 23) 24)
  have u20 := (R u24 (R u23 (R u8 Z1207 8) 23) 24)
  have u32 := (R u24 (R u23 (R u8 Z1209 8) 23) 24)
  have u56 := (R u24 (R u23 (R u8 Z1211 8) 23) 24)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23230 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4429 u26 26) u32 32) u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1304 u90 90),(R Z5361 u20 20),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2241 107),Z5816,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u65 Z239 65),Z4610,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u78 Z1555 78),(R Z5494 u22 22),(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6800,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3262⟩,⟨⟨Z579,(R (R Z4988 u26 26) u90 90),Z579,Z579⟩,⟨(R u43 Z1789 43),(R (R Z5637 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R (R Z2651 u20 20) u56 56),Z3585⟩,⟨⟨(R Z933 u90 90),(R Z5210 u22 22),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z2044,(R Z5728 u56 56),Z2044,Z2044⟩,Z2818,Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4458 u26 26) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1409,(R (R (R Z5434 u22 22) u26 26) u90 90),Z1409,Z1409⟩,⟨(R u107 Z2274 107),(R Z5848 u56 56),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3104⟩,⟨⟨(R u23 Z320 23),Z4682,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1599,(R (R (R Z5588 u26 26) u32 32) u90 90),Z1599,Z1599⟩,⟨(R u49 Z2499 49),(R Z6873 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3308⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5005,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1853,(R Z5653 u32 32),Z1853,Z1853⟩,Z2675,Z3680⟩,⟨⟨Z1031,(R (R Z5240 u26 26) u90 90),Z1031,Z1031⟩,⟨Z2078,Z5746,Z2078,Z2078⟩,(R Z2890 u88 88),Z4088⟩⟩,⟨⟨⟨Z87,Z4496,Z87,Z87⟩,⟨Z1459,(R Z5451 u22 22),Z1459,Z1459⟩,⟨(R u109 Z2319 109),(R Z5869 u56 56),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4926,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1655,(R (R (R Z5604 u26 26) u56 56) u90 90),Z1655,Z1655⟩,⟨(R u49 Z2524 49),(R Z7162 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3339⟩,⟨⟨(R Z746 u16 16),Z5026,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1913,Z5684,Z1913,Z1913⟩,(R u113 Z2726 113),Z3762⟩,⟨⟨(R Z1094 u87 87),(R Z5275 u32 32),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5768 u32 32),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2958,Z4208⟩⟩,⟨⟨⟨Z177,(R Z4566 u32 32),Z177,Z177⟩,⟨Z1507,(R (R Z5477 u22 22) u56 56),Z1507,Z1507⟩,⟨(R u109 Z2356 109),(R Z6710 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3209⟩,⟨⟨(R Z509 u90 90),(R Z4959 u22 22),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1748,(R (R Z5620 u26 26) u90 90),Z1748,Z1748⟩,⟨Z2574,(R Z7842 u64 64),Z2574,Z2574⟩,Z3465⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R Z5047 u56 56),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,⟨Z1990,(R Z5708 u32 32),Z1990,Z1990⟩,Z2776,Z3840⟩,⟨⟨(R u24 (R u23 Z1153 23) 24),(R (R (R Z5317 u20 20) u22 22) u32 32),(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨(R u43 Z2214 43),Z5796,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2999,(R Z4328 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4436 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1362,(R (R Z5373 u20 20) u32 32),Z1362,Z1362⟩,⟨(R u43 Z2246 43),Z5830,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u78 Z282 78),Z4620,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u78 Z1565 78),(R Z5498 u22 22),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R Z2457 u16 16),Z6833,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3293⟩,⟨⟨(R Z590 u16 16),Z4993,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u107 Z1815 107),(R (R Z5641 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2661,Z3604⟩,⟨⟨Z970,(R Z5215 u22 22),Z970,Z970⟩,⟨Z2050,Z5732,Z2050,Z2050⟩,Z2830,Z4054⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4463 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1413,(R (R (R Z5438 u22 22) u26 26) u90 90),Z1413,Z1413⟩,⟨(R u45 Z2299 45),(R Z5853 u56 56),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z348 u72 72),Z4690,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1608,(R (R Z5592 u26 26) u90 90),Z1608,Z1608⟩,⟨(R u113 Z2508 113),(R Z6900 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3313⟩,⟨⟨(R u109 Z660 109),Z5009,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1867,Z5660,Z1867,Z1867⟩,(R u49 Z2682 49),Z3688⟩,⟨⟨(R Z1040 u88 88),(R (R Z5244 u26 26) u90 90),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2087,Z5751,Z2087,Z2087⟩,(R u49 Z2902 49),Z4100⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4522,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1466,(R Z5456 u22 22),Z1466,Z1466⟩,⟨(R u109 Z2324 109),Z6008,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3176⟩,⟨⟨Z455,Z4932,Z455,Z455⟩,⟨(R u80 Z1663 80),(R (R (R Z5608 u26 26) u32 32) u90 90),(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨(R u49 Z2529 49),Z7733,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3412⟩,⟨⟨Z750,(R Z5032 u56 56),Z750,Z750⟩,⟨(R u109 Z1930 109),Z5691,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2751,Z3767⟩,⟨⟨Z1131,Z5290,Z1131,Z1131⟩,⟨Z2177,(R Z5773 u32 32),Z2177,Z2177⟩,Z2975,Z4224⟩⟩,⟨⟨⟨(R Z189 u72 72),(R Z4578 u32 32),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1516,(R Z5481 u22 22),Z1516,Z1516⟩,⟨(R u109 Z2360 109),(R Z6730 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u43 Z525 43),(R Z4963 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1768,(R (R Z5624 u26 26) u90 90),Z1768,Z1768⟩,(R u113 Z2602 113),Z3491⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5051 u56 56),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1994,(R (R Z5713 u32 32) u56 56),Z1994,Z1994⟩,Z2780,Z3861⟩,⟨⟨(R u24 (R u23 Z1157 23) 24),(R (R (R Z5341 u20 20) u26 26) u90 90),(R u24 (R u23 Z1157 23) 24),(R u24 (R u23 Z1157 23) 24)⟩,⟨(R u43 Z2221 43),Z5801,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u43 Z3009 43),(R Z4348 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4446 u26 26) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1385,(R (R Z5399 u20 20) u56 56),Z1385,Z1385⟩,⟨(R u43 Z2250 43),Z5836,(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u78 Z293 78),(R Z4636 u56 56),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1585,(R Z5502 u22 22),Z1585,Z1585⟩,⟨(R u80 Z2479 80),Z6860,(R u80 Z2479 80),(R u80 Z2479 80)⟩,Z3298⟩,⟨⟨(R u80 Z603 80),Z4997,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R u107 Z1828 107),(R (R Z5645 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2666,Z3635⟩,⟨⟨(R Z984 u87 87),(R Z5219 u22 22),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u8 Z2056 8),Z5737,(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R Z2839 u87 87),(R Z4064 u22 22)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4467 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1445,(R (R (R Z5442 u22 22) u26 26) u90 90),Z1445,Z1445⟩,⟨(R u45 Z2308 45),Z5860,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z352 u87 87),(R Z4714 u56 56),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1617,(R (R Z5596 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u113 Z2513 113),Z7101,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3317⟩,⟨⟨(R u80 (R u78 Z700 78) 80),(R Z5013 u32 32),(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1885,(R Z5666 u32 32),Z1885,Z1885⟩,(R u113 Z2708 113),Z3733⟩,⟨⟨(R u23 Z1057 23),Z5249,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R Z2099 u72 72),(R (R Z5757 u32 32) u56 56),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u113 Z2928 113),Z4120⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4540 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1471,(R (R Z5460 u22 22) u56 56),Z1471,Z1471⟩,⟨(R u109 Z2328 109),Z6428,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4936,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5612 u26 26) u32 32) u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),(R Z7768 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3433⟩,⟨⟨Z776,(R Z5038 u56 56),Z776,Z776⟩,⟨Z1950,(R Z5698 u56 56),Z1950,Z1950⟩,Z2764,Z3794⟩,⟨⟨(R Z1142 u88 88),Z5305,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2202,(R Z5778 u32 32),Z2202,Z2202⟩,Z2986,Z4246⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4586 u32 32),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u32 32),(R Z5485 u22 22),(R (R (R Z1541 u22 22) u26 26) u32 32),(R (R (R Z1541 u22 22) u26 26) u32 32)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6738,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3238⟩,⟨⟨(R u107 Z551 107),(R (R Z4980 u26 26) u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1772,(R (R Z5629 u26 26) u90 90),Z1772,Z1772⟩,(R u113 Z2612 113),Z3553⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5056,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2017,Z5718,Z2017,Z2017⟩,Z2785,Z3868⟩,⟨⟨(R u23 Z1168 23),(R (R (R Z5345 u20 20) u26 26) u90 90),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2225 43),(R Z5807 u56 56),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3028 107),(R (R Z4356 u22 22) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4451 u26 26) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1398,(R Z5416 u20 20),Z1398,Z1398⟩,⟨(R u107 Z2270 107),Z5841,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3100⟩,⟨⟨(R u8 Z305 8),Z4648,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u23 Z1589 23),(R Z5506 u22 22),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u49 Z2490 49),Z6869,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3303⟩,⟨⟨(R u45 Z631 45),Z5001,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1840,(R (R (R Z5649 u26 26) u56 56) u90 90),Z1840,Z1840⟩,Z2671,Z3654⟩,⟨⟨Z1018,(R (R Z5236 u26 26) u90 90),Z1018,Z1018⟩,⟨(R u8 Z2064 8),Z5742,(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2872,Z4074⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4476 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1449,(R Z5447 u22 22),Z1449,Z1449⟩,⟨(R u45 Z2312 45),(R Z5865 u56 56),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4732,(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨(R Z1623 u87 87),(R (R Z5600 u26 26) u90 90),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2519 113),(R Z7151 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3324⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z5019 u32 32),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1889,(R Z5671 u32 32),Z1889,Z1889⟩,(R u113 Z2718 113),Z3758⟩,⟨⟨(R Z1089 u87 87),Z5263,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5761 u32 32),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2946,(R (R Z4204 u26 26) u90 90)⟩⟩,⟨⟨⟨Z141,Z4548,Z141,Z141⟩,⟨Z1503,(R Z5473 u22 22),Z1503,Z1503⟩,⟨(R u45 Z2332 45),Z6664,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3205⟩,⟨⟨(R u78 Z492 78),(R Z4954 u22 22),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5616 u26 26) u32 32) u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R Z7817 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3460⟩,⟨⟨(R u80 Z809 80),Z5042,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1979,(R Z5704 u56 56),Z1979,Z1979⟩,Z2772,Z3810⟩,⟨⟨(R u24 (R u23 Z1149 23) 24),(R Z5309 u56 56),(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨Z2206,(R Z5787 u32 32),Z2206,Z2206⟩,(R Z2995 u90 90),(R Z4280 u20 20)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4598,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u78 Z1548 78),(R Z5489 u22 22),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6746,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3255⟩,⟨⟨Z559,(R (R Z4984 u26 26) u90 90),Z559,Z559⟩,⟨Z1780,(R (R Z5633 u26 26) u90 90),Z1780,Z1780⟩,Z2626,Z3575⟩,⟨⟨Z922,(R Z5201 u20 20),Z922,Z922⟩,⟨Z2022,Z5723,Z2022,Z2022⟩,(R u23 Z2805 23),Z3878⟩,⟨⟨Z1292,(R (R (R Z5349 u20 20) u26 26) u90 90),Z1292,Z1292⟩,⟨(R u107 Z2232 107),(R Z5812 u56 56),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3037 107),(R (R Z4423 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4430 u26 26) u32 32) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1305 u90 90),(R Z5362 u20 20),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u43 Z2243 43),Z5821,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3052⟩,⟨⟨Z247,Z4612,Z247,Z247⟩,⟨(R u78 Z1559 78),(R (R Z5495 u22 22) u56 56),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6810,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3263⟩,⟨⟨(R Z586 u16 16),(R (R Z4989 u26 26) u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u43 Z1792 43),(R (R Z5638 u26 26) u90 90),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R (R Z2653 u20 20) u56 56),Z3598⟩,⟨⟨(R Z934 u90 90),(R Z5211 u22 22),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z2046,Z5729,Z2046,Z2046⟩,Z2819,Z3884⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4460 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1410,(R (R (R Z5435 u22 22) u26 26) u90 90),Z1410,Z1410⟩,⟨(R u107 Z2276 107),Z5850,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3105⟩,⟨⟨Z341,Z4684,Z341,Z341⟩,⟨Z1601,(R (R Z5589 u26 26) u90 90),Z1601,Z1601⟩,⟨(R u49 Z2505 49),(R Z6880 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3310⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5006,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1859,Z5654,Z1859,Z1859⟩,Z2677,Z3682⟩,⟨⟨(R Z1036 u88 88),(R (R Z5241 u26 26) u90 90),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2081,(R Z5747 u56 56),Z2081,Z2081⟩,(R Z2891 u88 88),Z4092⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4512,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1462 u90 90),(R Z5452 u22 22),(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨(R u109 Z2320 109),(R Z5871 u56 56),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3153⟩,⟨⟨(R u1 Z414 1),(R Z4927 u32 32),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u80 Z1657 80),(R (R Z5605 u26 26) u90 90),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u49 Z2525 49),(R Z7172 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3363⟩,⟨⟨(R Z747 u16 16),Z5027,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 Z1918 109),Z5685,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2731,Z3763⟩,⟨⟨Z1126,(R Z5276 u32 32),Z1126,Z1126⟩,⟨Z2155,(R (R Z5770 u32 32) u56 56),Z2155,Z2155⟩,Z2960,Z4212⟩⟩,⟨⟨⟨Z183,(R Z4568 u32 32),Z183,Z183⟩,⟨Z1513,(R Z5478 u22 22),Z1513,Z1513⟩,⟨(R u109 Z2357 109),(R Z6712 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3210⟩,⟨⟨Z512,(R Z4960 u22 22),Z512,Z512⟩,⟨Z1749,(R (R (R Z5621 u26 26) u56 56) u90 90),Z1749,Z1749⟩,⟨(R u49 Z2576 49),(R Z7852 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3467⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5048,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1991,(R Z5709 u32 32),Z1991,Z1991⟩,Z2777,Z3854⟩,⟨⟨(R u24 (R u23 Z1154 23) 24),(R (R (R Z5323 u20 20) u22 22) u56 56),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u43 Z2216 43),(R Z5798 u56 56),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u43 Z3002 43),(R Z4338 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4438 u26 26) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1371,(R (R Z5375 u20 20) u32 32),Z1371,Z1371⟩,⟨(R u43 Z2247 43),Z5831,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3075 u64 64)⟩,⟨⟨Z283,Z4624,Z283,Z283⟩,⟨Z1572,(R (R Z5499 u22 22) u56 56),Z1572,Z1572⟩,⟨(R (R Z2458 u16 16) u64 64),Z6842,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3294⟩,⟨⟨(R Z591 u16 16),Z4994,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u107 Z1818 107),(R (R Z5642 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2662,Z3613⟩,⟨⟨Z971,(R Z5216 u22 22),Z971,Z971⟩,⟨Z2051,(R Z5734 u56 56),Z2051,Z2051⟩,Z2834,Z4056⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4464 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1423,(R (R (R (R Z5439 u22 22) u26 26) u56 56) u90 90),Z1423,Z1423⟩,⟨(R u45 Z2300 45),Z5854,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4696 u56 56),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1610,(R (R Z5593 u26 26) u90 90),Z1610,Z1610⟩,⟨(R u113 Z2509 113),Z6995,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3314⟩,⟨⟨(R u109 Z663 109),Z5010,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1870,Z5661,Z1870,Z1870⟩,(R u49 Z2687 49),Z3708⟩,⟨⟨(R Z1041 u88 88),(R (R Z5245 u26 26) u90 90),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2089,Z5752,Z2089,Z2089⟩,Z2916,Z4104⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4524,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1467,(R Z5457 u22 22),Z1467,Z1467⟩,⟨(R u109 Z2325 109),(R Z6100 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z459,(R Z4933 u56 56),Z459,Z459⟩,⟨(R u80 Z1667 80),(R (R (R Z5609 u26 26) u32 32) u90 90),(R u80 Z1667 80),(R u80 Z1667 80)⟩,⟨(R u49 Z2531 49),(R Z7740 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3415⟩,⟨⟨(R u80 Z756 80),Z5033,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1939,Z5693,Z1939,Z1939⟩,(R (R Z2757 u22 22) u56 56),Z3773⟩,⟨⟨Z1138,Z5296,Z1138,Z1138⟩,⟨Z2178,(R (R Z5775 u32 32) u56 56),Z2178,Z2178⟩,Z2978,Z4232⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4580 u32 32),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1517,(R Z5482 u22 22),Z1517,Z1517⟩,⟨(R u109 Z2361 109),Z6731,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u43 Z531 43),(R Z4964 u22 22),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1769,(R (R Z5626 u26 26) u90 90),Z1769,Z1769⟩,(R u113 Z2603 113),Z3498⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5053 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1995,(R Z5714 u32 32),Z1995,Z1995⟩,Z2781,Z3863⟩,⟨⟨(R u23 Z1160 23),(R (R (R (R Z5342 u20 20) u26 26) u32 32) u90 90),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u43 Z2222 43),(R Z5803 u56 56),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3011 43),(R Z4350 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4448 u26 26) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1388,(R Z5401 u20 20),Z1388,Z1388⟩,⟨(R u43 Z2251 43),Z5837,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3092⟩,⟨⟨(R Z296 u72 72),Z4642,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u23 Z1586 23),(R (R Z5503 u22 22) u56 56),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u80 Z2480 80),(R Z6862 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3299⟩,⟨⟨(R u80 Z604 80),(R Z4998 u56 56),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨(R u107 Z1830 107),(R (R Z5646 u26 26) u90 90),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2667,Z3649⟩,⟨⟨(R Z985 u87 87),(R Z5220 u22 22),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u8 Z2058 8),(R Z5739 u56 56),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2867,(R (R Z4069 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4468 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1446,(R Z5443 u22 22),Z1446,Z1446⟩,⟨(R u45 Z2309 45),Z5861,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4716 u56 56),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1619 u87 87),(R (R Z5597 u26 26) u90 90),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2515 113),(R Z7106 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3318⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5014 u32 32),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1886,(R (R Z5668 u32 32) u56 56),Z1886,Z1886⟩,(R u113 Z2712 113),Z3735⟩,⟨⟨(R Z1067 u22 22),Z5253,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R Z2100 u72 72),(R Z5758 u32 32),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u113 Z2934 113),(R Z4193 u22 22)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4542,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1493,(R Z5461 u22 22),Z1493,Z1493⟩,⟨Z2329,(R Z6566 u64 64),Z2329,Z2329⟩,Z3183⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R (R (R Z4939 u20 20) u26 26) u90 90),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R (R (R Z5613 u26 26) u32 32) u56 56) u90 90),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2552 113),Z7770,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3434⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z5039,(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1962,Z5699,Z1962,Z1962⟩,Z2768,Z3795⟩,⟨⟨(R Z1143 u88 88),Z5306,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2203,(R (R Z5783 u32 32) u56 56),Z2203,Z2203⟩,Z2989,Z4248⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4588 u32 32),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u32 32),(R Z5486 u22 22),(R (R (R Z1542 u14 14) u26 26) u32 32),(R (R (R Z1542 u14 14) u26 26) u32 32)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6740,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3246⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4981 u26 26) u32 32) u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1774,(R (R Z5630 u26 26) u90 90),Z1774,Z1774⟩,(R u113 Z2614 113),Z3557⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z5195 u20 20) u26 26) u90 90),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z2018,Z5719,Z2018,Z2018⟩,Z2787,Z3873⟩,⟨⟨Z1254,(R (R (R Z5346 u20 20) u26 26) u90 90),Z1254,Z1254⟩,⟨(R u107 Z2228 107),Z5808,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3031 107),(R Z4365 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4452 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1403,(R (R (R Z5431 u22 22) u26 26) u90 90),Z1403,Z1403⟩,⟨(R u107 Z2271 107),Z5842,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3101⟩,⟨⟨(R u23 (R u8 Z308 8) 23),Z4666,(R u23 (R u8 Z308 8) 23),(R u23 (R u8 Z308 8) 23)⟩,⟨(R u23 Z1590 23),(R Z5507 u22 22),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u49 Z2491 49),Z6870,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3304⟩,⟨⟨(R u45 Z633 45),(R Z5002 u32 32),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1843,(R (R Z5650 u26 26) u90 90),Z1843,Z1843⟩,Z2672,Z3670⟩,⟨⟨Z1019,(R (R (R Z5237 u26 26) u32 32) u90 90),Z1019,Z1019⟩,⟨(R u8 Z2067 8),(R Z5743 u56 56),(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2874,Z4076⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4480,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1456,(R Z5448 u22 22),Z1456,Z1456⟩,⟨(R u109 Z2315 109),Z5866,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z4922 u22 22),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R Z1624 u87 87),(R (R Z5601 u26 26) u90 90),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u113 Z2521 113),Z7152,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3326⟩,⟨⟨(R u78 Z722 78),(R Z5020 u32 32),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1890,(R Z5676 u56 56),Z1890,Z1890⟩,(R u113 Z2719 113),Z3759⟩,⟨⟨(R Z1090 u87 87),Z5265,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5764 u32 32) u56 56),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2947,Z4205⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4552,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1504,(R Z5474 u22 22),Z1504,Z1504⟩,⟨(R u45 Z2334 45),(R Z6670 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3206⟩,⟨⟨(R u78 Z496 78),(R Z4955 u22 22),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5617 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),Z7821,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3462⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z5044,(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1985,Z5705,Z1985,Z1985⟩,Z2773,Z3811⟩,⟨⟨(R u24 (R u23 Z1150 23) 24),Z5310,(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R u43 Z2210 43),(R Z5788 u32 32),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z2996 u90 90),(R Z4296 u20 20)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4600,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1549,(R Z5491 u22 22),Z1549,Z1549⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6747 u64 64),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3258⟩,⟨⟨Z565,(R (R Z4985 u26 26) u90 90),Z565,Z565⟩,⟨Z1781,(R (R (R Z5634 u26 26) u56 56) u90 90),Z1781,Z1781⟩,Z2628,Z3578⟩,⟨⟨(R Z930 u90 90),(R Z5206 u20 20),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z2025,Z5724,Z2025,Z2025⟩,(R u23 Z2807 23),Z3880⟩,⟨⟨Z1293,(R (R (R Z5350 u20 20) u26 26) u90 90),Z1293,Z1293⟩,⟨(R u107 Z2233 107),(R Z5813 u56 56),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3041 107),(R (R Z4424 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4431 u26 26) u32 32) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1306,(R Z5364 u20 20),Z1306,Z1306⟩,⟨(R u43 Z2244 43),Z5822,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3061⟩,⟨⟨(R u8 Z251 8),Z4614,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1560,(R Z5496 u22 22),Z1560,Z1560⟩,⟨Z2435,Z6812,Z2435,Z2435⟩,Z3291⟩,⟨⟨(R Z587 u16 16),(R (R Z4990 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u43 Z1802 43),(R (R (R Z5639 u26 26) u56 56) u90 90),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R (R Z2654 u20 20) u56 56),Z3599⟩,⟨⟨Z936,(R Z5213 u22 22),Z936,Z936⟩,⟨Z2048,Z5730,Z2048,Z2048⟩,Z2821,Z3885⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4461 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1411,(R (R (R Z5436 u22 22) u26 26) u90 90),Z1411,Z1411⟩,⟨(R u107 Z2277 107),Z5851,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3108 45)⟩,⟨⟨Z344,Z4686,Z344,Z344⟩,⟨Z1602,(R (R Z5590 u26 26) u90 90),Z1602,Z1602⟩,⟨(R u113 Z2506 113),Z6891,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3311⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5007,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1862,Z5657,Z1862,Z1862⟩,Z2678,Z3683⟩,⟨⟨(R Z1037 u88 88),(R (R Z5242 u26 26) u90 90),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2083,(R Z5748 u56 56),Z2083,Z2083⟩,(R Z2892 u88 88),Z4094⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4516 u32 32),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1463 u90 90),(R Z5453 u22 22),(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u109 Z2322 109),Z5872,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3158⟩,⟨⟨(R u65 Z440 65),Z4928,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1658,(R (R Z5606 u26 26) u90 90),Z1658,Z1658⟩,⟨(R u49 Z2527 49),(R Z7622 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3395⟩,⟨⟨(R Z748 u16 16),Z5028,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 Z1924 109),Z5687,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2734,Z3764⟩,⟨⟨Z1127,Z5283,Z1127,Z1127⟩,⟨Z2175,(R Z5771 u32 32),Z2175,Z2175⟩,Z2963,(R Z4216 u32 32)⟩⟩,⟨⟨⟨Z187,(R Z4572 u32 32),Z187,Z187⟩,⟨Z1514,(R Z5479 u22 22),Z1514,Z1514⟩,⟨(R u109 Z2358 109),Z6713,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3211⟩,⟨⟨(R u43 Z519 43),(R Z4961 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1754,(R (R Z5622 u26 26) u90 90),Z1754,Z1754⟩,(R u49 Z2578 49),Z3488⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5049,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1992,(R Z5710 u32 32),Z1992,Z1992⟩,Z2778,Z3858⟩,⟨⟨(R u24 (R u23 Z1155 23) 24),(R (R Z5325 u20 20) u22 22),(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u43 Z2217 43),Z5799,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u43 Z3005 43),(R Z4340 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4440 u26 26) u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1383,(R (R (R Z5378 u20 20) u32 32) u56 56),Z1383,Z1383⟩,⟨(R u43 Z2248 43),(R Z5833 u56 56),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3076⟩,⟨⟨(R u78 Z290 78),Z4628,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u23 Z1583 23),(R Z5500 u22 22),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6850,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3295⟩,⟨⟨Z599,Z4995,Z599,Z599⟩,⟨(R u107 Z1819 107),(R (R (R Z5643 u26 26) u56 56) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2663,Z3620⟩,⟨⟨Z982,(R Z5217 u22 22),Z982,Z982⟩,⟨(R u8 Z2053 8),Z5735,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R Z2835 u87 87),(R Z4060 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4465 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1435 u20 20) u26 26) u32 32),(R (R (R Z5440 u22 22) u26 26) u90 90),(R (R (R Z1435 u20 20) u26 26) u32 32),(R (R (R Z1435 u20 20) u26 26) u32 32)⟩,⟨(R u45 Z2301 45),(R Z5857 u56 56),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4704,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1611,(R (R (R Z5594 u26 26) u56 56) u90 90),Z1611,Z1611⟩,⟨(R u113 Z2511 113),(R Z7036 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3315⟩,⟨⟨(R u109 Z664 109),Z5011,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1878,Z5662,Z1878,Z1878⟩,(R u49 Z2688 49),Z3716⟩,⟨⟨Z1042,(R (R Z5246 u26 26) u90 90),Z1042,Z1042⟩,⟨Z2092,(R Z5754 u32 32),Z2092,Z2092⟩,(R u113 Z2921 113),Z4116⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4532,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1468,(R Z5458 u22 22),Z1468,Z1468⟩,⟨(R u109 Z2326 109),Z6148,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3180 u64 64)⟩,⟨⟨Z463,Z4934,Z463,Z463⟩,⟨(R u80 Z1670 80),(R (R (R Z5610 u26 26) u32 32) u90 90),(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u113 Z2549 113),Z7746,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3418⟩,⟨⟨(R u80 Z758 80),Z5034,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1943,(R Z5694 u56 56),Z1943,Z1943⟩,Z2762,Z3774⟩,⟨⟨Z1139,Z5301,Z1139,Z1139⟩,⟨Z2197,(R Z5776 u32 32),Z2197,Z2197⟩,Z2983,Z4236⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z4582 u32 32),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1519,(R Z5483 u22 22),Z1519,Z1519⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6734,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u107 Z545 107),(R Z4965 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1770,(R (R Z5627 u26 26) u90 90),Z1770,Z1770⟩,(R u113 Z2604 113),Z3517⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5054,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1996,(R Z5715 u32 32),Z1996,Z1996⟩,Z2782,Z3864⟩,⟨⟨(R u23 Z1161 23),(R (R (R Z5343 u20 20) u26 26) u90 90),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u43 Z2223 43),Z5805,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 Z3016 43),(R Z4352 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4449 u26 26) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1389,(R (R Z5412 u20 20) u56 56),Z1389,Z1389⟩,⟨(R u43 Z2252 43),(R Z5839 u56 56),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3094⟩,⟨⟨Z300,Z4644,Z300,Z300⟩,⟨(R u23 Z1587 23),(R (R Z5504 u22 22) u56 56),(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u80 Z2481 80),Z6863,(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3301⟩,⟨⟨Z615,Z4999,Z615,Z615⟩,⟨Z1833,(R (R (R Z5647 u26 26) u56 56) u90 90),Z1833,Z1833⟩,Z2668,Z3651⟩,⟨⟨(R Z988 u87 87),(R Z5221 u22 22),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2060,Z5740,Z2060,Z2060⟩,Z2868,(R (R Z4070 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4470,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1447,(R Z5445 u22 22),Z1447,Z1447⟩,⟨(R u45 Z2310 45),Z5862,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4720 u56 56),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1621,(R (R (R Z5598 u26 26) u32 32) u90 90),Z1621,Z1621⟩,⟨(R u113 Z2516 113),Z7131,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3320⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5017 u32 32) u56 56),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1887,(R Z5669 u32 32),Z1887,Z1887⟩,(R u113 Z2713 113),Z3741⟩,⟨⟨Z1076,Z5255,Z1076,Z1076⟩,⟨(R Z2101 u72 72),(R Z5759 u32 32),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u113 Z2937 113),(R Z4195 u22 22)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4544,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1494,(R Z5462 u22 22),Z1494,Z1494⟩,⟨(R u45 Z2330 45),Z6632,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4950 u20 20),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z5614 u26 26) u32 32) u90 90),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2553 113),(R Z7775 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3437⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z5040,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨Z1964,Z5700,Z1964,Z1964⟩,Z2769,Z3797⟩,⟨⟨(R Z1145 u88 88),(R Z5307 u56 56),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2204,(R (R Z5785 u32 32) u56 56),Z2204,Z2204⟩,Z2993,Z4252⟩⟩,⟨⟨⟨Z218,Z4592,Z218,Z218⟩,⟨(R (R (R (R Z1545 u14 14) u22 22) u26 26) u32 32),(R Z5487 u22 22),(R (R (R (R Z1545 u14 14) u22 22) u26 26) u32 32),(R (R (R (R Z1545 u14 14) u22 22) u26 26) u32 32)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6741,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3250⟩,⟨⟨(R u107 Z557 107),(R (R Z4982 u26 26) u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1775,(R (R Z5631 u26 26) u90 90),Z1775,Z1775⟩,(R u113 Z2616 113),Z3560⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R Z5196 u20 20),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z2020,(R Z5721 u56 56),Z2020,Z2020⟩,Z2801,Z3874⟩,⟨⟨(R Z1275 u26 26),(R (R (R Z5347 u20 20) u26 26) u90 90),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2229 107),Z5809,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3033 107),(R (R Z4421 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z4454 u26 26) u56 56) u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1407,(R (R (R Z5432 u22 22) u26 26) u90 90),Z1407,Z1407⟩,⟨(R u107 Z2272 107),Z5844,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3102⟩,⟨⟨(R u8 Z309 8),Z4668,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1591,(R Z5508 u22 22),Z1591,Z1591⟩,⟨(R u49 Z2492 49),Z6871,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3305⟩,⟨⟨(R u45 Z634 45),Z5003,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1847,(R (R Z5651 u26 26) u90 90),Z1847,Z1847⟩,Z2673,Z3672⟩,⟨⟨Z1029,(R (R Z5238 u26 26) u90 90),Z1029,Z1029⟩,⟨Z2076,Z5744,Z2076,Z2076⟩,(R Z2888 u88 88),Z4078⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4484,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1457,(R Z5449 u22 22),Z1457,Z1457⟩,⟨(R u109 Z2316 109),Z5867,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4924 u26 26) u90 90),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1652,(R (R Z5602 u26 26) u90 90),Z1652,Z1652⟩,⟨Z2522,Z7160,Z2522,Z2522⟩,Z3327⟩,⟨⟨Z724,Z5022,Z724,Z724⟩,⟨(R u45 Z1892 45),Z5682,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2720 113),Z3760⟩,⟨⟨(R Z1091 u87 87),(R Z5270 u32 32),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5766 u32 32),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2952,Z4206⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4556 u32 32),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1505,(R Z5475 u22 22),Z1505,Z1505⟩,⟨(R u45 Z2335 45),(R Z6672 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3207⟩,⟨⟨(R u78 Z498 78),(R Z4957 u22 22),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1731,(R (R Z5618 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R Z7822 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3463⟩,⟨⟨(R u80 (R u78 Z816 78) 80),Z5045,(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1988,Z5706,Z1988,Z1988⟩,Z2774,Z3830⟩,⟨⟨(R u24 (R u23 Z1151 23) 24),Z5311,(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u43 Z2212 43),(R Z5792 u56 56),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2997 u90 90),(R (R (R Z4318 u22 22) u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4604,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u78 Z1553 78),(R Z5492 u22 22),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6758,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3260⟩,⟨⟨Z568,(R (R Z4986 u26 26) u90 90),Z568,Z568⟩,⟨Z1782,(R (R Z5635 u26 26) u90 90),Z1782,Z1782⟩,(R Z2649 u56 56),Z3581⟩,⟨⟨(R Z931 u90 90),(R Z5207 u20 20),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z2038,Z5725,Z2038,Z2038⟩,Z2815,Z3881⟩,⟨⟨(R Z1301 u90 90),(R (R (R Z5351 u20 20) u26 26) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2238 107),Z5814,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3042 107),(R (R Z4426 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4432 u26 26) u32 32) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1360,(R (R Z5369 u20 20) u56 56),Z1360,Z1360⟩,⟨(R u43 Z2245 43),(R Z5828 u56 56),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3067⟩,⟨⟨(R u78 Z281 78),Z4616,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u78 Z1561 78),(R Z5497 u22 22),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R Z2456 u64 64),Z6815,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3292⟩,⟨⟨(R Z588 u16 16),Z4991,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1807,(R (R Z5640 u26 26) u90 90),Z1807,Z1807⟩,Z2659,Z3601⟩,⟨⟨(R Z960 u20 20),(R Z5214 u22 22),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2049,Z5731,Z2049,Z2049⟩,Z2827,Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4462 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1412,(R (R (R Z5437 u22 22) u26 26) u90 90),Z1412,Z1412⟩,⟨(R u107 Z2278 107),Z5852,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4688,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1605,(R (R Z5591 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u113 Z2507 113),Z6895,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3312⟩,⟨⟨(R u109 Z657 109),(R Z5008 u56 56),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1863,(R Z5659 u56 56),Z1863,Z1863⟩,Z2681,Z3684⟩,⟨⟨(R Z1038 u88 88),(R (R (R Z5243 u26 26) u56 56) u90 90),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2086,Z5750,Z2086,Z2086⟩,Z2893,Z4096⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4520,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1465 u90 90),(R Z5455 u22 22),(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u109 Z2323 109),Z6006,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3165⟩,⟨⟨(R u65 Z446 65),Z4930,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u80 Z1661 80),(R (R Z5607 u26 26) u90 90),(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u49 Z2528 49),(R Z7722 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3399⟩,⟨⟨(R Z749 u16 16),Z5031,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u109 Z1925 109),(R Z5689 u56 56),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2742,Z3765⟩,⟨⟨Z1128,(R Z5288 u56 56),Z1128,Z1128⟩,⟨Z2176,(R Z5772 u32 32),Z2176,Z2176⟩,Z2973,Z4220⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4576 u32 32) u56 56),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1515,(R Z5480 u22 22),Z1515,Z1515⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6725,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u43 Z522 43),(R (R Z4962 u22 22) u56 56),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1756,(R (R Z5623 u26 26) u90 90),Z1756,Z1756⟩,(R u49 Z2579 49),Z3489⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5050,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1993,(R Z5711 u32 32),Z1993,Z1993⟩,Z2779,Z3860⟩,⟨⟨(R u24 (R u23 Z1156 23) 24),(R (R (R Z5340 u20 20) u26 26) u90 90),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u43 Z2218 43),Z5800,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u43 Z3007 43),(R Z4346 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4444 u26 26) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1384,(R (R Z5393 u20 20) u56 56),Z1384,Z1384⟩,⟨(R u43 Z2249 43),Z5835,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u78 Z291 78),Z4632,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1584,(R Z5501 u22 22),Z1584,Z1584⟩,⟨(R (R Z2460 u16 16) u64 64),Z6857,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3297⟩,⟨⟨(R u80 Z602 80),Z4996,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u107 Z1827 107),(R (R Z5644 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2665,Z3633⟩,⟨⟨(R Z983 u87 87),(R (R Z5218 u22 22) u56 56),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2054,Z5736,Z2054,Z2054⟩,(R Z2836 u87 87),(R Z4062 u22 22)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4466 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1444,(R (R (R Z5441 u22 22) u26 26) u90 90),Z1444,Z1444⟩,⟨(R u45 Z2306 45),(R Z5858 u56 56),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4708,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1614,(R (R Z5595 u26 26) u90 90),Z1614,Z1614⟩,⟨(R u113 Z2512 113),Z7089,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3316⟩,⟨⟨(R u80 (R u78 Z699 78) 80),(R Z5012 u32 32),(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨Z1884,(R Z5665 u32 32),Z1884,Z1884⟩,(R u49 Z2693 49),Z3719⟩,⟨⟨(R u23 Z1056 23),Z5247,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R Z2097 u72 72),(R Z5755 u32 32),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u113 Z2924 113),Z4118⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4538 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1469,(R Z5459 u22 22),Z1469,Z1469⟩,⟨(R u109 Z2327 109),(R Z6168 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3181 u64 64)⟩,⟨⟨Z474,Z4935,Z474,Z474⟩,⟨(R Z1673 u88 88),(R (R (R Z5611 u26 26) u32 32) u90 90),(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u113 Z2550 113),(R Z7758 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3432⟩,⟨⟨Z767,Z5035,Z767,Z767⟩,⟨Z1949,Z5696,Z1949,Z1949⟩,Z2763,Z3793⟩,⟨⟨Z1140,Z5304,Z1140,Z1140⟩,⟨Z2201,(R Z5777 u32 32),Z2201,Z2201⟩,Z2984,(R Z4240 u56 56)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z4584 u32 32),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u32 32),(R (R Z5484 u22 22) u56 56),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u32 32),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u32 32)⟩,⟨(R u109 Z2363 109),Z6737,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3237⟩,⟨⟨(R u107 Z548 107),(R (R Z4979 u26 26) u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1771,(R (R (R Z5628 u26 26) u56 56) u90 90),Z1771,Z1771⟩,(R u113 Z2605 113),Z3521⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5055,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2008,(R Z5716 u32 32),Z2008,Z2008⟩,Z2783,Z3866⟩,⟨⟨(R u23 Z1164 23),(R (R (R Z5344 u20 20) u26 26) u90 90),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2224 43),Z5806,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3018 43),(R (R Z4354 u22 22) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4450 u26 26) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1397,(R (R Z5414 u20 20) u56 56),Z1397,Z1397⟩,⟨(R u107 Z2269 107),Z5840,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3099⟩,⟨⟨(R u8 Z302 8),Z4646,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1588,(R (R Z5505 u22 22) u56 56),Z1588,Z1588⟩,⟨Z2482,(R Z6868 u64 64),Z2482,Z2482⟩,Z3302⟩,⟨⟨Z618,Z5000,Z618,Z618⟩,⟨Z1837,(R (R (R Z5648 u26 26) u56 56) u90 90),Z1837,Z1837⟩,Z2669,Z3652⟩,⟨⟨Z1017,(R (R Z5235 u26 26) u90 90),Z1017,Z1017⟩,⟨(R u8 Z2062 8),Z5741,(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2871,(R (R Z4072 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4474 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1448,(R Z5446 u22 22),Z1448,Z1448⟩,⟨(R u45 Z2311 45),(R Z5863 u56 56),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u8 Z360 8),Z4722,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1622 u87 87),(R (R Z5599 u26 26) u90 90),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u113 Z2518 113),(R Z7136 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3322⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z5018 u32 32),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1888,(R Z5670 u32 32),Z1888,Z1888⟩,(R u113 Z2714 113),Z3756⟩,⟨⟨Z1077,Z5256,Z1077,Z1077⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5760 u32 32),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2942,(R (R Z4202 u26 26) u90 90)⟩⟩,⟨⟨⟨Z139,Z4546,Z139,Z139⟩,⟨Z1497,(R Z5463 u22 22),Z1497,Z1497⟩,⟨(R u45 Z2331 45),Z6654,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3197⟩,⟨⟨(R u78 Z486 78),(R (R (R Z4953 u22 22) u26 26) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5615 u26 26) u32 32) u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R Z7786 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3439⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z5041,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨Z1965,Z5701,Z1965,Z1965⟩,Z2771,Z3799⟩,⟨⟨(R Z1147 u88 88),(R Z5308 u56 56),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2205,(R Z5786 u32 32),Z2205,Z2205⟩,(R Z2994 u90 90),(R Z4268 u20 20)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4596,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1547,(R Z5488 u22 22),Z1547,Z1547⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6742,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3252⟩,⟨⟨(R u107 Z558 107),(R (R Z4983 u26 26) u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1778,(R (R Z5632 u26 26) u90 90),Z1778,Z1778⟩,(R u113 Z2617 113),Z3572⟩,⟨⟨Z921,(R Z5197 u20 20),Z921,Z921⟩,⟨Z2021,Z5722,Z2021,Z2021⟩,(R u23 Z2802 23),Z3875⟩,⟨⟨(R Z1276 u26 26),(R (R (R (R Z5348 u20 20) u26 26) u56 56) u90 90),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2230 107),(R Z5811 u56 56),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3035 107),(R (R Z4422 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z4456 u26 26) u56 56) u90 90),Z35,Z35⟩,⟨Z1408,(R (R (R (R Z5433 u22 22) u26 26) u32 32) u90 90),Z1408,Z1408⟩,⟨(R u107 Z2273 107),(R Z5847 u56 56),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3103⟩,⟨⟨(R u23 (R u8 Z310 8) 23),(R Z4680 u56 56),(R u23 (R u8 Z310 8) 23),(R u23 (R u8 Z310 8) 23)⟩,⟨(R u23 Z1592 23),(R (R Z5587 u26 26) u90 90),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u49 Z2495 49),Z6872,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3307⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5004,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1849,(R (R Z5652 u26 26) u90 90),Z1849,Z1849⟩,Z2674,Z3679⟩,⟨⟨Z1030,(R (R Z5239 u26 26) u90 90),Z1030,Z1030⟩,⟨Z2077,Z5745,Z2077,Z2077⟩,(R Z2889 u88 88),(R Z4084 u32 32)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4490,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1458,(R (R Z5450 u22 22) u56 56),Z1458,Z1458⟩,⟨(R u109 Z2317 109),Z5868,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4925,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R u80 Z1654 80),(R (R Z5603 u26 26) u90 90),(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨(R u49 Z2523 49),Z7161,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3328⟩,⟨⟨Z736,Z5023,Z736,Z736⟩,⟨(R u45 Z1899 45),(R Z5683 u56 56),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u113 Z2725 113),Z3761⟩,⟨⟨Z1093,(R (R Z5273 u32 32) u56 56),Z1093,Z1093⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5767 u32 32),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2957,Z4207⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4560 u32 32),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1506,(R Z5476 u22 22),Z1506,Z1506⟩,⟨(R u45 Z2337 45),(R Z6700 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3208⟩,⟨⟨(R u78 Z503 78),(R Z4958 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1742,(R (R Z5619 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u113 Z2558 113),(R Z7841 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3464⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z5046,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1989,Z5707,Z1989,Z1989⟩,Z2775,Z3835⟩,⟨⟨(R u24 (R u23 Z1152 23) 24),(R (R (R (R Z5314 u20 20) u22 22) u26 26) u90 90),(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u43 Z2213 43),Z5794,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2998 u90 90),(R Z4324 u22 22)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4606 u56 56),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1554,(R Z5493 u22 22),Z1554,Z1554⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6787,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3261⟩,⟨⟨Z573,(R (R (R Z4987 u26 26) u56 56) u90 90),Z573,Z573⟩,⟨Z1784,(R (R Z5636 u26 26) u90 90),Z1784,Z1784⟩,(R (R Z2650 u20 20) u56 56),Z3582⟩,⟨⟨Z932,(R (R (R Z5209 u22 22) u26 26) u90 90),Z932,Z932⟩,⟨Z2043,Z5727,Z2043,Z2043⟩,Z2816,Z3882⟩,⟨⟨(R Z1302 u90 90),(R Z5352 u20 20),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2240 107),Z5815,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3044 107),(R (R Z4428 u26 26) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23230 ok23230)
