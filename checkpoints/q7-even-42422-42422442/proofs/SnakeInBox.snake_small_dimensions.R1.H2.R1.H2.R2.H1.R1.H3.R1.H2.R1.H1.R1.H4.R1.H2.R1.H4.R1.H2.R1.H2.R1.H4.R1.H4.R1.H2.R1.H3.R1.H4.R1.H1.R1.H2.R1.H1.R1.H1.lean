import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s38294 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1148555360443678942) (lf 8707746011679214305340) (lf 57349)) (node (lf 128104447385737) (lf 1572928) (lf 128104447385737) (lf 128104447385737)) (node (lf 140750441906360) (lf 8855446057362144362542) (lf 140750441906360) (lf 140750441906360)) (node (lf 1925349) (lf 8560054940210190172174) (lf 1925349) (lf 1925349))) (node (node (lf 900812294652502150) (lf 3309863) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 34637904994319) (lf 7084333434206809341976) (lf 34637904994319) (lf 34637904994319)) (node (lf 1663051) (lf 8855446071655795523656) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 8707610890496253411364) (lf 1925227) (lf 1925227))) (node (node (lf 1677910023) (lf 3359063) (lf 1677910023) (lf 1677910023)) (node (lf 133603213631667) (lf 109961766567966) (lf 133603213631667) (lf 133603213631667)) (node (lf 12396716473473078755400) (lf 950357389721616432) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1974385) (lf 8560081975002093977638) (lf 1974385) (lf 1974385))) (node (node (lf 1315106069726691365) (lf 3506559) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 846779546229620890) (lf 9371810772940340330536) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101272277) (lf 6272640657369000624136) (lf 15101272277) (lf 15101272277)) (node (lf 134706416615636) (lf 9445795908718429044778) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 4630585349) (lf 8657969249) (lf 9003083068043453907004) (lf 4630585349)) (node (lf 10994736881380318601226) (lf 112162668904506) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 954875284611965060) (lf 116561118134336) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15906709733) (lf 9002857862773317533710) (lf 15906709733) (lf 15906709733))) (node (node (lf 1417355) (lf 3227955) (lf 1417355) (lf 1417355)) (node (lf 97318524477583) (lf 7822257240352062128152) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 1004417075240370184) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742765) (lf 7674638258362913259556) (lf 7315742765) (lf 7315742765))) (node (node (lf 1677893641) (lf 3162467) (lf 1677893641) (lf 1677893641)) (node (lf 65425170161703) (lf 8855274911780210950174) (lf 65425170161703) (lf 65425170161703)) (node (lf 1728595) (lf 1098994319904112696) (lf 1728595) (lf 1728595)) (node (lf 62129722499121) (lf 8781587019075087368230) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10847144912193109417990) (lf 92369580261406) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 35738356244527) (lf 95669054717996) (lf 35738356244527) (lf 35738356244527)) (node (lf 1827019) (lf 7674638242969750470664) (lf 1827019) (lf 1827019)) (node (lf 8658002025) (lf 1062946276330946608) (lf 8658002025) (lf 8658002025)))) (node (node (node (lf 1543577607) (lf 3293443) (lf 8707908152260916215888) (lf 1543577607)) (node (lf 59927477723179) (lf 113263388508236) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259987013) (lf 139653010145376) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 8707601874500905631764) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911367) (lf 3277119) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416605737) (lf 8265096191712208519192) (lf 35737416605737) (lf 35737416605737)) (node (lf 8707854109071898132676) (lf 846766896274964516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 7674692301558441803812) (lf 1957999) (lf 1957999))) (node (node (lf 972878684850651272) (lf 3244399) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362543159) (lf 9371900839435329765406) (lf 4362543159) (lf 4362543159)) (node (lf 9003002018649834406084) (lf 1153044112770859068) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419347177) (lf 6936804527508742930474) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 57727112241189) (lf 100066832859176) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216672799) (lf 7600878308063751618604) (lf 69823216672799) (lf 69823216672799)) (node (lf 761933) (lf 9445579717244617195528) (lf 761933) (lf 761933)) (node (lf 8523833459) (lf 8560226096787239862322) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1122313) (lf 3293461) (lf 1122313) (lf 1122313)) (node (lf 130304007577765) (lf 7600770210677578252312) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912455614601) (lf 8265060181606887161914) (lf 114912455614601) (lf 114912455614601)) (node (lf 7584161833) (lf 7231970434992514236436) (lf 7584161833) (lf 7584161833))) (node (node (lf 7748434236364146507923) (lf 3375437) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106114751766697) (lf 7600833264370896437278) (lf 106114751766697) (lf 106114751766697)) (node (lf 8781650092566125297806) (lf 950356289807319082) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058063) (lf 9445669804630327558180) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 120958896783508) (lf 3473785) (lf 120958896783508) (lf 120958896783508)) (node (lf 105565532782744) (lf 113260972589096) (lf 105565532782744) (lf 105565532782744)) (node (lf 1728663) (lf 8781289765007005958152) (lf 1728663) (lf 1728663)) (node (lf 1990771) (lf 936842186350641194) (lf 1990771) (lf 1990771))) (node (node (lf 57728185999369) (lf 112161729380396) (lf 57728185999369) (lf 57728185999369)) (node (lf 8657575999) (lf 6863008546213539004462) (lf 8657575999) (lf 8657575999)) (node (lf 8657838161) (lf 9003074032256896827400) (lf 8657838161) (lf 8657838161)) (node (lf 14020102023849557327932) (lf 8560226100085774745656) (lf 14020102023849557327932) (lf 14020102023849557327932))))) (node (node (node (node (lf 155655) (lf 8658083937) (lf 8560226102284798001212) (lf 155655)) (node (lf 128105521160329) (lf 1736788) (lf 128105521160329) (lf 128105521160329)) (node (lf 1613893) (lf 112162400469046) (lf 1613893) (lf 1613893)) (node (lf 1990891) (lf 6936804512115580141582) (lf 1990891) (lf 1990891))) (node (node (lf 5033287691) (lf 3244331) (lf 5033287691) (lf 5033287691)) (node (lf 25841409253391) (lf 100065759117336) (lf 25841409253391) (lf 25841409253391)) (node (lf 7181295691) (lf 8855392031758801862734) (lf 7181295691) (lf 7181295691)) (node (lf 7181262891) (lf 6789167521225479897124) (lf 7181262891) (lf 7181262891))) (node (node (lf 10671562903) (lf 3490135) (lf 10671562903) (lf 10671562903)) (node (lf 133053390700723) (lf 123155906297886) (lf 133053390700723) (lf 133053390700723)) (node (lf 123709085573321) (lf 116010288398384) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946225) (lf 846767993571999782) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 125905692598437) (lf 94568200896536) (lf 125905692598437) (lf 125905692598437)) (node (lf 1126002723126591642) (lf 7600977385056530694184) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272217) (lf 8560036922513145774088) (lf 15101272217) (lf 15101272217)) (node (lf 974903) (lf 8707691961886615994416) (lf 974903) (lf 974903)))) (node (node (node (lf 1122437) (lf 141304358904001) (lf 1098986069003108414) (lf 1122437)) (node (lf 129205167055019) (lf 109964048269376) (lf 129205167055019) (lf 129205167055019)) (node (lf 1630279) (lf 123158724870216) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 8707908115977032499214) (lf 16443613413) (lf 16443613413))) (node (node (lf 1679533) (lf 3522871) (lf 1679533) (lf 1679533)) (node (lf 131403384971431) (lf 7527136356769936703512) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432139) (lf 1004392886789505044) (lf 14027432139) (lf 14027432139)) (node (lf 7315497005) (lf 9002803831672416895012) (lf 7315497005) (lf 7315497005))) (node (node (lf 84628054252196339615170568) (lf 3178857) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 101717107957911) (lf 7600923336363444011038) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990867) (lf 1004417078730031164) (lf 1990867) (lf 1990867)) (node (lf 111225898279995991999184976) (lf 9003074048749571244070) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 127005875314855) (lf 100066161770526) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356211743) (lf 8855220876281263800364) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 6936804508817045258248) (lf 2056403) (lf 2056403)) (node (lf 8657903673) (lf 9002893910262034235440) (lf 8657903673) (lf 8657903673)))) (node (node (node (lf 2617434119) (lf 3547567) (lf 9003074071839315427408) (lf 2617434119)) (node (lf 59927477723173) (lf 123159127523406) (lf 59927477723173) (lf 59927477723173)) (node (lf 57729796874309) (lf 8264979114614571089974) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 7674611227969055965204) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206178758790) (lf 3178821) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 11215908654132681343016) (lf 6862945487022662680606) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 100949364644900102929465414) (lf 950373881590972452) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438324303) (lf 9002857874867945439268) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 3408241) (lf 1269899) (lf 1269899)) (node (lf 4362543145) (lf 7084324435803647606824) (lf 4362543145) (lf 4362543145)) (node (lf 778329) (lf 1099008059235991647) (lf 778329) (lf 778329)) (node (lf 141303419347121) (lf 8560118005998136262698) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 31338833174537) (lf 112161460944936) (lf 31338833174537) (lf 31338833174537)) (node (lf 96114251527134608856825886) (lf 7527109346167288709164) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14832804045) (lf 1071931485487349768) (lf 14832804045) (lf 14832804045)) (node (lf 17114816699) (lf 8560136028093227171896) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 79791760605869319544422404) (lf 3440927) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12684992677) (lf 9371657641756916432920) (lf 12684992677) (lf 12684992677)) (node (lf 128107668906181) (lf 9371954898024021098554) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789404873) (lf 8781496937186935144468) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1243006692703223812) (lf 3359055) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 864788446912544936) (lf 6715398556030482104350) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 44535523156041) (lf 950362886877184042) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507191861423) (lf 9445777891021384646692) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 122056462254230) (lf 3219847) (lf 122056462254230) (lf 122056462254230)) (node (lf 33539064487979) (lf 6863008542915004121128) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023575) (lf 8707529810309797806088) (lf 2023575) (lf 2023575)) (node (lf 16846332147) (lf 1153014971685650474) (lf 16846332147) (lf 16846332147))) (node (node (lf 128104447402149) (lf 139649520484396) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362575921) (lf 8264979110216524578862) (lf 4362575921) (lf 4362575921)) (node (lf 1013431976714764496) (lf 6272631653468280750094) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 2089087) (lf 9003074058645175894072) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204357) (lf 8658083905) (lf 9445669817824467091516) (lf 1204357)) (node (lf 8560118005452542083208) (lf 102266795671606) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 11953940565911115702276) (lf 131953610063926) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7852597349) (lf 9002839848374808018958) (lf 7852597349) (lf 7852597349))) (node (node (lf 1269899) (lf 3391789) (lf 1269899) (lf 1269899)) (node (lf 61026049810447) (lf 112160387203096) (lf 61026049810447) (lf 61026049810447)) (node (lf 15772278987) (lf 9372026976508780085344) (lf 15772278987) (lf 15772278987)) (node (lf 15906726059) (lf 8560054952304818077732) (lf 15906726059) (lf 15906726059))) (node (node (lf 12282159251) (lf 3490139) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 7084369466302363254814) (lf 1499191) (lf 1499191)) (node (lf 132505178579145) (lf 1044957720908464176) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084202577) (lf 8707709970787567370278) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 125355601207428) (lf 105563317338136) (lf 125355601207428) (lf 125355601207428)) (node (lf 4362575917) (lf 8855364989270316662824) (lf 4362575917) (lf 4362575917)) (node (lf 680011) (lf 6936741458422261956616) (lf 680011) (lf 680011)) (node (lf 16577880247) (lf 7231970450385677025328) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1220741) (lf 141304291786944) (lf 1099005860212703294) (lf 1220741)) (node (lf 1053944578930204810) (lf 131954281152576) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 13893181639) (lf 139651667968076) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 9445795893325266255886) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961448981879698046982) (lf 3359035) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1071953480082866342) (lf 7600959361861928157208) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 130306155323589) (lf 1062972117538930708) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823949) (lf 828752495550857252) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 101715094446217) (lf 3342697) (lf 101715094446217) (lf 101715094446217)) (node (lf 100617327796375) (lf 7600959365160463040542) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327135043605) (lf 1062965523153518652) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507192107241) (lf 7674638261661448142890) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1035927981531660455) (lf 112160789856286) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 34638576148527) (lf 105564659515436) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056347) (lf 9002839845076273135624) (lf 2056347) (lf 2056347)) (node (lf 13872528069060857626680) (lf 9445777897618454413360) (lf 13872528069060857626680) (lf 13872528069060857626680)))) (node (node (node (lf 11208302727) (lf 3293449) (lf 9003074085033454960744) (lf 11208302727)) (node (lf 11879686315) (lf 131955623329876) (lf 11879686315) (lf 11879686315)) (node (lf 57729259970569) (lf 8265060179407863906358) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 6936768486617095995412) (lf 16040911015) (lf 16040911015))) (node (node (lf 927837191354310790) (lf 3293509) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11216124835161333678120) (lf 7600815249972386922526) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 131405666967755) (lf 1062972118612672548) (lf 131405666967755) (lf 131405666967755)) (node (lf 110621361578709332567834670) (lf 1062939679261179940) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12550660251) (lf 3506545) (lf 12550660251) (lf 12550660251)) (node (lf 106115288719529) (lf 7527055300772736909352) (lf 106115288719529) (lf 106115288719529)) (node (lf 103367511432038938879508502) (lf 1153055659186454644) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132506789224625) (lf 7231970447087142141994) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 26940786647049) (lf 131952670539816) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356260913) (lf 8855355984270085161004) (lf 35738356260913) (lf 35738356260913)) (node (lf 778319) (lf 8707800026287440527368) (lf 778319) (lf 778319)) (node (lf 8658051181) (lf 9445579743632896262200) (lf 8658051181) (lf 8658051181)))) (node (node (node (lf 110511187370119) (lf 3227941) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 7379454317788934766616) (lf 1433647) (lf 1433647)) (node (lf 128107132035209) (lf 8855355995265201438784) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 9445795896623801139220) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 10268876947) (lf 3293521) (lf 10268876947) (lf 10268876947)) (node (lf 1080969475564863656) (lf 7600842271570151194654) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 62127843434569) (lf 950373881993625642) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773452463) (lf 9445804912619148918820) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 4362330137) (lf 3441021) (lf 4362330137) (lf 4362330137)) (node (lf 94905178124558541550600218) (lf 7084387486198430908456) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5973385289) (lf 6789140484234552836104) (lf 5973385289) (lf 5973385289)) (node (lf 2007157) (lf 8707800044979138199594) (lf 2007157) (lf 2007157))) (node (node (lf 101716168335497) (lf 109962840309806) (lf 101716168335497) (lf 101716168335497)) (node (lf 8657575985) (lf 7600923345159537033262) (lf 8657575985) (lf 8657575985)) (node (lf 843877) (lf 8560027918612425900046) (lf 843877) (lf 843877)) (node (lf 115457138711704186634616894) (lf 936852081955291196) (lf 115457138711704186634616894) (lf 115457138711704186634616894))))) (node (node (node (node (lf 80273610948740) (lf 1056833) (lf 9445777904215524180028) (lf 80273610948740)) (node (lf 10994520702001000833034) (lf 131953610063926) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 117111478853765) (lf 123157785346106) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 7674692289463813898254) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3309873) (lf 11476787339) (lf 11476787339)) (node (lf 61027123585039) (lf 131951596797976) (lf 61027123585039) (lf 61027123585039)) (node (lf 44535388921925) (lf 1004399483054063624) (lf 44535388921925) (lf 44535388921925)) (node (lf 16846250155) (lf 9445498667844487168036) (lf 16846250155) (lf 16846250155))) (node (node (lf 6715326495144419672198) (lf 3440993) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 31339772698647) (lf 7527109338470707314718) (lf 31339772698647) (lf 31339772698647)) (node (lf 1080978823360118984) (lf 101160640299064) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722695761) (lf 1071947978161766438) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10846928735012546469894) (lf 116558433779736) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12685107373) (lf 9371900844932887904296) (lf 12685107373) (lf 12685107373)) (node (lf 1810643) (lf 8707628889501600137224) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365750) (lf 8781496952580097933360) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 8707908145663846449220) (lf 13221666949)) (node (lf 33538393350187) (lf 116561655005256) (lf 33538393350187) (lf 33538393350187)) (node (lf 13893165191) (lf 123159530176596) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 6789140490831622602772) (lf 7449944167) (lf 7449944167))) (node (node (lf 81605370723245044522893318) (lf 3244349) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1071952929991475342) (lf 8855355973274968883224) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629957) (lf 1004399484933111844) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855504637150434525356) (lf 8781478931584518651940) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 972861642219094152) (lf 3309933) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1107986675685277846) (lf 9371846796239801221150) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 102762974708232082422267924) (lf 1098994320172548156) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192074449) (lf 9002803834970951778346) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1384489) (lf 139648580960286) (lf 1384489) (lf 1384489)) (node (lf 69823216705583) (lf 139649520484396) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321741) (lf 8560136001704948105224) (lf 6510321741) (lf 6510321741)) (node (lf 2056315) (lf 8707709977384637136946) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13355835527) (lf 3244303) (lf 9445831973799331790956) (lf 13355835527)) (node (lf 12684992683) (lf 86871619387416) (lf 12684992683) (lf 12684992683)) (node (lf 99135754527527676485877768) (lf 9372026953419035902006) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 8707655917696434176020) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3424585) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 9371702681051725103134) (lf 132503030849709) (lf 132503030849709)) (node (lf 131405532717199) (lf 1153044111160246308) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735787) (lf 8560226089090658467876) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1548443) (lf 3375481) (lf 1548443) (lf 1548443)) (node (lf 105565532897448) (lf 100066832859176) (lf 105565532897448) (lf 105565532897448)) (node (lf 2023641) (lf 6936615357632695353352) (lf 2023641) (lf 2023641)) (node (lf 8892402629997261095088) (lf 8781496949281563050026) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 57727112224777) (lf 100067101294636) (lf 57727112224777) (lf 57727112224777)) (node (lf 4362592313) (lf 100067235512366) (lf 4362592313) (lf 4362592313)) (node (lf 1827023) (lf 8707908112678497615880) (lf 1827023) (lf 1827023)) (node (lf 8657936445) (lf 1098979471933292600) (lf 8657936445) (lf 8657936445)))) (node (node (node (lf 110512261243017) (lf 3162407) (lf 110512261243017) (lf 110512261243017)) (node (lf 61026184060971) (lf 94568200896536) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560226109437932765320) (lf 9371954901322555981888) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855486620552901755048) (lf 6789149506826970382372) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14295408773) (lf 3424597) (lf 14295408773) (lf 14295408773)) (node (lf 1378164162030911539) (lf 9371729702649489375262) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 62128917192781) (lf 1071972721200316458) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855513644349823500462) (lf 8560054953404329705510) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1297089473536049176) (lf 3383707) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 103916399583387) (lf 9371783751342576058408) (lf 103916399583387) (lf 103916399583387)) (node (lf 794713) (lf 8560027915313891016712) (lf 794713) (lf 794713)) (node (lf 134706416615636) (lf 9003056036550084984874) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 97318121808009) (lf 131953073193006) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197728433) (lf 8265060175009817395246) (lf 141300197728433) (lf 141300197728433)) (node (lf 942183) (lf 8707610878401625505806) (lf 942183) (lf 942183)) (node (lf 9445881521099734106334) (lf 1098981670956548156) (lf 9445881521099734106334) (lf 9445881521099734106334)))))) (node (node (node (node (node (lf 90117) (lf 2105473) (lf 8781532987974186729532) (lf 90117)) (node (lf 101716705222793) (lf 1638472) (lf 101716705222793) (lf 101716705222793)) (node (lf 140750441906352) (lf 9371954891426951331886) (lf 140750441906352) (lf 140750441906352)) (node (lf 1990885) (lf 8707628892800135020558) (lf 1990885) (lf 1990885))) (node (node (lf 900812294652502148) (lf 3326247) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 61027123601455) (lf 7379481339386699038744) (lf 61027123601455) (lf 61027123601455)) (node (lf 5302231115) (lf 9371954905720602493000) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 8781397866791225835556) (lf 7449976939) (lf 7449976939))) (node (node (lf 3691192343) (lf 3408215) (lf 3691192343) (lf 3691192343)) (node (lf 133602945163411) (lf 112160789856286) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858317001) (lf 1004403883784994864) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946281) (lf 6936804525309719674918) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10773348923201055662084) (lf 3539327) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 1126003273486450858) (lf 7527172394363048755240) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14564368585) (lf 6494001586253917896712) (lf 14564368585) (lf 14564368585)) (node (lf 16443539668) (lf 6936804530807277813808) (lf 16443539668) (lf 16443539668)))) (node (node (node (lf 2483200005) (lf 8657969217) (lf 9445804925813288452156) (lf 2483200005)) (node (lf 102816082665643) (lf 123157785346106) (lf 102816082665643) (lf 102816082665643)) (node (lf 1026932878649892996) (lf 131954281152576) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16443580645) (lf 9445579720543152078862) (lf 16443580645) (lf 16443580645))) (node (node (lf 1679499) (lf 3277107) (lf 1679499) (lf 1679499)) (node (lf 131403519221927) (lf 8264979098121896673304) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249052440094493458500) (lf 1044957718224109576) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7584194637) (lf 8560081973902582349860) (lf 7584194637) (lf 7584194637))) (node (node (lf 3825410069) (lf 3195235) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855638) (lf 9371783745845017919518) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696403) (lf 122608163471420) (lf 696403) (lf 696403)) (node (lf 70926084153425) (lf 8707908129171172032550) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 100617059377319) (lf 94568603549726) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356244511) (lf 6862972516317008347180) (lf 35738356244511) (lf 35738356244511)) (node (lf 2056415) (lf 8560081958509419560968) (lf 2056415) (lf 2056415)) (node (lf 8658001977) (lf 1098975073886781488) (lf 8658001977) (lf 8658001977)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 9003056057440805912656) (lf 2617319431)) (node (lf 33538393350181) (lf 123158993305676) (lf 33538393350181) (lf 33538393350181)) (node (lf 40136939708425) (lf 139654083887216) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798631) (lf 6936723450620822208532) (lf 7986798631) (lf 7986798631))) (node (node (lf 113810124955783) (lf 3350935) (lf 113810124955783) (lf 113810124955783)) (node (lf 62125695672361) (lf 8855392002071987912728) (lf 62125695672361) (lf 62125695672361)) (node (lf 1695823) (lf 1004406082002976804) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 8560136017098110894116) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3959676955) (lf 3285391) (lf 3959676955) (lf 3959676955)) (node (lf 31339772715033) (lf 9372026940224896368670) (lf 31339772715033) (lf 31339772715033)) (node (lf 8117540287063797563540) (lf 1062977069569114216) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856721) (lf 828755794085740586) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31339370061863) (lf 102265856147496) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216607263) (lf 7822239236948668891180) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101305045) (lf 936823494652968968) (lf 15101305045) (lf 15101305045)) (node (lf 8523833403) (lf 846777889176649784) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 40134926082057) (lf 3375385) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685025453) (lf 7822131139562495524888) (lf 12685025453) (lf 12685025453)) (node (lf 128106595147913) (lf 8265096210403906191418) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 7674692292762348781588) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1220629) (lf 3391821) (lf 1220629) (lf 1220629)) (node (lf 132503030833321) (lf 8855211861385427648542) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092566125265038) (lf 1004399485335765034) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192058031) (lf 8707908128071660404772) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302559) (lf 3506553) (lf 1302559) (lf 1302559)) (node (lf 1531963) (lf 116559507521576) (lf 1531963) (lf 1531963)) (node (lf 1826967) (lf 6272559592575707807752) (lf 1826967) (lf 1826967)) (node (lf 7852679219) (lf 1044928579018145834) (lf 7852679219) (lf 7852679219))) (node (node (lf 97318121824421) (lf 113261241024556) (lf 97318121824421) (lf 97318121824421)) (node (lf 35738222010417) (lf 8264961095818015064110) (lf 35738222010417) (lf 35738222010417)) (node (lf 106390194929471084095537232) (lf 9445795890026731372552) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 14020102023849020457020) (lf 8707800052675719594040) (lf 14020102023849020457020) (lf 14020102023849020457020))))) (node (node (node (node (lf 1161938600137375748) (lf 8658083905) (lf 8707800054874742849596) (lf 1161938600137375748)) (node (lf 6789194545579406164104) (lf 1835104) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 46734412161093) (lf 113261912113206) (lf 46734412161093) (lf 46734412161093)) (node (lf 133056612319460) (lf 7231952417295469838350) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 2885902347) (lf 3260715) (lf 2885902347) (lf 2885902347)) (node (lf 61026049810471) (lf 102264782405656) (lf 61026049810471) (lf 61026049810471)) (node (lf 12175328513094859710474) (lf 9371900865823608832078) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 16040960235) (lf 6936741473815424745508) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 3359067) (lf 10268893319) (lf 10268893319)) (node (lf 133053122240658) (lf 131951999451166) (lf 133053122240658) (lf 133053122240658)) (node (lf 132505178595529) (lf 122607358165040) (lf 132505178595529) (lf 132505178595529)) (node (lf 70926084202601) (lf 7231970444888118886438) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 94569275629700) (lf 95667712540696) (lf 94569275629700) (lf 94569275629700)) (node (lf 1548349) (lf 8265060171711282511912) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 8707610875103090622472) (lf 14564270233) (lf 14564270233)) (node (lf 7986896951) (lf 9002839867066505691184) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 10000343173) (lf 141304358772929) (lf 1062963868517138494) (lf 10000343173)) (node (lf 837765199746654346) (lf 112163071557696) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5302198343) (lf 131954818023496) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 9003056021156922195982) (lf 15906676933) (lf 15906676933))) (node (node (lf 112161729888388) (lf 3178809) (lf 112161729888388) (lf 112161729888388)) (node (lf 131403384971407) (lf 8265006119719660945432) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871749) (lf 950352989795991572) (lf 130305886871749) (lf 130305886871749)) (node (lf 110016382146554406048989228) (lf 9445525689442251440164) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 84122774184073) (lf 3211625) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802102669491) (lf 7822284265248361283614) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728659) (lf 1044951124644003900) (lf 1728659) (lf 1728659)) (node (lf 111225898279995991998988336) (lf 9445831935316424818726) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 100617059360903) (lf 102265185058846) (lf 100617059360903) (lf 100617059360903)) (node (lf 69823350956087) (lf 9371729710346070769708) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 7674674271766769500168) (lf 1728667) (lf 1728667)) (node (lf 8657772601) (lf 9002947953457562779696) (lf 8657772601) (lf 8657772601)))) (node (node (node (lf 4765048839) (lf 3178761) (lf 9445795929609149972560) (lf 4765048839)) (node (lf 11068532865974057410602) (lf 131955220676686) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 44535120437257) (lf 9371783759039157452854) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 8560054943508725055508) (lf 15638257863) (lf 15638257863))) (node (node (lf 927828394254614662) (lf 3195205) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 91882494649641645491191848) (lf 7084306415907579953182) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 100948774286038799349235726) (lf 1004417077119418404) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 61029808201775) (lf 9445579732637779984420) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1532059) (lf 3441009) (lf 1532059) (lf 1532059)) (node (lf 4362543129) (lf 95668786282536) (lf 4362543129) (lf 4362543129)) (node (lf 974937) (lf 1153051261139943532) (lf 974937) (lf 974937)) (node (lf 132507057660081) (lf 8707691958588081111082) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 57728185999399) (lf 113260972589096) (lf 57728185999399) (lf 57728185999399)) (node (lf 96114251527134608588390430) (lf 8855274919476792344620) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1810645) (lf 7674728314962298044424) (lf 1810645) (lf 1810645)) (node (lf 16846315707) (lf 8707709980683172020280) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 9740205152083657170950) (lf 3178785) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15906218149) (lf 92369177608216) (lf 15906218149) (lf 15906218149)) (node (lf 128106595131529) (lf 9372026955618059157562) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 9445579723841686962196) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10182981044251920580612) (lf 3440975) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1080961229026328744) (lf 6862972508620426952734) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53331750412365) (lf 1004406082405629994) (lf 53331750412365) (lf 53331750412365)) (node (lf 140203773485263) (lf 8781713118765142343716) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 122056462254222) (lf 3375485) (lf 122056462254222) (lf 122056462254222)) (node (lf 33539064487963) (lf 7379517376979811090472) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002143725928598) (lf 6125057697579801018376) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16443662515) (lf 7674728333653995716650) (lf 16443662515) (lf 16443662515))) (node (node (lf 101716705222823) (lf 1425454) (lf 101716705222823) (lf 101716705222823)) (node (lf 4362543153) (lf 9371783754641110941742) (lf 4362543153) (lf 4362543153)) (node (lf 1153045214564942040) (lf 6789140487533087719438) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70927023726655) (lf 9445795916415010439224) (lf 70927023726655) (lf 70927023726655))))) (node (node (node (node (lf 1138823) (lf 70927023743073) (lf 8707908141265799938108) (lf 1138823)) (node (lf 8560118009301034123400) (lf 112162400469046) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117111747322053) (lf 139650191573046) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 9445561706144642564110) (lf 7047258181) (lf 7047258181))) (node (node (lf 1400971) (lf 3178801) (lf 1400971) (lf 1400971)) (node (lf 34637770711055) (lf 113259898847256) (lf 34637770711055) (lf 34637770711055)) (node (lf 13893197963) (lf 116009886015530) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 8707628904894762926116) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 3318163) (lf 10671546503) (lf 10671546503)) (node (lf 34638441930803) (lf 8264961087021922041886) (lf 34638441930803) (lf 34638441930803)) (node (lf 132506252353741) (lf 1062965522348212272) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084202545) (lf 8781496947082539794470) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 125355869642884) (lf 109961363914776) (lf 125355869642884) (lf 125355869642884)) (node (lf 1423172670715281452) (lf 9371873823335123632168) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1007699) (lf 765686707604766728) (lf 1007699) (lf 1007699)) (node (lf 17114783975) (lf 7674692308155511570480) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1351813) (lf 141304291655872) (lf 1099008059235991614) (lf 1351813)) (node (lf 1053944579064422538) (lf 139650862661696) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 15503794375) (lf 116562057658446) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 9445831922122285285390) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593105863866925062) (lf 3391803) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8781442908838841073806) (lf 7822320290746845429784) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432133) (lf 950352990869733412) (lf 14027432133) (lf 14027432133)) (node (lf 132507057823917) (lf 7674674287159932289060) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 119309428007061) (lf 3178861) (lf 119309428007061) (lf 119309428007061)) (node (lf 135801968418983) (lf 7822320294045380313118) (lf 135801968418983) (lf 135801968418983)) (node (lf 102762974726248130400632900) (lf 1062952873400983612) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419363565) (lf 8560081977201117233194) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1035923583082487942) (lf 113260301500446) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 34638576148511) (lf 112161729380396) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956932425629850) (lf 846751500897583112) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13872483031964266987576) (lf 9003074054247129382960) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 13355786375) (lf 3326217) (lf 9445795942803289505896) (lf 13355786375)) (node (lf 130304007577771) (lf 139652204838996) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874249) (lf 9371864823832450269238) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 792714902438805524) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3342661) (lf 1204243) (lf 1204243)) (node (lf 11216124835161333661736) (lf 7822176178857304195102) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 114912858300559) (lf 1071972720797663268) (lf 114912858300559) (lf 114912858300559)) (node (lf 110620845065368920025317422) (lf 1153011673150767140) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12550627475) (lf 3359091) (lf 12550627475) (lf 12550627475)) (node (lf 106115288719513) (lf 7600842277067709333544) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777875) (lf 1153055659991761012) (lf 1777875) (lf 1777875)) (node (lf 141303419117745) (lf 7674692304856976687146) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 57727649128485) (lf 139649252048936) (lf 57727649128485) (lf 57727649128485)) (node (lf 4362592317) (lf 8855392013067104190508) (lf 4362592317) (lf 4362592317)) (node (lf 1040479) (lf 8781587002582412951560) (lf 1040479) (lf 1040479)) (node (lf 8255348845) (lf 1044936275599540280) (lf 8255348845) (lf 8255348845)))) (node (node (node (lf 110512261111943) (lf 3260709) (lf 110512261111943) (lf 110512261111943)) (node (lf 26941189349415) (lf 7600815246673852039192) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107668906121) (lf 9371864829330008408128) (lf 128107668906121) (lf 128107668906121)) (node (lf 132506789159081) (lf 9445831925420820168724) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14295408787) (lf 3342673) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 7822203200455068467230) (lf 1466419) (lf 1466419)) (node (lf 62128917192783) (lf 1004417077522071594) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203773255855) (lf 9445831934216913190948) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 6509813785) (lf 3473789) (lf 6509813785) (lf 6509813785)) (node (lf 103916399648939) (lf 7379535391378320605224) (lf 103916399648939) (lf 103916399648939)) (node (lf 729173) (lf 6936714436824497684488) (lf 729173) (lf 729173)) (node (lf 958579) (lf 9002947950159027896362) (lf 958579) (lf 958579))) (node (node (lf 128105521160359) (lf 112161863598126) (lf 128105521160359) (lf 128105521160359)) (node (lf 96718788228421268288241712) (lf 7822284274044454305838) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 876645) (lf 8707601871202370748430) (lf 876645) (lf 876645)) (node (lf 115457138711701987074490430) (lf 1044938474622795836) (lf 115457138711701987074490430) (lf 115457138711701987074490430))))) (node (node (node (node (lf 1089541) (lf 8657969249) (lf 8781713131959281877052) (lf 1089541)) (node (lf 10994736881380318609451) (lf 139650191573046) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 125908377247941) (lf 131953878499386) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 8560136005003482988558) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624270987) (lf 3326257) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510375) (lf 139648178307096) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710789) (lf 950362884595482632) (lf 59928551710789) (lf 59928551710789)) (node (lf 15772246187) (lf 6789194542823244169252) (lf 15772246187) (lf 15772246187))) (node (node (lf 1253401) (lf 3473761) (lf 1253401) (lf 1253401)) (node (lf 65424767508519) (lf 7600896314765679738910) (lf 65424767508519) (lf 65424767508519)) (node (lf 1080987069898670284) (lf 1044951124375568440) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129722695729) (lf 8707745999584586399782) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10847144912193109426215) (lf 123155503644696) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 12953559213) (lf 8855446054063609479208) (lf 12953559213) (lf 12953559213)) (node (lf 1810635) (lf 8781415865796572561416) (lf 1810635) (lf 1810635)) (node (lf 7986913385) (lf 9002857881465015205936) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 13221798021) (lf 3195139) (lf 9003056050843736145988) (lf 13221798021)) (node (lf 59926672416811) (lf 123158724870216) (lf 59926672416811) (lf 59926672416811)) (node (lf 1035941177416278150) (lf 131955623329876) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7986815079) (lf 6936714443421567451156) (lf 7986815079) (lf 7986815079))) (node (node (lf 96217938911371) (lf 3162431) (lf 96217938911371) (lf 96217938911371)) (node (lf 1450033) (lf 9371864807339775852568) (lf 1450033) (lf 1450033)) (node (lf 14832738501) (lf 1004403882979688484) (lf 14832738501) (lf 14832738501)) (node (lf 1080994218401956012) (lf 9002839860469435924516) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 972878684850667668) (lf 3342701) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1107986675685179542) (lf 8855355976573503766558) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 134704738771141) (lf 1153024867290472508) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192074417) (lf 9445525692740786323498) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 26940786663461) (lf 94569274638376) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216705567) (lf 6863008545114027376684) (lf 69823216705567) (lf 69823216705567)) (node (lf 794717) (lf 8707709954294892953608) (lf 794717) (lf 794717)) (node (lf 1040507) (lf 9445579740334361378866) (lf 1040507) (lf 1040507)))) (node (node (node (lf 11208417415) (lf 3260687) (lf 11208417415) (lf 11208417415)) (node (lf 130304812884139) (lf 7084261376612771282968) (lf 130304812884139) (lf 130304812884139)) (node (lf 99135754527527676485861384) (lf 7379562422871689527354) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047274569) (lf 6936804515414115024916) (lf 7047274569) (lf 7047274569))) (node (node (lf 12013707411) (lf 3457353) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783081) (lf 6420241643651337650206) (lf 106114751783081) (lf 106114751783081)) (node (lf 131405532684431) (lf 950352991003951142) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192090831) (lf 8707800041680603316260) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1548437) (lf 3408249) (lf 1548437) (lf 1548437)) (node (lf 105565532897432) (lf 102265856147496) (lf 105565532897432) (lf 105565532897432)) (node (lf 1777815) (lf 639585918038163464) (lf 1777815) (lf 1777815)) (node (lf 9445818464107209818288) (lf 9002857878166480322602) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 31339370061833) (lf 102266124582956) (lf 31339370061833) (lf 31339370061833)) (node (lf 70922862583865) (lf 109962840309806) (lf 70922862583865) (lf 70922862583865)) (node (lf 2089183) (lf 8781695088973470040072) (lf 2089183) (lf 2089183)) (node (lf 7852630077) (lf 1153022668267044920) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 756688309476966532) (lf 3211559) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 34637904994343) (lf 6862963498122637312024) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262138234951729288) (lf 9372026958916594040896) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1049465172316979368) (lf 6936723459416915230756) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 954846693886673028) (lf 3473749) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1378164161762451474) (lf 100066161770526) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 62128917192777) (lf 1071979318270083114) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762365821102) (lf 8707628905994274553894) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1351717) (lf 3408255) (lf 1351717) (lf 1351717)) (node (lf 138001394393259) (lf 7600923341861002149928) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510288921) (lf 8707601867903835865096) (lf 6510288921) (lf 6510288921)) (node (lf 16443654372) (lf 9445777894319919530026) (lf 16443654372) (lf 16443654372))) (node (node (lf 128104984289445) (lf 139649654702126) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197695665) (lf 7822347324439237607470) (lf 141300197695665) (lf 141300197695665)) (node (lf 942187) (lf 6789167509130851991566) (lf 942187) (lf 942187)) (node (lf 1153061709118619870) (lf 1153024867290300476) (lf 1153061709118619870) (lf 1153061709118619870)))))) (node (node (node (node (node (lf 155653) (lf 1056895) (lf 9002893916859104002108) (lf 155653)) (node (lf 128105521225897) (lf 1671244) (lf 128105521225897) (lf 128105521225897)) (node (lf 140750441873584) (lf 102266795671606) (lf 140750441873584) (lf 140750441873584)) (node (lf 1925351) (lf 8781415869095107444750) (lf 1925351) (lf 1925351))) (node (node (lf 1138699) (lf 3162411) (lf 1138699) (lf 1138699)) (node (lf 61026184060943) (lf 7600842268271616311320) (lf 61026184060943) (lf 61026184060943)) (node (lf 7181279307) (lf 8855446073854818779212) (lf 7181279307) (lf 7181279307)) (node (lf 7315742763) (lf 9445480653445977653284) (lf 7315742763) (lf 7315742763))) (node (node (lf 3691241495) (lf 3424599) (lf 3691241495) (lf 3691241495)) (node (lf 133603213598867) (lf 113260301500446) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085573325) (lf 950362887279837232) (lf 123709085573325) (lf 123709085573325)) (node (lf 70926084202605) (lf 8560118003799113007142) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1315106069458231300) (lf 86871619387416) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 1126003273486450842) (lf 7822320299542938452008) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 14564368537) (lf 6936723444023752441864) (lf 14564368537) (lf 14564368537)) (node (lf 2023543) (lf 828759092620623920) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630683653) (lf 8657838145) (lf 9445831947411052724284) (lf 4630683653)) (node (lf 129205167038635) (lf 131953878499386) (lf 129205167038635) (lf 129205167038635)) (node (lf 1026937276696404100) (lf 113263120072776) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 15638241477) (lf 8707800029585975410702) (lf 15638241477) (lf 15638241477))) (node (node (lf 1417349) (lf 3359031) (lf 1417349) (lf 1417349)) (node (lf 131403519221903) (lf 8855274908481676066840) (lf 131403519221903) (lf 131403519221903)) (node (lf 12249124504285802504266) (lf 950352989393338382) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7584194605) (lf 8707655926492527198244) (lf 7584194605) (lf 7584194605))) (node (node (lf 31337759285257) (lf 3228003) (lf 31337759285257) (lf 31337759285257)) (node (lf 93696104730989123407757334) (lf 7379562407478526738462) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942163) (lf 950367286131720252) (lf 942163) (lf 942163)) (node (lf 70926084153393) (lf 8781695105466144456742) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 96218610196615) (lf 95668115193886) (lf 96218610196615) (lf 96218610196615)) (node (lf 69823350956091) (lf 7084333445201925619756) (lf 69823350956091) (lf 69823350956091)) (node (lf 1826971) (lf 8707655911099364409352) (lf 1826971) (lf 1826971)) (node (lf 7852597305) (lf 1153018270220533808) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4764803079) (lf 3326211) (lf 9445777915210640457808) (lf 4764803079)) (node (lf 59926672416805) (lf 131955086458956) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729796874311) (lf 7084387493895012302902) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 6494019607249497178132) (lf 6912794663) (lf 6912794663))) (node (node (lf 113811198697607) (lf 3522881) (lf 113811198697607) (lf 113811198697607)) (node (lf 62126769446957) (lf 9371900836136794882072) (lf 62126769446957) (lf 62126769446957)) (node (lf 61028331806791) (lf 122606552858660) (lf 61028331806791) (lf 61028331806791)) (node (lf 69826572574767) (lf 8707709969688055742500) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1302683) (lf 3342703) (lf 1302683) (lf 1302683)) (node (lf 3825655849) (lf 94569274638376) (lf 3825655849) (lf 3825655849)) (node (lf 9003002018649834406036) (lf 1099008059235991635) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057856689) (lf 7231952432688632627242) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 26940786663433) (lf 105564391079976) (lf 26940786663433) (lf 26940786663433)) (node (lf 96111964126363120197550110) (lf 8855256905078282829868) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305037) (lf 1044909887320473608) (lf 15101305037) (lf 15101305037)) (node (lf 17114816755) (lf 7231970454783723536440) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 9740061028098481635332) (lf 3522841) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130304812916909) (lf 8264852997332330070040) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035269) (lf 8855392020763685584954) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047028777) (lf 8560136008302017871892) (lf 7047028777) (lf 7047028777))) (node (node (lf 46730922074131) (lf 3457357) (lf 46730922074131) (lf 46730922074131)) (node (lf 132504104607917) (lf 9371720695450234617886) (lf 132504104607917) (lf 132504104607917)) (node (lf 8781650092016033906830) (lf 950357389318963242) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735759) (lf 8781695104366632828964) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 4228112399) (lf 3539321) (lf 4228112399) (lf 4228112399)) (node (lf 34638710399027) (lf 131952670539816) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023623) (lf 6936642379230459625480) (lf 2023623) (lf 2023623)) (node (lf 111830139851395719213236274) (lf 1062942977796063274) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 101716168335525) (lf 123156845821996) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362575929) (lf 9371765740242601426990) (lf 4362575929) (lf 4362575929)) (node (lf 141302345441489) (lf 9445831918823750402056) (lf 141302345441489) (lf 141302345441489)) (node (lf 14020074998952721350716) (lf 8707908139066776682552) (lf 14020074998952721350716) (lf 14020074998952721350716))))) (node (node (node (node (lf 1106053) (lf 8658083953) (lf 8781587031169715273788) (lf 1106053)) (node (lf 8560118009301034123428) (lf 1966192) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 11953940561512800755716) (lf 116560447045686) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1876069) (lf 8560117990604973473806) (lf 1876069) (lf 1876069))) (node (node (lf 5033517067) (lf 3309867) (lf 5033517067) (lf 5033517067)) (node (lf 34637770743823) (lf 105563317338136) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893214411) (lf 9371954912317672259668) (lf 13893214411) (lf 13893214411)) (node (lf 16846266603) (lf 765702100767555620) (lf 16846266603) (lf 16846266603))) (node (node (lf 12282175639) (lf 3391835) (lf 12282175639) (lf 12282175639)) (node (lf 133053390676114) (lf 139648580960286) (lf 133053390676114) (lf 133053390676114)) (node (lf 132506252353743) (lf 1004410480854859824) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 7674692302657953431590) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 125355869667493) (lf 1245208) (lf 125355869667493) (lf 125355869667493)) (node (lf 4362575931) (lf 8855355982071061905448) (lf 4362575931) (lf 4362575931)) (node (lf 778333) (lf 8781397851398063046664) (lf 778333) (lf 778333)) (node (lf 8523800631) (lf 9445561724836340236336) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 11074084997) (lf 141303419248833) (lf 1098992666072973374) (lf 11074084997)) (node (lf 1053944579064430763) (lf 113262583201856) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6912811079) (lf 139651399532616) (lf 6912811079) (lf 6912811079)) (node (lf 15906676901) (lf 8781713106670514438158) (lf 15906676901) (lf 15906676901))) (node (node (lf 1171471) (lf 3211577) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 8855301930079440338968) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980293) (lf 1004399483859370004) (lf 13758980293) (lf 13758980293)) (node (lf 132507057873101) (lf 6936777502612443775012) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 101715094462613) (lf 3228009) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107859607) (lf 8855301933377975222302) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 1044957721713770556) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991730552880) (lf 6789194546121779052586) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 127005875364007) (lf 105563719991326) (lf 127005875364007) (lf 127005875364007)) (node (lf 69823350956079) (lf 100067101294636) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056395) (lf 8560117987306438590472) (lf 2056395) (lf 2056395)) (node (lf 13872528069060857757784) (lf 8707908134668730171440) (lf 13872528069060857757784) (lf 13872528069060857757784)))) (node (node (node (lf 9597689991) (lf 3211529) (lf 9445831958406169002064) (lf 9597689991)) (node (lf 97318390292645) (lf 139651802185806) (lf 97318390292645) (lf 97318390292645)) (node (lf 57730333745221) (lf 8265006136212335362102) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257831) (lf 8707628896098669903892) (lf 15638257831) (lf 15638257831))) (node (node (lf 927837190347636870) (lf 3227973) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11216124826914795126824) (lf 7379454321087469649950) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 100949364644899552838074382) (lf 1044957720103157796) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69826438094895) (lf 936838887815757860) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671579283) (lf 3457393) (lf 10671579283) (lf 10671579283)) (node (lf 3825541145) (lf 7084333443002902364200) (lf 3825541145) (lf 3825541145)) (node (lf 974919) (lf 1153051261945249900) (lf 974919) (lf 974919)) (node (lf 141303419314385) (lf 8781478934883053535274) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 57727112241161) (lf 116559507521576) (lf 57727112241161) (lf 57727112241161)) (node (lf 1581121) (lf 8855337969871575646252) (lf 1581121) (lf 1581121)) (node (lf 1810637) (lf 8707745983091911983112) (lf 1810637) (lf 1810637)) (node (lf 16846250171) (lf 8781496956978144444472) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9740205152083657170948) (lf 3178789) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15906349229) (lf 6715371531134182948888) (lf 15906349229) (lf 15906349229)) (node (lf 128107668971721) (lf 8855337980866691924032) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789388489) (lf 8707908119275567382548) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1243039678052057092) (lf 3457359) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1080969475564880044) (lf 7379481342685233922078) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 62127843434573) (lf 116009885745194) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773485231) (lf 9003074047650059616292) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 122056462221454) (lf 3391869) (lf 122056462221454) (lf 122056462221454)) (node (lf 34638576115755) (lf 7600878305864728363048) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 6272631650169745866760) (lf 1777753) (lf 1777753)) (node (lf 16577880243) (lf 8560172049193664806954) (lf 16577880243) (lf 16577880243))) (node (node (lf 97318121824393) (lf 100067235512366) (lf 97318121824393) (lf 97318121824393)) (node (lf 70922862534705) (lf 7379562416274619760686) (lf 70922862534705) (lf 70922862534705)) (node (lf 1153045214564942032) (lf 6936714440123032567822) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 69826975227967) (lf 9445831945212029468728) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 1204359) (lf 1056881) (lf 8781695117560772362300) (lf 1204359)) (node (lf 8560118009301034107016) (lf 113261912113206) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 125907840344261) (lf 109963645616186) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 846754799432466446) (lf 7047258149) (lf 7047258149))) (node (node (lf 1663115) (lf 3211569) (lf 1663115) (lf 1663115)) (node (lf 61027123585063) (lf 116558433779736) (lf 61027123585063) (lf 61027123585063)) (node (lf 1053955576194228362) (lf 1004392885984198664) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16040943819) (lf 8781415881189735350308) (lf 16040943819) (lf 16040943819))) (node (node (lf 12282224791) (lf 3375457) (lf 12282224791) (lf 12282224791)) (node (lf 31339772796967) (lf 9371765731446508404766) (lf 31339772796967) (lf 31339772796967)) (node (lf 132506252353737) (lf 1062972119417978928) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856716849) (lf 9002857875967457067046) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1368103) (lf 112160387203096) (lf 1368103) (lf 1368103)) (node (lf 106115557187757) (lf 8265096200508301541416) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007691) (lf 7674611221371986198536) (lf 1007691) (lf 1007691)) (node (lf 17114783927) (lf 8560136023695180660784) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1613957) (lf 1157564758318907584) (lf 1153051255569743934) (lf 1613957)) (node (lf 1417261) (lf 112163608428616) (lf 1417261) (lf 1417261)) (node (lf 13490512007) (lf 123159127523406) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 6272631656766815633428) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961593105864873598986) (lf 3178813) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1071953480082866318) (lf 8855337958876459368472) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14832771277) (lf 1004396186398179364) (lf 14832771277) (lf 14832771277)) (node (lf 1080994218402152652) (lf 8560118002699601379364) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 119309428007049) (lf 3195245) (lf 119309428007049) (lf 119309428007049)) (node (lf 828762948696850582) (lf 8265042151815214858270) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 102762089264516544363790356) (lf 1062972120223285308) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107217) (lf 8707655929791062081578) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1035927981128999046) (lf 123155906297886) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 69823216705591) (lf 116559775957036) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810525) (lf 7231970428395444469768) (lf 1810525) (lf 1810525)) (node (lf 13872528069060052320312) (lf 9445795912016963928112) (lf 13872528069060052320312) (lf 13872528069060052320312)))) (node (node (node (lf 10134610055) (lf 3162383) (lf 9445831971600308535400) (lf 10134610055)) (node (lf 11611234469) (lf 131956428636256) (lf 11611234469) (lf 11611234469)) (node (lf 99135754527527676485877828) (lf 9371900852629469298742) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 7674638249566820237332) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 3375433) (lf 1543675923) (lf 1543675923)) (node (lf 97318524526761) (lf 8264898036627138740254) (lf 97318524526761) (lf 97318524526761)) (node (lf 114912858267791) (lf 1099000915631702052) (lf 114912858267791) (lf 114912858267791)) (node (lf 110621361578709332567638062) (lf 7674728330355460833316) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12550627467) (lf 3391859) (lf 12550627467) (lf 12550627467)) (node (lf 101717107875993) (lf 8855220874082240544808) (lf 101717107875993) (lf 101717107875993)) (node (lf 1827033) (lf 6051171642093026263048) (lf 1827033) (lf 1827033)) (node (lf 9445818464107210014928) (lf 8560136020396645777450) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 31338833158153) (lf 95669054717996) (lf 31338833158153) (lf 31338833158153)) (node (lf 70922862583869) (lf 8855446056262632734764) (lf 70922862583869) (lf 70922862583869)) (node (lf 778271) (lf 9002947931467330224136) (lf 778271) (lf 778271)) (node (lf 8658002029) (lf 1062950674377457720) (lf 8658002029) (lf 8658002029)))) (node (node (node (lf 92919001325701) (lf 3309861) (lf 92919001325701) (lf 92919001325701)) (node (lf 34637904994347) (lf 7822176175558769311768) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262142083443769540) (lf 8855365002464456196160) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110461640) (lf 6272640672762163413028) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10268876933) (lf 3375445) (lf 10268876933) (lf 10268876933)) (node (lf 63225878470707) (lf 8264925058224903012382) (lf 63225878470707) (lf 63225878470707)) (node (lf 53331750395977) (lf 1044951123436044330) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017742) (lf 6789167522324991524902) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 6510092319) (lf 3506557) (lf 6510092319) (lf 6510092319)) (node (lf 103916399648923) (lf 7822257249148155150376) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973385241) (lf 738665109840494600) (lf 5973385241) (lf 5973385241)) (node (lf 7852679253) (lf 8707908131370195288106) (lf 7852679253) (lf 7852679253))) (node (node (lf 128104447402121) (lf 113261375242286) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115557171377) (lf 8265006131814288850990) (lf 106115557171377) (lf 106115557171377)) (node (lf 942181) (lf 8781388847497343172622) (lf 942181) (lf 942181)) (node (lf 141304358985967) (lf 1062952873400713276) (lf 141304358985967) (lf 141304358985967))))) (node (node (node (node (lf 1409359877) (lf 8657969217) (lf 9003074060844199149628) (lf 1409359877)) (node (lf 10994736874783114616842) (lf 105565599039546) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 117111747289221) (lf 139650460008506) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 8707709957593427836942) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476885643) (lf 3162419) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510351) (lf 7822239225953552613400) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928820162629) (lf 1004406080123928584) (lf 59928820162629) (lf 59928820162629)) (node (lf 9224444023324234301610) (lf 6936768495413189017636) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1677910037) (lf 3490145) (lf 1677910037) (lf 1677910037)) (node (lf 34638307680295) (lf 7822257243650597011486) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080987069898670280) (lf 1062965522885083192) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084186193) (lf 8560226090190170095654) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10847144907794660253702) (lf 131951596797976) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 105565801365676) (lf 9371954888128416448552) (lf 105565801365676) (lf 105565801365676)) (node (lf 2056413) (lf 9002776794681489833992) (lf 2056413) (lf 2056413)) (node (lf 8658018409) (lf 9445579739234849751088) (lf 8658018409) (lf 8658018409)))) (node (node (node (lf 1105927) (lf 3219847) (lf 9003074065242245660740) (lf 1105927)) (node (lf 33538124898341) (lf 131954818023496) (lf 33538124898341) (lf 33538124898341)) (node (lf 1646665) (lf 139652204838996) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 7674584206371291693076) (lf 7047274567) (lf 7047274567))) (node (node (lf 113810124955787) (lf 3211583) (lf 113810124955787) (lf 113810124955787)) (node (lf 62125695688749) (lf 7822347312344609701912) (lf 62125695688749) (lf 62125695688749)) (node (lf 15906480325) (lf 846766895469658148) (lf 15906480325) (lf 15906480325)) (node (lf 1067481769849749676) (lf 846766894060372004) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7969822186296669536392) (lf 3162479) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1107986125593821334) (lf 9371864810638310735902) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134704738771093) (lf 1153037515701092412) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363505) (lf 6936777505910978658346) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 31338833174565) (lf 95668786282536) (lf 31338833174565) (lf 31338833174565)) (node (lf 34638307647519) (lf 7379517379178834346028) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241820749) (lf 8781496930589865377800) (lf 6241820749) (lf 6241820749)) (node (lf 1007731) (lf 1062947375842574386) (lf 1007731) (lf 1007731)))) (node (node (node (lf 13356032135) (lf 3293455) (lf 13356032135) (lf 13356032135)) (node (lf 15906218155) (lf 7379409281792660979736) (lf 15906218155) (lf 15906218155)) (node (lf 128106595147973) (lf 8855301948771138011194) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258185) (lf 8707691946493453205524) (lf 7047258185) (lf 7047258185))) (node (node (lf 12013723795) (lf 3490121) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849705) (lf 94568603549726) (lf 132503030849705) (lf 132503030849705)) (node (lf 8781650092566125297862) (lf 950362886608748582) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090799) (lf 8781587017975575740452) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1810581) (lf 3424633) (lf 1810581) (lf 1810581)) (node (lf 101717040758936) (lf 105564391079976) (lf 101717040758936) (lf 101717040758936)) (node (lf 1728711) (lf 7674485120582419595272) (lf 1728711) (lf 1728711)) (node (lf 9445818464106941382832) (lf 9445579735936314867754) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 57728186064937) (lf 105564659515436) (lf 57728186064937) (lf 57728186064937)) (node (lf 4362592305) (lf 113261375242286) (lf 4362592305) (lf 4362592305)) (node (lf 1826975) (lf 9003056017858387312648) (lf 1826975) (lf 1826975)) (node (lf 14020102023849557459036) (lf 8707746009480191049784) (lf 14020102023849557459036) (lf 14020102023849557459036)))) (node (node (node (lf 900803497552822404) (lf 3227943) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941189316623) (lf 8264916047727113371672) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769480) (lf 8265060189303468556360) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1080992019110232232) (lf 7674593222366639472676) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1237015) (lf 3490133) (lf 1237015) (lf 1237015)) (node (lf 1378164162030886930) (lf 102265185058846) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 12396716465226540220488) (lf 1098994318964588586) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 9372026984762097385646) (lf 9002776811174164250662) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 24741763391493) (lf 3441023) (lf 24741763391493) (lf 24741763391493)) (node (lf 102816351084699) (lf 8265006128515753967656) (lf 102816351084699) (lf 102816351084699)) (node (lf 729161) (lf 8781388844198808289288) (lf 729161) (lf 729161)) (node (lf 16443654356) (lf 8781713122063677227050) (lf 16443654356) (lf 16443654356))) (node (node (lf 101716168319113) (lf 1490998) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115490054320) (lf 8855392014166615818286) (lf 106115490054320) (lf 106115490054320)) (node (lf 1594336947366314084) (lf 6936741461720796839950) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 1153061709118554334) (lf 7674728343549600366652) (lf 1153061709118554334) (lf 1153061709118554334)))))) (node (node (node (node (node (lf 90119) (lf 8658083953) (lf 9445615774628938547260) (lf 90119)) (node (lf 128104984289417) (lf 1687630) (lf 128104984289417) (lf 128104984289417)) (node (lf 1153027620096901296) (lf 109963377180726) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1990887) (lf 6936768483318561112078) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3195179) (lf 2885804043) (lf 2885804043)) (node (lf 34637770743847) (lf 7822203197156533583896) (lf 34637770743847) (lf 34637770743847)) (node (lf 5167996939) (lf 9371954907919625748556) (lf 5167996939) (lf 5167996939)) (node (lf 7449960491) (lf 6494019616045590200356) (lf 7449960491) (lf 7449960491))) (node (node (lf 10268893331) (lf 3473751) (lf 10268893331) (lf 10268893331)) (node (lf 102266796662930) (lf 116558836432926) (lf 102266796662930) (lf 102266796662930)) (node (lf 132505178595533) (lf 1004406082808283184) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946257) (lf 8707691956389057855526) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1315106069726666756) (lf 92369177608216) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1126003273486385306) (lf 9371846801737359360040) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15101272265) (lf 7674593206973476683784) (lf 15101272265) (lf 15101272265)) (node (lf 1040503) (lf 7231952435987167510576) (lf 1040503) (lf 1040503)))) (node (node (node (lf 4630814725) (lf 141304358904033) (lf 1062957271447273534) (lf 4630814725)) (node (lf 102816082649227) (lf 139650460008506) (lf 102816082649227) (lf 102816082649227)) (node (lf 1026937276964839556) (lf 116561655005256) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15638241445) (lf 8781587005880947834894) (lf 15638241445) (lf 15638241445))) (node (node (lf 1679493) (lf 3506487) (lf 1679493) (lf 1679493)) (node (lf 96218744414351) (lf 7379562404179991855128) (lf 96218744414351) (lf 96218744414351)) (node (lf 12249124504285802504260) (lf 950362884998135822) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129722466349) (lf 8781442902787499622436) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 3825410057) (lf 3342691) (lf 3825410057) (lf 3825410057)) (node (lf 101717107957927) (lf 7527136360068471586846) (lf 101717107957927) (lf 101717107957927)) (node (lf 1745107) (lf 1004410481660166204) (lf 1745107) (lf 1745107)) (node (lf 62129454063665) (lf 8781713119864653971494) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100616656707719) (lf 1294366) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356211759) (lf 8264925065921484406828) (lf 35738356211759) (lf 35738356211759)) (node (lf 1728715) (lf 7674647250169005228040) (lf 1728715) (lf 1728715)) (node (lf 8657903705) (lf 8560172052492199690288) (lf 8657903705) (lf 8657903705)))) (node (node (node (lf 2617368583) (lf 3350935) (lf 8781713142954398154832) (lf 2617368583)) (node (lf 59927477755949) (lf 139651667968076) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729259986953) (lf 7822257256844736544822) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 6789167512429386874900) (lf 16040927463) (lf 16040927463))) (node (node (lf 113811198828687) (lf 3547567) (lf 113811198828687) (lf 113811198828687)) (node (lf 62126769446953) (lf 6715371534432717832222) (lf 62126769446953) (lf 62126769446953)) (node (lf 61028331806735) (lf 1004410480049553444) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856700463) (lf 8781496945983028166692) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1269907) (lf 3375473) (lf 1269907) (lf 1269907)) (node (lf 3825655833) (lf 6862963506918730334248) (lf 3825655833) (lf 3825655833)) (node (lf 9003002017000365523092) (lf 1099008065611399276) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347153) (lf 7674674290458467172394) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 57727649128487) (lf 109962437656616) (lf 57727649128487) (lf 57727649128487)) (node (lf 96114251527134608856891438) (lf 7084387488397454164012) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1843421) (lf 1062924286098391048) (lf 1843421) (lf 1843421)) (node (lf 17114816747) (lf 7674692312553558081592) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 9740205152082650513412) (lf 3359007) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 15906250925) (lf 8855148807692109463576) (lf 15906250925) (lf 15906250925)) (node (lf 114912455598217) (lf 8855446063959214129210) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807456308923179341512744) (lf 8707709960891962720276) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46730922074117) (lf 3490125) (lf 46730922074117) (lf 46730922074117)) (node (lf 132504104607913) (lf 95668115193886) (lf 132504104607913) (lf 132504104607913)) (node (lf 1712209) (lf 950360687853895722) (lf 1712209) (lf 1712209)) (node (lf 140203907735727) (lf 9003056033251550101540) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86441664369572064459407374) (lf 3187075) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 34638710399019) (lf 139649252048936) (lf 34638710399019) (lf 34638710399019)) (node (lf 1630359) (lf 7674512142180183867400) (lf 1630359) (lf 1630359)) (node (lf 16577896691) (lf 1098971775351898154) (lf 16577896691) (lf 16577896691))) (node (node (lf 92919941079177) (lf 131952938975276) (lf 92919941079177) (lf 92919941079177)) (node (lf 70922862567481) (lf 7379535394676855488558) (lf 70922862567481) (lf 70922862567481)) (node (lf 9445746397716005191888) (lf 6936642382528994508814) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 14020102020550485573692) (lf 9003056044246666379320) (lf 14020102020550485573692) (lf 14020102020550485573692))))) (node (node (node (node (lf 1138821) (lf 8658083937) (lf 9002947960054632546364) (lf 1138821)) (node (lf 8560081976655523119240) (lf 2080894) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 11953940565910847266820) (lf 123157516910646) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7315726437) (lf 8707691943194918322190) (lf 7315726437) (lf 7315726437))) (node (node (lf 1171595) (lf 3326251) (lf 1171595) (lf 1171595)) (node (lf 61027123585067) (lf 109961363914776) (lf 61027123585067) (lf 61027123585067)) (node (lf 15772262603) (lf 9372026969911710318676) (lf 15772262603) (lf 15772262603)) (node (lf 15906726091) (lf 7674611236765148987428) (lf 15906726091) (lf 15906726091))) (node (node (lf 10671546515) (lf 3440987) (lf 10671546515) (lf 10671546515)) (node (lf 1089973376620322962) (lf 6863008537417445982238) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 123709085556937) (lf 1004417077924724784) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913457) (lf 8560136018197622521894) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1026915284316102788) (lf 102264782405656) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 4094124077) (lf 9371864816135868874792) (lf 4094124077) (lf 4094124077)) (node (lf 1007709) (lf 6789167505832317108232) (lf 1007709) (lf 1007709)) (node (lf 17114783987) (lf 846773491130138672) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13221568645) (lf 141304291786976) (lf 1062977062656868414) (lf 13221568645)) (node (lf 1053937981860438154) (lf 123158187999296) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 4899528711) (lf 113263388508236) (lf 4899528711) (lf 4899528711)) (node (lf 16443547845) (lf 9003074035555431710734) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863667727) (lf 3277113) (lf 43433863667727) (lf 43433863667727)) (node (lf 792729753094504590) (lf 7527172385566955733016) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 15906480331) (lf 1062965520469164052) (lf 15906480331) (lf 15906480331)) (node (lf 132507057873069) (lf 6936804524210208047140) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 101715094462601) (lf 3309929) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669479) (lf 9371810767442782191646) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327403610181) (lf 1062952873400885308) (lf 64327403610181) (lf 64327403610181)) (node (lf 111225898279994892218925104) (lf 6936768498711723900970) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 819750800968704134) (lf 109961766567966) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 69823350956063) (lf 102266124582956) (lf 69823350956063) (lf 69823350956063)) (node (lf 1663131) (lf 8707691939896383438856) (lf 1663131) (lf 1663131)) (node (lf 13872528069060857757752) (lf 9003056039848619868208) (lf 13872528069060857757752) (lf 13872528069060857757752)))) (node (node (node (lf 10134560903) (lf 3227913) (lf 8781713156148537688168) (lf 10134560903)) (node (lf 103915728511147) (lf 123159530176596) (lf 103915728511147) (lf 103915728511147)) (node (lf 48933166948361) (lf 9371846809433940754486) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 6789194534027151147028) (lf 16040911047) (lf 16040911047))) (node (node (lf 927837191354310794) (lf 3260741) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 11216124835161333678124) (lf 7527028273677414498334) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 114912858300615) (lf 1062965521542905892) (lf 114912858300615) (lf 114912858300615)) (node (lf 110621361578709332567834702) (lf 1044925280483262500) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10671579275) (lf 3482023) (lf 10671579275) (lf 10671579275)) (node (lf 11511056563710617518104) (lf 7379481348182792060968) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 974871) (lf 1153055653616320595) (lf 974871) (lf 974871)) (node (lf 141303419314353) (lf 846770192595255338) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 31339370061861) (lf 123156577386536) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356260921) (lf 8265060173910305767468) (lf 35738356260921) (lf 35738356260921)) (node (lf 794719) (lf 8560226073697495678984) (lf 794719) (lf 794719)) (node (lf 1144052310303654074) (lf 9002857885863061717048) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 92919001325703) (lf 3195173) (lf 92919001325703) (lf 92919001325703)) (node (lf 8707709976289488486564) (lf 7084306412609045069848) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119311039013001) (lf 8265060184905422045248) (lf 119311039013001) (lf 119311039013001)) (node (lf 132506789388457) (lf 9003074038853966594068) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1243039678253408260) (lf 3244369) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1080969475564880040) (lf 7527055295275178770462) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 53331750412361) (lf 950367284923760682) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773452495) (lf 9445795905419894161444) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 999886538786652302) (lf 3416479) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 32439015923739) (lf 7822239234749645635624) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510288981) (lf 6493992579054663139336) (lf 6510288981) (lf 6510288981)) (node (lf 16846315699) (lf 8560226092389193351210) (lf 16846315699) (lf 16846315699))) (node (node (lf 128104984289447) (lf 105564793733166) (lf 128104984289447) (lf 128104984289447)) (node (lf 8657575993) (lf 7527136368864564609070) (lf 8657575993) (lf 8657575993)) (node (lf 1153045214564909264) (lf 7674584203072756809742) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 115457138711704186634747998) (lf 882808885621538876) (lf 115457138711704186634747998) (lf 115457138711704186634747998))))) (node (node (node (node (lf 1204363) (lf 1056865) (lf 9003056046445689634876) (lf 1204363)) (node (lf 32438747504683) (lf 123157516910646) (lf 32438747504683) (lf 32438747504683)) (node (lf 125908377215173) (lf 116560715481146) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 7231970431693979353102) (lf 7315693637) (lf 7315693637))) (node (node (lf 10403045515) (lf 3244337) (lf 10403045515) (lf 10403045515)) (node (lf 61026049777679) (lf 123155503644696) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 950352988990685192) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 9002776810074652622884) (lf 16040943787) (lf 16040943787))) (node (node (lf 12282159239) (lf 3408225) (lf 12282159239) (lf 12282159239)) (node (lf 34638441930791) (lf 7379535385880762466334) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229322191048) (lf 1099000916437008432) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 70926084186217) (lf 9445579733737291612198) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 30239724216359) (lf 113259898847256) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559227) (lf 8855392010868080934952) (lf 12953559227) (lf 12953559227)) (node (lf 104576584825608356753915930) (lf 8560054936911655288840) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577781943) (lf 8707709976285125509168) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 11074183301) (lf 141303352131776) (lf 1153055653616320574) (lf 11074183301)) (node (lf 26941055131685) (lf 113263120072776) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503843527) (lf 139651802185806) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 6493992585651732906004) (lf 1892455) (lf 1892455))) (node (node (lf 9961593105864873598982) (lf 3195197) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1071953480082833550) (lf 8265060162915189489688) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 15906513101) (lf 950356289404665892) (lf 15906513101) (lf 15906513101)) (node (lf 1080994218402152620) (lf 8707691955289546227748) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 828746454143238280) (lf 3244397) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1107986675685277862) (lf 8855337962174994251806) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 102762974726248130400632852) (lf 1071972722408276028) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107185) (lf 8781442906086034505770) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1035927981531652230) (lf 131951999451166) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 34638576082975) (lf 131952938975276) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321749) (lf 7674692286165279014920) (lf 6510321749) (lf 6510321749)) (node (lf 13872528067960540692536) (lf 9445831940813982957616) (lf 13872528067960540692536) (lf 13872528067960540692536)))) (node (node (node (lf 11208351879) (lf 3211535) (lf 9445804952201567518828) (lf 11208351879)) (node (lf 130303739125925) (lf 139654083887216) (lf 130303739125925) (lf 130303739125925)) (node (lf 99135164195684672269221896) (lf 9371954895824997842998) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 8560081965106489327636) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3422724115) (lf 3408201) (lf 3422724115) (lf 3422724115)) (node (lf 106114751783085) (lf 8855193846986918133790) (lf 106114751783085) (lf 106114751783085)) (node (lf 131405666967695) (lf 1153037514090479652) (lf 131405666967695) (lf 131405666967695)) (node (lf 110621361578709332299202606) (lf 8560172045895129923620) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1269909) (lf 3252619) (lf 1269909) (lf 1269909)) (node (lf 106115288604825) (lf 9371729708147047514152) (lf 106115288604825) (lf 106115288604825)) (node (lf 1777863) (lf 6272532570977943535624) (lf 1777863) (lf 1777863)) (node (lf 9445818464107210014896) (lf 8707709972986590625834) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 57728185999397) (lf 1409068) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356228145) (lf 9372026947921477763116) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843423) (lf 9445669789237164769288) (lf 1843423) (lf 1843423)) (node (lf 8658001981) (lf 1071957873766416440) (lf 8658001981) (lf 8658001981)))) (node (node (node (lf 110511187370117) (lf 3326245) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941189349391) (lf 6420241640352802766872) (lf 26941189349391) (lf 26941189349391)) (node (lf 7969930299079227113608) (lf 8855446067257749012544) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992019110461608) (lf 6494001601647080685604) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 14295441557) (lf 3391829) (lf 14295441557) (lf 14295441557)) (node (lf 1378133375436873746) (lf 8855220868584682405918) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 62127843418185) (lf 1062965521945559082) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 6936741474914936373286) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 6510092313) (lf 3359103) (lf 6510092313) (lf 6510092313)) (node (lf 138001394393267) (lf 8264979106917989695528) (lf 138001394393267) (lf 138001394393267)) (node (lf 6510288969) (lf 7674584199774221926408) (lf 6510288969) (lf 6510288969)) (node (lf 958549) (lf 8781695107665167712298) (lf 958549) (lf 958549))) (node (node (lf 101716705222821) (lf 123156980039726) (lf 101716705222821) (lf 101716705222821)) (node (lf 141300197728441) (lf 8855301942174068244526) (lf 141300197728441) (lf 141300197728441)) (node (lf 876647) (lf 6936723447322287325198) (lf 876647) (lf 876647)) (node (lf 141304358953199) (lf 1071960072789671996) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 2483101701) (lf 8657838145) (lf 9445795918614033694780) (lf 2483101701)) (node (lf 10994736881380184383498) (lf 109963645616186) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1026937276964864197) (lf 112163071557696) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 6778560549) (lf 8781496933888400261134) (lf 6778560549) (lf 6778560549))) (node (node (lf 13624500363) (lf 3195187) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221931) (lf 8264961083723387158552) (lf 131403519221931) (lf 131403519221931)) (node (lf 59929625468997) (lf 950373879711924232) (lf 59929625468997) (lf 59929625468997)) (node (lf 1941613) (lf 792723698531827748) (lf 1941613) (lf 1941613))) (node (node (lf 31337759301653) (lf 3514795) (lf 31337759301653) (lf 31337759301653)) (node (lf 34638307581975) (lf 8264979101420431556638) (lf 34638307581975) (lf 34638307581975)) (node (lf 1080987069898653896) (lf 1071972722139840568) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084186161) (lf 8707800042780114944038) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 10847144912192706764806) (lf 139648178307096) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 35738356244535) (lf 9372026945722454507560) (lf 35738356244535) (lf 35738356244535)) (node (lf 1810587) (lf 6936768480020026228744) (lf 1810587) (lf 1810587)) (node (lf 7986815033) (lf 882802288551772208) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 1006706695) (lf 3252619) (lf 9445831951809099235396) (lf 1006706695)) (node (lf 59926403964965) (lf 139651399532616) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 131956428636256) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 8560027921910960783380) (lf 7047274535) (lf 7047274535))) (node (node (lf 113811198697611) (lf 3244351) (lf 113811198697611) (lf 113811198697611)) (node (lf 62125695688745) (lf 8855364980474223640600) (lf 62125695688745) (lf 62125695688745)) (node (lf 15906611405) (lf 950362886474530852) (lf 15906611405) (lf 15906611405)) (node (lf 1080994217999302828) (lf 7231970443788607258660) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 972878684850667656) (lf 3211631) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1515577) (lf 8855392005370522796062) (lf 1515577) (lf 1515577)) (node (lf 134704470204565) (lf 1153024867290570812) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507191877809) (lf 8707664936990316838954) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 22542605918217) (lf 1376296) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823216672815) (lf 7527091331768779194412) (lf 69823216672815) (lf 69823216672815)) (node (lf 761941) (lf 9002857859474782650376) (lf 761941) (lf 761941)) (node (lf 1007675) (lf 1071954575231533106) (lf 1007675) (lf 1007675)))) (node (node (node (lf 7305658333200028598407) (lf 3277077) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11879686309) (lf 7526983234382605828120) (lf 11879686309) (lf 11879686309)) (node (lf 128107132035271) (lf 7600959380553625829434) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584161865) (lf 846758097967349780) (lf 7584161865) (lf 7584161865))) (node (node (lf 12013756563) (lf 3342667) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607919) (lf 7084324430306089467934) (lf 132504104607919) (lf 132504104607919)) (node (lf 8191291231262545068174) (lf 1004406082137194534) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 9002947946860493013028) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1810621) (lf 3449251) (lf 1810621) (lf 1810621)) (node (lf 864792845495894168) (lf 109962437656616) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023635) (lf 8707502788712033533960) (lf 2023635) (lf 2023635)) (node (lf 9445818463007429755056) (lf 882798990016888874) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 57727649128457) (lf 109962706092076) (lf 57727649128457) (lf 57727649128457)) (node (lf 70922862583857) (lf 131953073193006) (lf 70922862583857) (lf 70922862583857)) (node (lf 1843297) (lf 8781713103371979554824) (lf 1843297) (lf 1843297)) (node (lf 14020102023849557459004) (lf 9002893914660080746552) (lf 14020102023849557459004) (lf 14020102023849557459004)))) (node (node (node (lf 900812293645844612) (lf 3260711) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 61026184060967) (lf 8855211858086892765208) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443753096) (lf 8855355999663247949896) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1080992018976014504) (lf 8560036937906308562980) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 2080579607) (lf 3539285) (lf 2080579607) (lf 2080579607)) (node (lf 102816619585683) (lf 105563719991326) (lf 102816619585683) (lf 102816619585683)) (node (lf 12396716473473078771784) (lf 1153037514493132842) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 9372022478413690945710) (lf 6936768496512700645414) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 1315075283132653572) (lf 3473791) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 138001260109995) (lf 8855301938875533361192) (lf 138001260109995) (lf 138001260109995)) (node (lf 729113) (lf 9445471630853560107016) (lf 729113) (lf 729113)) (node (lf 134706416615636) (lf 9003074050948594499626) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 128105521160357) (lf 1523770) (lf 128105521160357) (lf 128105521160357)) (node (lf 1153027620096901296) (lf 9371900848231422787630) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1892581) (lf 7674611224670521081870) (lf 1892581) (lf 1892581)) (node (lf 1153061708850118878) (lf 8560172059089269456956) (lf 1153061708850118878) (lf 1153061708850118878)))))))
set_option maxRecDepth 524288 in
private def p38294 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec4480897912b1462e444883f21752f163438dd297532ea40d18bc4a3130a9c02b822f0c0a06da8c3c28305952f7e12a8bdf230b189c88050c78d221ada5efd0c704aa2f7c6d590f122da21846e782130346370c5d683131b4e44843d28dd4a18f0954878916d10c2431c6c381e9012608bc348869720ca46128c1c31505f12f7e12a8bdea2a721e44b3889305912f7e8c1869722a62f7a41dc83b0015460e8b681ff1b9e21846d08dd30e1e2f7c1b190f104aa2edc3ac862d0d22064c0078230a24f1dac6ea4bdfa2da07946c39183224e431c12b8bdea24f45b48c181ff1b9e21846d08dd30e1e449c12b82230eb2306a893d16d03fe373c4308da12306374c38790f1176e449c3ac5183a306369c8b681ff1b9e07946c3863f21e206e44308da10d2e136c6ae804704fa067443c88391126370c12a8baf06e636dc1e882cb0e021c6c6e8862d0d6d136e34b80990556136a5efc8611b4245b40ff8dcf1ba21c6c0f28d871ba61d6413f8bdea18f43c44308da1218e2e828c1d16d03ca361c8c1831d1b8546163ac8bb6a307460c17c91070ec6359c6ea80370c6209540c95183a2da07fc6e781e51b0e18fc0dc88611b42227c41e887b1b8609ec18e819aa27b03a41c9811b21eb0f341ad50f1a2da06e44308da1046a45e430086270c5a18c46e78dd11baa08ec6ca8093045e08c41388363227a369c6e1876321ea36ac0f28d870c7e0c7487850f5a2f218c46ea862721e9460613883170336066432080471ba60aac6ae517f8fae1adc6eb874121e945f634c85b2a2f7255c49b5179846a44028bbd12d05a145d629685311b9645ce25e84268973186c2988410895712e425585b2a2db00cc8b6517192ce2272432c367072521264248864a2df189c0c8516da2c236dc8a28dd5032218b48b5c7db1ba145a64428839116a0e4a8b3c64d0ced459602e856aa2c7457449a5161806609a40c5515f80ae06ca8aec9691129456e6e98d5d22b3026437d51578c9a373a8aac6310319454e1b19151812608c28a7cdd51277036c86f4847908e24ea8a6c96710f1452e12a9108a29308d48845147807618cc0c851458c6200cc0c85143833a011c6ae51418ec21dfa89fc15b1acd20fe41f887c8c9f17f4423892689b70954117405980b2136c327843aa27b08ec12390d1a1a2365289dc685043544e635a91378d1a1a3c2d951359062375a88fc235223d44ce34586f6a25f44bc6d0513184d236da897c2751b8544b643c8967112544ae08b833aa1bb0dcc86e51299ba2449e01990f2a24b221441c912391260b32890c6310ed6064c008830aa23f086c88ec685223709ac6e851199baa445e3b5877aa22b21ec889c969110d442e0f1910aa1d3078c14d9111031e17fc30090e8a223003400781b3221f1814117510d853608b2885c25f221300cc0c5510781ae0bda862c287218a3652882c14b07094316138829505264312881c631220121864308dd50c62097c880c033032543fe0fd90faa1fb00ec3198422a1ef00ec3198424a1bb1a44118486184be43746d590f704be43746d590fd21e9210e4218860a1fb097c87dc627031943e64b38884a1ef07ec87ac7a51b9d43ce3168192a1e3066c17c90ef90f625a444f50ed82b643ae3ed8db6a1d306cc009822ea1cf156c19d50e58b06438e2e58544a1c3255c46650df8ed60c3286ec03303ee062a86dc03b0c66063a86cc93721af255c43850d58c32008c0c350d38d36027c11850d186e636da867c0db061943361fa839ca1971a4435e50c9907e24942fe50c784fa09fc862cd5d1ba60264861c697045d430635590bf910a259c49950bd860e0c24008860303251afe2e185810bd11aee35d86010d7d42ee02382890339219e4bc886681a3189433a40cf819e004c06850b3a17642cc27b84e9149542ee8598a3d09da28da536c34906820d2c53650b9902a42de402881918f542d60a3814b061942ce5208a4509e228d2858c0430c7e0672857c4d7019d429e2aa85530292372604f85b29ac3188c3bc4b37966e37246b0828d1b35372614c828f1aad2cde6c98d5b05223722566d0a7159a198459b50ad92c2236e4a788daa157361c6d082731b2942a6580865f1615429e332865f15ad19fe3a6867d8cfe17fc33e50a58ea60bba851c5d70a4e16042b550a1838e06ec6bc509f8bae141424684dea0fb176483e509d88d211742b5509b8d2e1be21b7c699045d0dae1b7836b1e81426634986f4a12f1f343e5860aa12b41cc0b79093829e006223fc63f033d11e623f855708f1424629f862f084d423e31981928d271a5434985b2a11b12442d9869309c9422e0a38149003142262c5813ea10f245c842c96f11ed128e24184a2a107124c27250818bb210c4246850309bd41fe2eb850920fb10c4271507b8862175c28484dea0f31f243fe50778bae143c2e285e68dfb123426046fb8d2e08ca1c1c6fd0c0a1bea0a0c22b045e052c34c869b0b6504de0a0855b026d0de61bc809d04610e061c185b1070141d631c86870da541ce087814d02dd1bae37586ed019941c615681b6a0df188c33a506d82a205a2835c57f068e1ec22c6c70d0e0e404a2a4c5230a92163429b5069828a05a2833cd67024636aa832cdd31ba21c246d05063812202542d95061804e00846bd505f806e064a82ec28f06ce086a82dc0db0615) (ReplayFast.packedGroup 6 0x469c8d581af036e07cc3288dcf1ba6185438791ad1b2a0dcc6db8dc304860a0c8bf51ad907235dc11b82790d0e086c444895710e2060c011905b1acd46ae1938015061546a60439190a34f0d8c1938ca10c0e1dac0db8dd500b6015c6ae91991b2a0df46e1816f050246960b28ae6a33320e46bb861d04ee08dc0438219111244be4ab887103010376075832701ba4664303912f036d46661938308a32f181430481b7002a0c3a06ec0eb064e465c89780dca32f03ac1938607061103766d080eb064e465c41c8d77194206d40f98dcf0c2a46646ca823706120c1c3b080df01ba036c6b3802302fe21b4437896712d2221449088952346374c1568dc302de3574043919105920e8c1cf8afaa3471a1c31c85fca0bb1a1c82e51999b9e36840759199064e465c41c8d770552374c6e1870f234636dc121917ea3470c2430491a184b208c28bfd17f07a2467e437915d059546661938017060d465e13891970026005c0db8607061d465e1389197036e005402b830f1aba182413b9198a32f09c430286510466374c13c8d9481d736846c380eb04f6370a075cda1107235dc075896710da45fc6db90dd2122465c0c150dd907235dc11a8237048a36546e8809321b9465e011913ea2ff20e46bb824322eb43ac6ea91751ba218640c0453f8c5e14fc3bf5175907235dc0bf916d8c5220e46bb801b004e008c6e58d670a7e45ca875c61d030103ae6c38da101d622ec4428879107235dc188916d033218dc2f885f70c82370c0008007008e374c6ae90eb030608744378d9512d21a5c1558099112a08cc1b183731b6e0f4416583c70e021fa437b50eb907235dc11a8243046e36dc6ca809306e60aac11540eb9b0e368441c8d7701d60c1c18586030c121dac6ea91a1107235dc30e8363110a45d46ca83731b8636dc1e8818110de25a444a82cb21d61c046e8825d0d6d45d64428879043608642fb8007033943ae1b1913b04db36541b990ea81d722146c38da1107235dc00b801101a6037c06e80db1ace008c8bf919f0612180c30386090ede1db43b58dd50c3a0614438887312ae250c49b885f234603ac118826d1b6e096c6e880ed107235dc30e8c9f194214b42988dcb084a109c84e84971b9e1c6c355426da2d620e46bb8023193e3284076852d0a62372c255842681d720e46bb80230c3a0614439894310be221443c8da11b2a465c10d821d0c7e001c6e78199234a03ac137917501d903ae41c8d77004618740c288731286217c4378969112a09b46e880eb05960e7c6e140eb907235dc0118c9f19421c0438f8dd707ee19d41ad909d0236372c29880eaa34b32846e183b302d22b728d1c8391aee08d411b82311b29467e41c8d77233e4686121823721a1467e1b188391aee359c011821b1b2a0dcc6e18db707a246740bf517f907235dc06d8d670046221443c8d871b4217cc2fb819b033a001c0238d5d22fe0d8c8c88d9506e6370c6db824307a206148cec87112ae466e45c8392a32308dc10c517f81ba037c00b8da106121dbc3b6917f232237428bfc6810d0a45fc8ccc2331b29464641c8d770d0232848c78d95046e08646e18367073e0ecc1da8db723220fdc3fd8169161946468348afea31f0974118517f8d0a1a0c6ca82ab1ba545b641c8d7706220c9c6c381bb033544be00a8306a25318941ac836106520cac099911fa13a15ac325867aa237188c88b51198b0615aa878c7310cf1424641c8d770c1a187488c4bdf8c9a20e46bb818702fe183430c861d037237446ea876b0c161abc33b4bad80ba06d2430c039212120f63b5905a907321846d0916d037243c45ef8d95107a07940f48dab1b9e2eb4894912f1b6e0f8c6e18367223e221441c889305961c6c88d512f84d22eb2894cbdf1b2a2184897511d811e03225d6cbdf1b2a44a48b6883d03ca36ac4308da11b860f5c5ef8d9504ea44746db90f117422ec40d18bad0626369c1cb90bca263225c496c9571259055634586b682a705540a98018a23b0e2c5ef8d9521e244746d3836907022eba88ec8611b4245b441e81e51b560f8c0f48dcf17be365487881b91b8609d41b38ba10436068c44291211072375444982cb0e1e1c6c6e98dd10c5a1a2c8bf50718ca2015c838483d90c236848988db707d245b40dc90f117be36546c38861215620f40ff8dcf0c7e44748cb883911263684165871b1ba209ac8b6883d03fe373c4308da1037243c45ef8d951b0e42ac31f911d232e20e444982cb0e1e374c38d8dd10d1618b438086b6a26345b40dc90f117be36546c38861215620f40ff8dcf0c7e44748cb883911263684134918f17620b2c1fb9130a31f21846d083dd1b8544765ef8d950d0a3744316910117be44746ca51318e4a375a894c685225120f68c88dab17be21848558d871b2a45b40dc8dc3062e066c43d883d110e463c88f83672261465e43c8885232b06748c9c007043946464308dab17be42ac6c38da1231e464418883151b4e465444288391126464c1f19130a32b2f7c6ca911f06c60c243b5826904d637548b58db6a32745b45ef8861215643c40dc82c91b4146468b68d8710c236ac5ef90ab0372464c0038199232221e28c9c5f71b562f7c43090ab1b2a43c410e8885232320e44498bdf10c242ac878916d037236841f582c8a31f00cc430916d0426189c0c9518d8aa2)) (q (ReplayFast.packedGroup 6 0xa746e983d51aba190435c80470c4206846e78879038242464b3886d03090dde8768d951b6e4244436896710f20ddc6ea9129218a2e8414f91aea253094c8b54377907235dc64f8ca106ee373c0e0863f0336094486248b5907235dc64f8ca10c3a185445a5091907235dc6b38023193e328484850ed907235dc6b380231b6e327c650823d238a259c4369091830e46ec30e88b59b9e0ddc6ea44ab81ba22d413388b5060a36dc18188391aee327c65090ed1b9612ac6ca823d1942327c06e8303060a22d48768dcb0956365413683271b0e370c8628db706220d8c8e2896710da42448dd8dcf040a44a2848c0030432221c25e8969117a4242255c62b06fa0dfc34884ab0d7943b61828db704da0c9c6c38dc3062220e46bb861f004e43b46ca823d236a21b44b391c590f222148d351b59072061c6bb511b907235dc11e905d0432374c04382a51ab943b645a8303193e32841be837f227a00c486648b5916a3742868c5f7034122d61828db7107235dc124826d064e361c6e1830306c6037445a8957111243441288d95050e44ea45ac30504da0c9c6c3830301ba21f46db88391aee09246e1831106c643441288d95234e22144b388b507a60e4a86fc6bf0ef9434641c8d770492370c1e989dca19b024c0555091806202ac0478d5d07a60dd60b283c4860b09b41938d871b860c0c1b180dd21220dcc6ca8287060a0dd21bbc62321990dd60ad88391aee359c011911a860b09b418183731b2a0dd41bb8301107235dc64f8ca1046a08fc6e8913d02b6447c18280ab1ace375401a8dcb0a62327c0af854714110c160af906284db0c0c41c8d77236a37441368249047e4342136d1b51ba20c148e38dd5107235dc136802321da359a136d1b51ba220e46bb8305238e375430e8303030e09b44368967110a46d46e8830306c6037489d90df1b8546d618191c5029646d28e3c76b0615437e146828721be357402b8d86a38b0c148e1c76f061546d664f8ca1227a46d2468c91311a1470614e822ea36b037413391b4a37f188435a51bda29a21b21eacdd31b8620e46bb8ca10e8a1d2416f82dd1b9e375c83c81c107aa1fac5c051bb907235dc30a8186a36b0c1418586030c121af2182c303107235dc64f8ca1002e004406f8305046a46ec6db837306ee365411f91b51ba146ee11a8303107235dc64f8ca1047a09246ca8dd106fe46d6055913d895e12fc2d9430581b6359c181830501a60d8c8da8db72376374489e911f1ba944f641c8d77004618740c3887110e6255c4a188b910be44f28ddc0db1ace034c06e91bb02360d6c1ae81eb05b60b846e18d87218a2e828ddc8391aee4354439894310be008c07451b5907235dc06d8d6700460c0c00a836301ba42441b98d951b86437c88d51ad8382361a88fc6290ef5446e41c8d77030e21b44b388852276086c10c8dd10d0e021c1328dd31aba0a945d050df84e20a1c6c381eb035d433610290de8607037418183f507f636dc6eb90cd1b9e446c88f51438c461dea88fc7d71ba9433606e830307f6375c86683090ed61e846ea50cd907235dc30a80dd06060fd46db8dc3219a0c441938d870c7e07048d6886d12ce21e4442911f033e469c0238d950132357288fc879110a066c8d38271052a365437d8dd2a1bf1dfc1b085cb0b0a447c2a14303a36a0c9c6c38dc306560ca418890cd01ba20e46bb8c9f19420c0c18690df0c061dbc6ea861d2286061c0c0801b004e008c0e08dcb1ace373c84e815d02ae108c8dcc4ad0b65450e30488391aee21b44b388792286373c31f81c108fe066c0238271050e35746ca91b7813208ca8a1c86d12ce24f43038603040a19dc380873b0e8a1d3c6e98dd11bae190434182950fd61b42181d1b5064e361c6e1832b06520c4486680dd107235dc00880d301b60c0c6b38023236e37548a187810a5a03b442f894310e642440c35143907235dc300860d0c46061c6e7886d0c7e07044b38879228546de41c8d77004618740c3886d10e6259c4a1887910be03b429685311b9646dc30086251b9e18fc0e09143a286066c1438d94a36f20e46bb8c9f1942109c212909d1b9e18fc0e0819b015243128dad0cd107235dc18483070ed6034c06d8dd51ace1874011818710e6250c42f80e902360d6a866c0dd107235dc11a91b11b2a08f486651b1846a46c4866d0cd1b6d46c641c8d77049246c28d9c23d049236548d8cdd101261a448d151af853a374c6ae86412357011c0d051a7850e0d9c10d82190bee001c0d05143a28608cc00b8099061e35741888047033d450e138829d2285468e1288230a33310d400c40eb8a62103a06ecda1107235dc06e81bb1b0e06e419381d31b9e19340da805b00ba005464f8ca101d60c2a8bfc237010e08648b3c88912ae21c40c340eb8c061db42b5835d0b1619ea06ecda1107235dc075832701ba0d8c8d3827122ce365411b917f233206d40f990911b9e46ac3b091ad10da259c44289212322468c0438dd3055a35728d6c839030235da8d5c8391aee08dc138905b235a359c6e98023055a060c6ae886d010e259c4428218a33320e46bb86070ca219346e98dcf0c2a46b28bfc36300ae46ac6ae876b233237528b3cda101d603748d38271107235dc15483731ba6370c6db824322fe1c04832870f1b9e18840f99166a34f0d8c19388391aee) (q (ReplayFast.packedGroup 6 0x36dc0558249003600d46e88dcb0d22187c117829b04da361c43c81bd21210f564328331095620e46bb8c9f194229dc6ca837306fa0dfc0498db70492374434883d494ef219419888391aee08f41cb8db686eb0f341ba48bd84e20a6c88d8d948663219453b88bd079a0d8c6e184ab01ba36ac41c8d7719420e5c0a58db7072622e44ab8871224e06f40eb8d871b9e0cc48948d5d02de059456e4a77917a219453b81b9079a0d8c8938871072e255c8cd8db694ef22f42558b4501ba36ac41c8d77037a075c6c38dcf0c9a06c40da82df002a0c2c3018676917b370c25580dd1b560f645d848659b8612ac06e8dab1072328445e81b91692084453b8db7079e46cc893886d12ce21e44328bc706ce3654136910d04562e948cb8013001e02641db8331212a2b7a432c1b92366449c4388957117203746d583cf10722d2410884ab174e37445dd88651b292e9e0dc91b3224e21c44ab88b9175236541b38ba697530b9c16d80dd10722d241088dcf095644341158697232e02646e983111aba1c0c14c8ba894ef12ac8ba8a7697771a448864a779b8603746d58dd7117a29dc5a4c1b9095603746d588391aee07bc6c38317218a22ac5a48db71776375c1ed8bde977712ac8ba4b498956431406e8dab062e46cc893886d12ce21e48e2819b1b2a19048c08dd3168f1a5c11648bd9692370c25580dd1b5620e46bb8b47037a075c5dd8d871b9e36548948d5d051a021c82e8db7079e46cc1b38a7b04320d0c4438969117a0dd282ec0dd1b5620e46bb81d71b9e12ac64f8ca122d237443a286210d6e1aec304868f0d1a173485a85b29747182435b4b479692370c25580dd174636545a38db714d6056c8334b47a3660d9c5a34ba3895603746d58ba304da455a5d1c4ab21a62d2406e88391aee21ec4b4892314d6419c06d893b061a375430487610ede1db430e822d19420a6c14e829f1b0e374c270864116c220042fe86c916cd2d266e191b51b6e46cc5a48ba31b2a46ec5ddc4ab01ba36ac41c8d77037a075c6c38dcf0c9a45aa5d1d1b301ba36ac1e784ab107235dc1b38b47037a075c6c38dcf2252357414680870432221c4b488bd17460c441ba4ba3968e0d145dd4b49969246d46db91b301ba36ac6e183cf023612ac0dc82db224e21b4437896712d221e444288ad069e453c18883171b2a361c1b3905d1746374c14686511aba470602b81b6969346d46db91b301ba36ac6e183cf09562f1c1b38d95169206e48ddd12710da21bc4b3896910f222b48a74b4981ba36ac1e784ab23662f1c1b38d95107235dc5a491bb037a08b46c3860522d546ce41c91b31aed46ee1e788391aee2d245e381bd06ce361c14d8d94a36b03746d584ab22ea375c09b893b0f4637528d7c7450c42469e32681ef0ced45d61fc839c915722ac4578967128621e4439819b033217c40008184a2d320e46bb84ab01ba36ac0dc81bd1b0e19348948d5d22d245ac6ca8685010e0a3410e888912ae21c486ad0d5227d45ae14d822b002606ca8b4c8391aee08fc6ca829b22af024c115514f8236370c25580dd1b563284136822b045a004c00780170132182434b830f1aba374c188810d05320d3c84a8ba307462b6a89ac3cd073929de3d48dce8dd71a1c1488087043912ae53b8d870956015c15086eb04a2365411a80dd1b56098c6db912710e2255c45c8dc3079e2192894c2a10c9a07bc8af46eb81ba36ac41c8d770372075c8ab81b2895709446ca8d5d09560a346e144ab84a2365404382631b6e12ac3755127907245d46bb46eb846a20e46bb8dc306ce0864444895710e2060430c82671ba112ae06e8dab107235dc1318db714ee361c37582511b2a08d40eb8dcf0c9a370c1b382191112255c43884ab004e099c6e58dd10c4a1f6c893860a94ef09446ca80dd1b5620e46bb81bd046a29da876c0c900aa15aa84ec0db060d2f7e06e8dab069e1e8c8a790669757021c144821c8dd708d41288d950dd6361c06e8dab107235dc0de8a7784ce374430c82631b6e0604436896710f2221453b8dc2974f03746d583e5072529de18b91a68dd703746d588391aee098c6db82671ba2186434082511b2a08d437581870006370c1e7836722d2087a375c2631b6e08d44368967110a29dc4368967110a098c6db82671ba2181411a8085010e357402b82a103660b841718dc320ba374c3ec86eb226929de340821f06ce370a255c23501ba36ac41c8d77030e05fc30a81bd1b9e2f7c6c343778b861512182d09d0ce90c0e0de8295033509b641c8d770536361c6e181bd2301037606e837704da0fec6eb83051b6e099c3ec8dd084db12ac650826d06060ca406e837720da0fec6eb8353079a0c146db83271b0e370c1888363218a2eac6ca8a772236221c4b488bd078a0f1c0b287eb1aba0a946e94a7794ee2b6c0b98ba70b8e17b25d5c26d064e361c6e190c509563284181832901ba0ddc83683fb1bae0cac1bf87fb225205946ae829d116a2eac34b90eca2532b6c572829f21db1fac6e948b581324702255c0dd06ee0c146db8303107235dc64f8ca1046a092411e8dd11b2a024c348837d06fe0f56117913d05be1aea1bbc3051b6e09b41938d871b860c0c180832b06520c4406e88391aee327c65084ab1ace008c8768d9506fa0dfc45a8377046a09248628dd1012644f4348822f053e) (ReplayFast.packedGroup 6 0xdce6d088391aee2b7c6e8824520ca09640e78dab176e0e741fb875a84a703746d088391aee370c00d8da706da36541b18adf1ba209141b290d51b6d093e6e1801b1b4e0db46ca836301ba368413888391aee361c18e81bb049e35741558dd30c82066c43c896710da2b7c6e88245224d093e06e801b1b4e370c1b28db706da36541b180ad056e1a5c04991a081bb370c138801b1b4e20e46bb80dd1baa18743b1824f06c60db46ca829d05360a7c6ae8d871ba6011c18e8641034221e443d896712d221b444f82fb000a061c0c281bd236236aa127c01b1b4e03746ea8763107235dc30e8271049e36541298d8705460a844328dd31aba021c110888912ae21c4450892505fa00140c385fd047e18e46e891af1b9d094e1278d950036369c06e8dd50ec6370c138831d05f2228c4a1887f1116094c6ae82a51ba61a1c320837284a7021c02390d10441093e00d8da701ba37543b18dc304e20a7414d829f1aba361c6e9831d008e190417c90ef0341037641c8d7701ba093c30686190c2a37446e7874506ea094c863437581ba093c6e1801b1b4e36541b683751aba0a846c383d5063a22244ab826487ab370c00d8da706da20e46bb80dd049e18546e786191ba209c488d83d51b6d09962fa826486eb0dd441c8d7701ba093c30a8dcf0c32374405691af05710dd606e824f0be2370c138801b1b4e0a7c15182a51b2a361c6ae836d063a011c04381a1222a088206ecdc304e2006c6d386810bee21946c3831d01ba374c14f82a506ea36546ae8dd106da011c04386290e6e068443d8969110e086443ec2350d6d037600d8da71b861a0434386831b2a3744129862910fa0d8c1b28db70d6e0b7c06e487d84e221946c385f70036369c6e1831d0d0e365414e8d5d008e068443d8969113e17ec17c486585360a8c5e28d94849f370c00d8da7049e18dc4328311063a0c4c6c38dab054607ac6e986391b9e188c33b82df06b1219631b8dc304e2006c6d388651ba60a7c15182a51b2a361c6ae836d0c7e011c0438dcf0442188c39d888912ae21f40cc81b90ced21962fc8dc304e2006c6d386411b0e0a6c1508d951aba0db404382211112255c132c8a105f1093e6e182710036369c41c8d7704ca37441ba8dd3049e249c4618883111e22146ca829d053635746c38047063a06821bacdc304e2006c6d388391aee0a7c15182a51b2a361c6ae8885063a011c444883f0341093e1328dd11b8609c400d8da7107235dc1ba896910de221c44f88851b2a0a7414d8d5d1b0e011c18e81a110fa255c4a088651bae2d241b183651b6e0fe4127839c9693006c6d38dc30536361c18e88391aee2d241248db7220e44fa5a4c01b1b4e370c14d8d87063a20e46bb88bd85ee00140c3488586da08fc89d437584ca37446e18271127e0dd46eb88658fd61c14368437590f6370c41c8d7706ea373c311874f10ca36ac18191a71b0d21963a78623040a19dc29fc6070ef50dd649f82651ba209c441c8d7719421c0c36887e906ea36dc4428027004617f46e58d670ec214fa1bac3f910660dd430190de86eb1afc3c142659b8609c400d8da722da18a41ba8dcf110a36dc1328b491b2a0db445e8d8705460a846e98d5d010e08844438969127e2d2c4324ba58fd61c2c3684b4b9b8609c438087490da21fac6eb48bd9b86006c6d383751b9e45b413888391aee0c740e088bd03352d266e182710036369c41c8d77053a0a6c14f86911aba361c6e986b7008e0c740e087010e9211fc6eb8b4590fa1fac4ab89410da122166e1801b1b4e20e46bb8885047a365414e829b1aba361c023831d038211fc45ed1bd03090dd68b68dc304e2006c6d388391aee1d145a28db706ca221411e8d95053a0a6c6ae8d87008e0c740d0887910fa259c4ab886d117e08d40c2837503720bc2442c01b1b4e20e46bb8dc306ca09c40c3886d12ce21e4442821b117a36546c3829d063a46ac6ae4b458e8a18a413288658d6e12ae304877a87ab09943a286290d6e1a3435d8c9f1942056489e43738342001c110426d86220d6212dc87110fa060c000819881bb096c1ce401b9b8612ac13883731b0e0f54136886d12ce221443c80dd1b5620e46bb801b1b42073c18b9181033606646ca85f7232512ae06e8dab107235dc00d8da1039e0dcc10584ab21562d2a255c8651b850dce1b98dc287ab006c6d088391aee090c86e8db686e703746d5801b1b420f5c1b988391aee073c255827107aa36541548adf1ba2419430c824505962b740c04adf8d22024c8c743d5895609c406e8dab003636841eb88391aee073c11b83d4895703746d5801b1b420f5c41c8d77039e21942558d9490cb03746d5801b1b420f5c432809306e603746d588391aee006c6d081cf04561bec11982350d2241948cf826c95bb4574437486586e6006c6d082830502456a1b9c0dd1b5620e46bb801b1b420d8c6e183d710ca36541b98db7048646741364303862e19041814a778c9a4702432c0dd1b56006c6d08dc307ae20e46bb81cf095708dc13a83d584da21bc4b4889505910cc631486bc84db03746d588391aee006c6d081cf224d027604e85b280370f5443283311b86037441c8d77193e32840a5826d1b6e092411e8dd11b2a0dfc89e801a84db36ac0ad9067026e0f64546401b90ca0cc425580dd1b5620e46bb83730126)))) (q (q (ReplayFast.packedGroup 6 0x175c2f645e98bae17a22f3c5d70bcd151e29385468a87149c2a144df8bb2137a2f7c5d70bdd13862ec84e089bb176426e44e38bb2138a272c5d909c920062ed88008ff3176c3fc47fd8bb61ff26bbc8391aed05b62ee816c82d317740b447fb8bb61fea3ffc5db0ffd45ee2c3917aa1d3093487450778b0e41da839c5dd20e5479e00c8b49020e04e28f2c5c70bd7175c2c385eaa3c7171c2eb85870a2a17a20b7c5dd02dd41a62ee9068a3c316740b051df8c56369a8eec01501f505ae2ee816aa3b743743d851d38bb6474a8ecc02900f5475e311877923ab181c33b51d3822a41a28e8c103064922763c9889ca39f15a409d51c98bb210c42b5519d88c615aa8bdc5d7239123368bd88cc91b3467446c51cd92ea239e48f88e6a39723f44ba4dd58bae37528e4c5c50a1e17a28e2c3450f121ec28e0c96d0fc121c62eb8870a377256c3d651b592be23628d9c7b512b225de4bc85d312ee1fc2459c7c30ba60ed43c687f0913f227c45951b18f121ed212dc5dd04b514d62918534a357175c2f551a98cc219945e651a7885611628d0c72f233f25748cec95f129521060058913108109962ed82649b9710c46e5518f8f6a1b0c8c7896091fb247c47e519b8bae16242f54d8d9bb635f40e08d8c91d325e44745197858e279a8c9c3bf230146465d889468a83149c2a047258a4e1c928c7c72d129b253c4a65181832e0c928b5c7b112db45ac4b6517fa24e1ec28bac48d0b6545b624085b291ef16fc47b516b92de256a19bc29b066b0cd42b4833691ef1eec3c385230ae61ddc47b5169905210028aec0f722b704342c2813aa29f16742cf8384a27f148c3bb853691471774451513589ae033a47bc53711ee23f44b7891f12b625ec4ba87ad0fde1c0c3ee5127a10a256a88dc7871109439629390e4a22b25bc459510d8a46102c29950f18f762ea2877c029015522964bc88a4a1c717740849068975b172c5d646ed8dda435286fc08f003143765d88958920325e44808550a1ab1e3c3c9860aa1a3176c6d585690ff5431e29390e2918f175c28a85870bcd231646388c4a18b0e2c0718160a18725fc476c94f11d942ae2be865f0f690c0684b8300a1230e5c1fe506d828a327a833c57709f6178a5d3c5290b650c061c2838706022e9a832c64d0cf1417683180189baf02ec00c4dd58b8a144c2f34dd38bba41b21bbc52706ed372e37284dc9b87176c3fd85b102d136ae2ed90689b4f1f1c3e2860a9b430a447cc4d958bb61f2440045458a4e15122a0c4130a81361e31086b6923b149c2a04083923e2472040c081001a020a6b3c6470c4243c2378c6ed0de2182a6aec7bf071a1f82650c6d90dbe182a64fc5dd022a05a25efc5c702c122a646388a8978f227c47b4bc58d2208ba5ddc915176325e44bb4bad81ee05825d4c5d30f1a0f043f84ba78452182a19ec1ad06792d2e3c683ab11092d2607a80f10031249e218847c924b25bc4b648f991f21f844af897091af116c45ec8f712de235a45bc95f11f1228e08a906c910b174c3dd880b110a1fc4450c96d113f25bc4bd489d8c8e1fe2445c91d123e258a443c10d0f2a0ce2442c80b10f31eec3f04871821241b235fc5d70d7d053e0a7816890cb009c0c147638b06172c2a147258b92104c2a1437b81260de615490c286eb019c1b9c87912ce212a198c6550ca615aa17ec6970ded09963e4825b8f2a1fea127c6551759037e30480df06190376302801b80a206ca002c01b1b4e20e46bb8c9f194203746d0824f000a08d411b8245048636546e88db70d222b7c1bc837b227a056c6b3802301ae096c132818510da259c44e82fd0ec60cc46ea42659942327c06e8da1107235dc00282451ba208dc6ca82431b6e08d4348837915be0dec89e860d0d79096e06e8da1107235dc00282451ba2074c6e782351942327c11b8d95048636dc348837915be0dec89e86210d7909661ef87250595001606e8da11b860f7412780dd1b42370c138801b1b4e20e46bb80051aba09646c382ad054e374c6ca86870436221c4b4889505920b3c0dc81d30e02219212cc31d03760b2444b895704ca096a002c0dd1b42370c138801b1b4e20e46bb80051b0e0c740dd8047059244b40cc400586e60dd46d582591bae21c44ab800490e3093c06e8da104e220e46bb8889112e46a416482cf1b2a06e40e98701055221966e790650bf719342fac6210ced001612780dd1b42006c6d388391aee21c4450912703a6373c3268005224e06e400d8da7107235dc31186770e82374430c8359062222f21bac0dd1b4209c441c8d77039e0b2456e912684b3093c06e8da11b8609c400d8da7107235dc1ba8dd30552365404391911112221c4ab896910e2228444a8259000b375430e8763030e001417e43758e261fac16788971126255c4b38871114224f41ea8187000a0bf42fd85f90da10dce12783731b6e0dd444a8969116e0e4a1eac5f10be61b421bac24f01ba368413888391aee0b2416781b90376074c3808d871b9e193433b860d0c4218948328dcb0552009c8bf8d9486e7093c4eb839513fd096606e8da104e220e46bb82c9059e06e40dd81d30e021c4c6c38dcf1ba61944129c6230ced093e6e1801b1b4e0db46ca824f05520d946db836301ba368413888391aee2b7c12c8dd120ca0914129886f12d222541b991350595) (ReplayFast.packedGroup 6 0x3fc50189fd0f12111a7b4c3b1042e3da2973c6a90fc54aae95e8357255636aa95ed2a325794b962bf8a94a5c71ddc61c4c41900a205c62052e1846e09141218f56a5bf08f411f8f968233036408c51dd801a477296ec03725b718c40c94be1a5b22ba657483c307722c3a574cae907762f8296cd27f076a0f04575527f877a0ec41df8b2291ff197c5014549801e005c07d45398af24b62223c5230a7223d447f9085120221244ad8129088e1eca29cc5230a9214e496d812910c62124480896524fd4b6e2218451120225643d94bbb9776178a96cc5730afe2b0296bc46d08be15aa96ac64b0c9215aa8fac5bd094a47d429b52d382e62632968c23712694b3e11e82431e7525de4bb85e2a59b18b41358192a5974b2c410880f18854b2e61f880d18814a9e3c392a6a57b038c19f8a0f14121e1c95652bb8cbe309a912d2bd25760d4419f92248a6b102c29a52c9a39621e2912c0e3244a4b1e2df8a08a44b28242b992c70f0e4892963c573254e4892962c2e105b60dba961cc39160e05cc54a52c18f76476c3f852bf8f62222e44585e2a44b1ddc91252bd86ae0e5c3b180db25511db63b6905aa577200c1ab83970296100c17082db006203ec00b80db25730e141b78380a56f102c25152b5810e09dc10c52b38a1a17b25e2c25d17894ac61118386a55f0fdc8d548a99152260a956c5730eee16fc91252ab821e4aa601880faa54f1e2460952a58a2617b2951c805141d47862d891e0a54346ac2ad8168a53f41ac94ed0dd11654a6e8898894a4df01e41aa810d21111d8e0a5926e8833106407c8762a533211c35552978dce1ffa94ac6e70ff925de4bb8914a5271ddc3d85291801e01f2947c0990031462604c9188a51b17f4464528b8e96179a944c7c307721fc2943c093045d4a1602891d8a5070b9c1ff52818dce41e293fc4410f6549f62ab84dca4f71b943ff52798de61ffa93bc56902dd49d66d387f8a4e71e1c3d852718d16182a937c7c9070949b615186f8a4d70d3433087b6a4d3369c3fd5267801a06d2932c18724c7234c43b52618b12497292fc62b084510ee21d856aa4bb171c8d5525b8a6647d425344a38b7a128c8fa85329303239c4c052598f7e230a927c90d236a240c3da845901fa0cfc927525791be258a92ac90312f914fe311853f20dd494e3b4877aa4a3042c03f524f80c204fa926c43109b9492e086813ea49301bc0858138a48f01e409b52458286120c46152438ab215a409c5241806a108291fc03512f318bc21240c1885625e205dc0bb0182006291ec5cd2116058237ec5070df947be3c691eea477123427252398c66109a91bc10902d948d62b4813ea467042409f52318b2a1292917c10b23cd48b62af85b2a4570144106522988121dc448e52278aca139246bc40b0b7a235c29a5225a2fe14da911c6c10fdd488601a8422a43f1dbc82d521da3961f72861c4c921861fba90dc08f015548662b48168a3ff142c8ff52178b8e161c2f45215805e01f2909c79510014846026807ca41f20543dd920b8f0e482a906c7c90ff5482e36187eea413130401a8424a40f089c1c3495fa0c602aa36dc58112bd124624886db09b92486341860f0cce1aac490892aa3f71e1c3dd890311be25f44b8896323f548163dd87870fdd2ea65d490dd20d5116e22d9203917a14ca900c0290156004c03e44d98d26136424a51b1868e46c28ffc43109bd132e21584caa3fb00bc210495d8c521ada08bc11712b947ee3f787ad0fba1b0432c869f0eb147e63dd87dca3ef12848fac8e511f547ce0878018a3e31e1c8f7c7bb0fe147b63178422a3d7449c2994783891a13723bec7830c061df28cbc5c70bd1464e0c18add05a544ae30a8182a10f16dc40b87770bc6421c29b50b1920223d2857c651036d428634986f8a12b1f0c3f8508f8f2a1fea846c6250845069e0d3912a974b2e943d64dcb902e1ddc8354ba58a9a11524bcc483099125be0d18334883f189420f4969805600bc2a14967822e014c2b5495f8b86179a4aec1110031255e2ee909492ab1e348c948f7901a23da4a9c6391749253e2ec908c928b00cc84749438a16372a49ec2c1232d24d630f8864926307148504923854a42ba48fc1cd216114e629185388997174426545378a4614da299c5230a65178e2e785e28fe3174c3f841678baa059a3f7c5d30fdd13362e884cc899317442644909923e242246fc91f11bd237648f88dc909f255c427490b92d2242a41dc9691075232e4b488ca90df25a4437492192d224d2472c94f11c9240e4af8902921b257c4ae490792de2432482c96f1209238e4b788e2912325bc448476592f21d92461c979120d22c64bc88b08917230c245491391862512488c8c3126123ce46188f291a7230c46948f1922623c242ec91310b9214648988509183250c46048af928622ba42fc94310bd17f64b385fc921f259c49e48bb92ce22ea42ac96710a91d964a98764921b25543b245fd924217f2485c9230bf9165e4878596921324442cb49079216165a482c90d0b2d15464838550920724142a848df92121542422c9030aa1122e46f848a8017211400550678b9e419a2a0c5830b9215028f4c10902d11fce2e987f2a0d71e24835489d8bb622720a7c5dd029d1d8e29387628973009425c50798bb641e2841c5d92105038629580e08bdb)) (q (ReplayFast.packedGroup 6 0x222c3da4f6980ea01bc00c4e77839a39da582c1f903152a4e316818c92cb170c2c091aa90c719243cc4849933a13e44ca40bda57a02f454992448af71ff43ff87931b4d02f61a889fd254a269c005930f0b9602f448a89191762243483587710a8a03cc07c8145160904a67b489ea817b2a4c50593090af6002c05e841314062a4c50585bb001610745498a0b0bc6139c2778a07091a41a42b3810f02264c1426f40bd9526282c2bd80bd260e281205ec103017a002c9878a93141615ec19f8a05140616e42f184e709d613e45038a0d086219cc23e80610252038c8ef40bd9526282c005930f0b9615ec43188491762259483587710a8a03e4079930d140a044c2dc80190bc6139c2758a07017a4bca987c55b20d142563c39094a6134a9400583510b964c242a1891d01f203cc3b889fd134e41ac0a2895917622c16582930d9b56374c50788b313fd4c2e2dc84f90bc54c26952855b20d2269a983c5b909ea178a061c0c3260b02f400c53038a2e4c063af84d70ead4bfe30086f8a5fb172c48e52fb8d4a2ece3518bb2a54b2a4c9528a0aa1bf172c95550ab8de641e2549c00b0b02170c8d5882d141a002c2c085c3235620ac5498a0e985f4634834814501f22c1608990df02d52a4e00586bf067e0d5c2e1858123560d444fe8a930a12200c3dd878d140642ac4ac8bb10fde43c436289a71bae27aa549c5810b8646ac40186bf09ce4bec501917b160a25ec4be88e3121a4bf45498c2f20d617043518771123a102425352fd940a48a62e09228a5f71e34855895917622c12907c59509912c163c687bb241e43c43f88b05077e375c5ee52298f761a8c2c085c32356200c35f84e70906483c4bd88e3124a128491487dc9303120c36184a513021fba97cc76b223d375e8c691df20d205140b580f90226375a97bc77b0c5e150a97ac59d0b3e0e1a979c5670226137c249c49300311c962c18724a5e3160c23e52ef8c0a19d2966c031006a150a90fc387243e0e02946c0e70c42083a849d18d02da05ac0899092a44b43543ff51df8b9641a48c681450ab6044c0b58543011e00d400c40e780664b32005c00b01ce282a6e5c7bf0fc121a604780cc8ddb369c262c7fb0dda1ff2073c817141216dc07392bd06a2131495e81730af6178c83384f909e628145038a032102269c06180bd014e4a82242c4a5094e1214946840e8a9f0e5c20140e794124af41a880e7098b24644868dcb13f904763e488290ff5039e5068777257a05cc2bd85b70bc6139c3be8351067e0b9c0738533210a256c83587b10f6e2bec3c287870cb2304c41487ff207e43443af86df23bd039e3bb877d244a0cfc07392ad1ce6153c26240e78eee4af42bd85b70bc61df40dc80e7023a048426288691bca184c22481f103fa3cac779863f030a4bb633391fb922221da262c2e7257a05cc2bd9225067e0fdc41489a70eee16dc2f185230b9e41a40a292eb0ace05842cd8a0f09ce1e1c3dd91fb0f6225644ad8bb1124a1fbc3ee86c1098a127426e8c2ea5d705142e68160a57b0d5c4c652a586ae4b4a950d18d0031496e0a8816aa4af156c2b3847aa43346f40ce51f38c121dfa8c6c14d021e05a2814d26308193d9e0878dd29b871ec44b687e6991705140b04c438cce019c618c851125d2ffe26b851a96170c2c1c24a998b5a1ff252cc11323e5237e35d9058914f15cc2be8ab2894720ac2514869a0aa04841048de490770b8435d47b399161b1c5ff44a3888e46ac2ac855b1b85122e92b87b4885f201421744478b3e167490c87fa885f205452b442d8b8a4a92192cc430cbe30b2191c7bf0d461f8a072c5870a2a17ba005d225067e4af43c48a090ae64bb40058803105603944ac929281cb2ec44598a0e80170d5c91292a1257a28241a892ed0372002c3be80e507ea171c2f584972482280c2b98777081617b4273925b207e3ea425190290e3e0ecc58592b3160903962e385eb092e49042e385ed09ce17ac2b98a0308161ddc802903f0fb2496a005d2ed0ae61e2419f877d0016200c415882d0b7e1ddc3df87b112b2256c5d8892511661f746218c310d4a02a45dc400ba542171c19f8a590eee04142ea85c70bda15cc2918789067e03940058a91254a141454c8a93102a10ac8c640e58bd6280a005c3b3028604142ea85c70ae6148c3c492ab067e111c07380e5085a256447a87b30cb619742df87bf0a661104422890311be44544828869114e059c1918325008e022417a800b10763d9c327442d8766050c08285d50a46171c19f8867114a24040b38325085610b421788b10a464aac2df87bf11860224005883b09163d9e43d86810d1206741b88271071605840a482331ecd29662f585ed0ae6148c3c48a5916022c0c3bb8103254a14148548b0525d617442159256a5db171c95589fea5d3051c24a85b2a587051c0b052a18b8e05140b083f725414af61a889fca557052c1cb8160a4b716f4205925aa44b48949558351257a2bec1a88357257a285c0b98a88a57b0d5c95580e325861e2419f92ad248b205c5054909921225d2912d2bd10560d5c2e392ab244a038c1a8833f235615b42f592ed25664a9450489a70b7e1ddc29b88f50a4617549748a8b15262a443df9244a5db28242df87770a6e42144ad92eb21524ba4547865f15314bae3db87b3102a1e2460852e98baa) (q (ReplayFast.packedGroup 6 0x3ce2070c10701c13e7e2a985610275394e2ac91ce87a7394c1ee83d31f223e6c2988e509ca74f5c1f48fa31ca614c47cf53d79cbe3fbc2988ff89f1b3e341f283eb1f393e367c683e91fa14f5621a805ea6c30e8c9b053d388fa11dc3128426a7a3172c2c293c8a79f01349e6c02900fd480e505918f82ea269a524c58b1e0203dc2338138920b13e42768a488f5f148c2de890488ab1e1c8c7406da4061152035c06b000201b22a5c7af0a961eda8f5c5bd0ae647aa862c78906821ddc86251eb8cbe102c8f587b6a75f050c92c4f258ae63c9250ac0bf210524262ea8a11142a28649d787bf0286120c48453cb821601c409c53c99e024f0c31792cd08454f1e113822301554f0e07b90c6a3e718048f951db8eee15cc3c383af278647c41f291daa78b1e543c7830aa7871e1c2de8777110943162b98dc3218a4ab29e0c5870a1217a29dfc5c1081645fa9dec5570bd142b62a287e70ee210243db90ad08a914d62de853481b3044c06c8018a777198432f8a70a6c30e7c1d28b14a66b26140ba899aa5e7074c9b052df838e4cd2191c5c1064549ae2bf926a8137166c04d48d78ae2235a96cc61525e546c611b92de95d32ba43f492d88ecb15fc8d845258a4a1d929dac81127694a762db929ca50b07b49424fa18c8e3e82608c651182104660278118a62f1a5c98b4b05805a2c12453c57f114d250e2ed8942a773174c47b53b78212374a3f3c5810fcd4ed63e183a50fe14ca61a9810d26511fc63c387f08927138c270843909254ece83384fb1236253439753b18f261e3c6d38ca10ff944662939118a2ff1ddc8bf853289b316cc04dc09b09b145ae3c3916b10f14ebe1c6832291f315bc2df8777102e23e429b53ad872e1d8a952c97b124a1f724c0c4ed13013c062e58f00a43b16042e1891c9b1b205482c4d899b1236340e681d91d053c963bb921c9cff07e40c74da38a7a15aa6c4cddb1e4a06fc7724d838b724a92498cd831b4624c473f81d11b114eae92b9088a7530b5c1ff53a7a63a09ba9d1c2e5080d4cde3ca9336a62b3e4470b82771ea13c062c293149b47360c6d18ea3037e3c029d0c5cb0a854cde086856aa347024c8d148d989e2469c46c872ea53b15bc2f1521d8b7e487429b47e78b86150a3efc7df0b1e1f9a93fc9e3015e2752843c579210d45ce04c8697266d33ae2bf929d2361338e21284c0996b338c8b98ceb048632d28b9c2392745338e6838cb9047a338a691c6230cf534560068d0f802602aa668d3a119a2090c1248d1499a332e41238cd09a1700d43159172998b331469182431a151b8e6878cca8dbb1b8c36e860a9a9b0e3c4c74be5944e0ecc50d4be18bb617745f08be51a9a49fc1db8c4aa74b19340f18627031e00340d94d4d8bb617745f2927f17c22c5266ccd4d1a82092466c4bc581262f12999c69d0c1534a602393329933014403d4c95992a3262687cd0f048634a29d1c23719854e8669a8d07048a330a9cfc1f30eb14e7632681b0a737189c100802d031d4e260fa9388a733019c9cbc85110e94e56103875105e133362638a4a994716942d192b0992b325465181d1199932560e98c94a727193468853918ca206d2688c7410be9326665c8c9903b234429c7c64d03694e36028804d05654e2e0508018964b2cac2058b24a713193402881b4a70f1a1410e4c9583be325285fd0bf0dd54e1632881b0a707015c0d74beb8d061aaa5f2c5db0bba2f8457c8beb17c94e062639074a6ff330c68381bb19bd4df6015807ea6f701440d753798c9a06ca5a9c6c50d862d4a9bbcb550d9a2e429bac9090fc94dce8de935a961f0ebc1d583a5161d4dc65a986c517254dbe0219354a6db19440d9536b912a0b329b4c043033d4d9e2298666a6cb17642ee808f26894d8e343821ca6c31854387863925da06029afc70f26bb18e4333535b808e0a5c9aa4beb87662faa483c90710894d66172882ea6af049c03253558c8206729a9c08725352f862ed85dd17c14d4604780caa69f019c9a6c84f112d4d2e0ce93498cce4d1e4888882a68b013406553439342273c0b989869d9f19448af4dc59d9e075c0ea8dc49d9f3b3c0f08d74823304ac08c534181320a9c117533f803e060a99ec05d00ae137a99dd0d90d554ce623390fca5371a1c13c82cd2536087299ac04726694cde155822ea66b18fc999c27d059a44b40ce53318be217dc355532f80ce4cb64698852a6571e1c3f7c80d0fdd4ca62c4813aa64f15a43fd53258d161ad2991c6e1086e13728f8c80523e14c862358625005e109298fc5bb0bc54c760498232a63700bc312846b08454c6617282d70ded4c5e14f822ea62b03dc2a14f059e0a3ad473f81c91af13c1678281bd03aa3622782cdad037e3c12989c43d0ce939de5b2865f16bd360e6c181d3038e077c6b54d839cee07640e08d829cef39dc6b75311a6223d5476182371f294c46988823904863a42988cea3047a3cca986c697250d4c268d489baa60f005c185530582ca2b32979c1c103014a962bc84f925493dee7bd823d1dd14af60e081c71d393e8639885f49d3f3a7c7d08ed1048e3af27d0c243048a3fd274fce9f1f4209247c752a590424afa608c2a90361288e5ac86611821263e511898f02e626aa922c00b06b941ae05e835c95cf0ecc1d88ae69d2f3a5c776823b1d51222e14f8b468f6b) (ReplayFast.packedGroup 6 0x2a160ad896510561afc07c8527092e228427386a30b820ff415d82e105b602aca03808f0f721f744ba897311ce2534252872f0906197c5dc92a507862e845ee907f17b52a0e54193c115092ee65dc8c3720fe30b2a23c6bb285b0b841fe53a395360d1c6095309a0b25104201516d85c2101a7f5c25d070d38ce31086751247181435a48a1a2da38cca0288a122da058ca1994471c664c2419f85c701c615249d185ed235615647f584030ffe40dc491942ca74722848b68163286638cc19f80e310563faa719c1632866171c416916d2566511c55881630a92477481b80cb2859384e16b83fc9143058ca1988a10736283460dc82d274522868b6944702c650cc0718e1328b2306c4508bcb90561002450d16d1c2650148b6803101f6058ca1980e3288e45b47099459183600c406d8bca8f5f17043d7877717a631944508c8e9837125c35d85c1072e306ca0289750f5e23f4415913f20b21aa45e94e13a88e058ca1985c7105a4acc2f6815b080e0b7c3a587511c2638cc3d290190fb6414a719c163019e4164a268e32a88f45b43be4a9d94ea0d1454e4feb94ae1e1c528d2ad14a12f5e2ac855b06712f2e24b87af219a0e023d7c5c10baa511c7f586a917ae2f2c0a187ae9fd7511c7928c8f18ca0eec9524e1382c6033c7f58e13289b1aa493f544597ca125ca03c5c70bae257a255c601095545b60b1943312ca3cfe4168a0c9ce739cc88f4d4f8b8e175c0ab916d09492f963b487cf0c02494a53dd4451a9e513453d945c94232f941dd83c1142129ee53d800b067e171c79f81610b624aac1ae908f280d507e026807aa80f2ac435185c10baa507c2bf8a0f1ce31e1c3dd87b09cdf39bc0908de094f73cfc35185c7255629ec24b94071056101ca208e70a80f29ec558849728b64aeea2083fca54b1eec9524f3f8d46171c9558a7b092e0e6c35d8f3f00164abc1fb858720b219f43bb92bb20a53cfe3518f3f105639c67f58e7120b2048c3bb8a949e7f517c3bb8c3d176a305ca038f3ea8bf1a8ca2dc5d528b6507a847c82b211d4c2600585c7092e0e6c95783f7280a1aec2c390590cfa1aa498490548f5f0eec5eb87af17a5517653d8a0ca8b739bc0918fe8a8b315cc2bf8ac298b31e2462c4b798f7e1eec5bc537192ea25cc473894d094a1cac2419370a8af3b8c0ea8dd8a8ab3f9475b81d91b5d35a609181271ad1514e0918e66a8a33f540b28e0e82230cd419d81110619513e97a92aa91bf0e6c97188dea89b51143be4a4f82c6263c09187bf1e4a293aa25c251219951263178035084d51166a7858106ee1f9c35f84e712ca20ac86f9444a39b170425391cd0fb9511e3df87bb18d55116204877114f6170450686a3094e23944b987dd0f7e1eec60e54438f2a1ffa952d2a523e1510613386baa87b15542d954178bb6434c04985b30f8e08c29d7c6290c56151a739c6030c121ad272ece5d024236ba6a7c163286529f653e838f154529ee0b1943323c620b44b285c70bda139c95592b30efa2ac47398d4f14f6002c0408de50242263253dcab1080e0b9453d4d4f82c650cc41689650efa478c2e392b3255617b42738ab11ce646ac2ac88a70b820e2c1cd8a7b067e002c8b59037010205946f28e330242033c94b899e95631ddc5044a7b8efa229c2e08d4f1ce63fb4091943d12d625d447388fd1562120c886941714f544362ea93ae95632af48868ab0a87f20a494047b1a7ca1ec2a1eca8b25ce29e2a1dc63103214ffe2e590e527fd1de631487789e773d7479d82431d3150e621c84e4a86f172c2d95435960a3b2aa19d421141522861dd88a0a86320a4201542f84460ac297bc5cb218f4bdc863542d82ca38caa15c0c5003150a627a8992a84f166c2d78160a84b0854014922ba4560852a11c05100f9508696989a691f3048c47c541f95162a5454d81430f7e0eec3d7c7af12f647c2a0ec77718194b9e3df92e6a1cf1564873522ba45601f2450d1f10f76228497353dfa7be3dd2a0dc3bb21294b9e1c792e6a3f31ddc35491f8a8330b7c20154178d52129262cc78718b103660a2906902d6023c06c5415815a1392a09c0f71e0216145d6803527ae4f2c845541180520ff419d940f83da500e028807e8f5f249484285c10ae61ddc29994030f5d4fde9fb89b6a81b18c43bd540b87020c9c158540989c21394218851ea80f25ac1dd8bb123e1306e1c583970736306c2e087bf0fc61aa45db54058eee30eaa01c49b0fb9500612a9100a7ff43f42a353fd89ea28f29fdc771278716149e153f9842e0dc29fbca5502e626729fac0f727ae25a409c53f392da152a8f5c77723d54fc61a58a8ea7df197c33089c6a6c30ea41d18c4a961f2c3c9b08b22a7db003400780c8a7d7161c2848926a7d30b1c16289baa463163c91853db81e603e400c507f8d4e41ec83f84810d8212949ed88e712a14f9e3d693e592da1f729f1c66b0cde369a954d2a902c13cd675291b11e694f867bf901d047a3bb2958c7c91c053ef63bb8c209e7f0e3c1914e0382960e649584df39c3a37cc11e8e0286d33cfc7b28fbd06d23fd279fd3e11eae0d9479f53e186da0d9c7dc53df9e961e947bf53dd846218040c952e9802e14ac97453db8d4e1caa9ecc2a310014f5e780858523da4f0a917c55b245d473e14d833a9d2f3a5c8e78245046e3dfa8e7cfb3047e))))) (q (q (q (ReplayFast.packedGroup 6 0x20b441585c70b1217a42eb849706a604348ae9329027e1df407a8c63072e052c848944128960e041c385a90b5a1f347158e5d278201c4230856b0f2e0ccc84c8e7128960b5c90d82b89ce349844168e0d05d539769e7937d0a32504400980530f2e02ac98c84e49c570e5c1a990912896052c1c3915d021a49bc0fc82072482504431a8797212d318e99480f501e2038c1a9915d021a162409f85c70bd24984416882b0baa125c7158e5d172a014403f84711c1a1aec17587af0542353c97d866118c53976994815b1c5f0d4c1fe4e2b8b124ca40ad80f1021a0d4c09f83fd03da2e52708c0e30f5e38360508b489a9f2d8c47b8b6698c740bc0b28e28970b197c3308b8511ee2e1a623c65f064a23dc6134c37801a02aa5f2c08f17312f7686e91c497b70ecc8194bb984be2c125ccc04d01912e5619d83350f220c325bcc3f728252dde07b8f0106ae04dc03c802f27ad2dd6005916c96df00ec91c4b618cc22d3a2cbc9030b2d2d3e3c387c3077646ca560c6010c0a19da551c03703212a86238867c953b197c8174a878c02180c3e74a858b96151c87293af24412a0e0d781b100b60cc253ed01d1f66090c7764a7b8b020ddc8f687e694a73f4c0b28e0c949f119c4b4842292e718bc91048b9813e08ca450c43522311ec61218eee8d6b40c40b28e2a899f0e6c35d43939ad2397215ec2bd07262ac2253ca9d069a0d1c5b7448587760f046234393857a1dc453d88a10d461c042e083cd092e149c2e580f91416175c4b286bf243a20ac27384090fba12141b183970296129c47189490f62451c267872f0d1e3b8c8098243072622e486b90eb037607447918dd908ce508a347c68f0c5616cc3e686b48f631a8c2e08771243a102435f84e7094e238c4a484970e0202f43d889730f4a1cbc15d83fc92e702f4351849707fa0b84055808f28a11ec63ee86bb288209ac4b98214890b125c07c86bf0ee248743ee89651056172c45086a3090a451c52784cf1dc626fc3d88fe507f63eb481781d102ca3764a0f8e288f63259441587b0899f19849f793c1099d293e24b85d70b96149c3808bb8899f2d9c9148b60890b125c07c86bf0ee248743ee8965105622843518701017a121426787a50f6125ce3ee933908ce48aa3d8c771243a40bc3d88a8b07762a6a3eec46521191ec60938a0f13fe0eec817931b1b8d133e24b816311421c042e580f9017a1214351815b07fa0b6ca2880cf2782280c211865f0c4a3f92242c6bb0736511a15eca7b11421a8c38085c1092e0af424289730efa1f7426783970f6220ac98447b1867e038c2ea8a4f0f0e1eec47b92e50f61293e5298573227e42144e9899f12b649aa267c77d12e6171c4508701099e20ac2f5867d27de4152267c5c101c6228435187dd067e133c2ea87870f7623dc95283bb0f6215fc55047dd8efa25cc45086a301c617042ea849702b629f482c8fe910561f740188a4f11ee4a941e1816507fa38bc047941f0156378416b8127150d293e2e3814b01c6293c79292a90f72036c1c247dd8d4617042ea87dc94fb125c450870102b64aea527cb99069a2b123eec7dd11ee4a941dd8aa1069a2dd24b9c49702b600c4005854907fa0b8405548e585b60ff23eec6a3099d14e62b9913e899f289c3df8f2514a5121615e8a7b11421a8c38080e30b82133c24287dd0f7e14e40a588e5072e4164417876301b6057495448e58b8229ec07188a1057a133c35187dd0f7e14e40a587b90e02125c35d839b1fd514e629c8c6315462ddc89f912724d51f7679287dd15822e544b8890d24d5237e3df8f24907718844918d108fbf052c292c7c9070d133e15e8a7b11421a8c38080e30b82125c24284cf105e149435d87df203a002c7f4816307fa40cc16d81651c5e20ec0a587c9070e026498b80c91002015c3ca8f29062e285a41dca4f14f91f7e29c838b0fbe25d447e913f18711496005839b2859133e00588df080e20ec82c4485857a1df2179c369131d0af653d88a10d4617042e580f9141616044b2882b05e60cfc95783fb090a149415e921d1f6640cc8a381651dda38bca0f8de103a2261c4e9857f1ce10af61ae833f0d7e139c2eb80f301f2172c2938497095650ec472814b057a02841378117278e25cc3dc83850b660cac24a84cf214525ce35185c10fba25d44b888e7121a12942a584830cbe19844e98787254a0f0c3d8857f15050af619f86a30b82125ca0387b90fba25c4486854b0cc226ec86680ab07023cd40478327057a0abc4de48e5a87612ac2eb849717ca5114050826f263a055c00c81ab0b66125426984d1056d149605e82f2890b172c2eb852717b50bce07c88a10d462a145ee82f3243a3fa48a38eed20660594717941f1bc2049c0ea8a6a85e72f7429385cb12ca20ac35f84e7150a056c45086a30b820ff415d88e502960bcc16b8251070e1ee43ee8973129a1cac397865f0cc24dc49e08b4f0d8a2e1a179c2bb01f250ec35f84e70a4e14b435185c1092e501c86680ab0f72494c1c08013011e1f748e6860d05e601eca28896b12ea25cc83088e7129a1cac39786390cbe1e7c292848491cb0aec27388a10d4617045f28d4f11c623944a489730e5e1f743308b7897bb149c2e585d711422f6e38084971ce648745dcc62b0d1e1ad434681570b652e867ec81651c211a3e315868f0d69) (ReplayFast.packedGroup 6 0x122e0b881750baa28144c6917b0b8a16248cd8a030bd2209c2be84e70a0a2834503865f085639c450485230a9603f408689fd0f120d04245454b8eee16fc215857d11b6152c19f813b027e038c0308539117a116246dc5bf0afa256c4b0908511b614e48d380e300c204e2738c5890bd2139c2be80f7215a0cfc1a0915b13f938ae2ae85b29a9f104c23c4d218b7e35725d0cba118fe19945c64ba18cc2197c5c14a1f8b8a14149de8782938714142f449098b1217a247dc41b243901de20c807727b5237e3be85ad0b3a494c20d862909811ede489887689db15e495f4417840a19f21c6c827085905d60ba807486ef13dc47d412b86820d2c54440759416171c6a78589092e01d49e4812a80eb01d46a78a0b0b12171c2f485d700f204ac29384191e0203dc1bb8a49082e4924929908b1c5501d61c68d4f00ea125c1ac84ed0256165678093d701ee00bc09b44ed80ea0e341ac8d4f141616242e385e902563c0407b8467026d0e3624b8a0b0b8e353c2c4810d071a4fd4095438d9a9e282c2c485c70bd20434524812b941201d4500812b23b6283a1aac40b1ce104ae03a8a010eee04ac1aa834113f90d565058d4f0b12171c2f484e71ce623ec5018e730d4604ac5058d4f24c2209c2de85730a46171c9e0835512121e246e1838d13fd0d5635185bd029643144fe412b8eee282c6a7810d0ae616242e385e909ce39cc351812b067e04ec0718f250b2a47d2095cd4f141616242e385e909ce39cc47d86a3021a15cc3db84ed0256271c1aa813b143e038c46f412b89da39cc6a78a0b0b8e14b43be87950b1217a42eb849702961f246ca86c102560d5469084d9174104ae27386a327de04aa276cd4f141616242e385e909ce15cc73986a30f6e49bc9e08e9709d91ede16386610f6d13b64e184ed13953a5e35187951b2a1b040958661137d39ce6a78a0b24c2209c50648fb8b7a102c32f88fa9ce315cc2de85329cdb038400c47b7a3421eda72ec2552199219e11a895e82cf219c0828143076644340b38481282938ae2d98095245d23ee2be88fa9c231e246e14e0d8b8235726a7c0751a9d2e962c385090bcd23ee29988fb210a236c4ad8ba49b9319842a54c63870e1a6c24a44ed89da1a8c24185c118c635726a7cc2d1319318e4ba88e709491d9632f876498b31ddc4e64c4b806a11da623c5c70b024b3453d4a9d953a487223ac62b0c4211d261dc20506c130b60b88a00984f1e5494b4c15904e4a5a608c82725652f6e3ca87f896f3209c4634b0b8ee2487254ec4090941294611b8eca929f37240a048f78c4219d241dc5c125cd1e4e4288066890b1ddc3f042bd8f2620020a4c5cb0ef904ae2a5919f0e5103d68458077822e228203ac2bd14164984416882b0b8e16242f485d702c6125c6318075067e0d5c1fd83f716f201dc0a592ab243e038c07880f5025a04c404991e702564f049e380cf27aa2a0c29485a9161504ae2ea84970cfa04ac6a78519278e433421c82551262015c6088a830b4e139203bc49724c201d45bc833f18c620b441585d500ee038c0958a090d464ab479288f70f121efc625412b98b2294203bc49724c201d45bc877d07ee0d5c6318589105a20ac5ef807727961214095883b2116029497d8a090eee2844819412b8b124f2c5ef8149028e006401480350255121679f92608257495c09c4077892e498403a8b790efa0d5c19f8c63105a20ac33e807727de04ac3bb91eb206230541dd8c2c825730f46138c170afa2d3a03bcc59185615f49df8c3a80eb125c03a83970b8e4aac07a814b18c60ff4a25921e80eb318c2e385890bd24984416882b0bae125c03a807701c603c407b80f5090a2a74095807108e2056c1fe9441129e4e2c2ea84970316353c97d86611246350c5c2c33103692a7603b80f50b1204fc08591e70142498441685d70b8e16244158077027e03dc085894f0ac203d40718e72929f03dc708448580ee03dc63180f501c601d4930882d1056125c33e894f090a283454e807f00a2510412f85d5170a353c3518922953b01dc0ad83fc92473b8c7f281bd1e451ebe2ff8922890b19f43be85d5092e1aec3d78b8525f612124a7d261105620b403a807701ee03d40718589027e042c706867d0baa125c35d818b0f5e2e146a792fb28ae515203bc07518c6171c2c485e924c204ec09b8f9f02162a749e0846708e201dc780894f105a20ac2ea849707360fe42678bdb0f5e353c97d86611cd92f6e0b193510efa125c71592fb14123974a28866114461e945ed8b5a953b01d42c4813b02164f3409b407598c64984416882b00ea2a74738806f1c1a01e4071849716ee1df42ea86bb0f5e0ff410392fb188e1216242877720a139c603a80f501c6125c5bb85c70b124984416882b0bae04fc2b0810b1ce21ebc739ca09092e4bec4af87b91e4939c605091e6953b056c03a4325a5aa19d203ac49716ee318c930882d0b8e16242f4813b026e3e7c924856700ea01e428c8325129f422c5ef4325905a20ac2e385d7092e0e6c1fc84cf1c56125c21085d502b2257c0558a87011e253c3e786070cea0c9497d8c471cd90c963be849725f6514424285bd1cba0c943d28a9d2549397635a853120712a7632f832507763052242cc3d090a2a746134e2b8b8e175c24b90cd12be2a1c0c9877d176e501474b4c63a4c2)) (q (ReplayFast.packedGroup 6 0x1e484454b580ae0a9c0d7409da1a61a4404e8230a9671dc49e18ab0a963176c3e494b10b652926524877ca9631f242af89551b2a0a7c1c44b019602102c58354ad8272080c09d54a78a520c329bec05126f94bde8719261105652b2966c175136d24f649e89dd138a0b0c5184c338eee30ca524c5c70216162478080f727864b3497b84b312e61da4a538a48a95f26b4515c075145552b650094ab82ea269a5d0cba115994cde2ed9336974301d45d04097812e051406550518bfe4142a54d1f312b9529e2e3905ca94b1ddc583505d820e4172a51c75305d92d1e132822d168e1fe2a50d4a10b1a4024381900aa943403480a8719203546c6a5092e123623cbaa50ce9d1d8a08ec745549f9fa23b2c0de8f16a93b52743d487a3202d527681287a52031526e0ea81c91cf5526678681bd1d81116e205845aa92f07cc9c7549182625242a4ac01f26d2524e8de8182a92300ac101941ea91f09fc369433787f60cdaa46c5c72917058406cc03101b1270e2e289c2a9130d4c84853f9905a0392944c55923553f6e416842c913f0ee47d2889f25113e963df838f27f13e167c28fdb07ea3e927c2c3f707f23e12a43c25b0b62327aa42c05d0365465e0fa807e821716248cb4071821601c48445323a03e3b2c11f8f5c8dfb141c37e84912646520e358860a8fdf1eec3f753338596225c41f935aa317462c5d54545a75e151c2a284bd0b06488251cc2a70c9a457a4e6c5290b4e16a49994999933227340318a38a9031894212547f893a112c206519d8b1217ba27ec707098e13f2648c75125ae19f2411c55b065a016a410c823192220844068c78843f1a1410f424f88e6467202dc24f036a016c2b5547d8e8a17d2a3dd0d9030d516e235945a97eb205c40c8bf4a6e74dcc0c25479898e27d2a3bc641037634a2a3ac8250f6905d640c8174a8e71c245f54e618e0e2faa71dce3b0046009c7304e3b9c76009475f5471865e4e22a37d41f009a438c065546d826a11cc040546b88da19f2a34c61d004606129cbc021272e019aa33c0870dd65196059885d1119518e30a8184a8c306f40c2545f9106223c8ca545d8b6205baa2dc6250cf551662c59199003201c423b5457905a4acaa28c04d10d1494609d9251026d293e9e18f010c5e03dc2e58585026e293c35f50df81ee437a901d20314014cd699a8990a89b37042289006a88f009c43788cb126a1a9c20642c793f20b1c4f75445802a005c0664c91904631ec4078c76904720444118825192150e63e4882e96cf2d945b393b916c550b63d785f4a69b4d340355397a72e24d23dac5790f69451e8a381910c4e11ea996c61308a201ac996840ca85713cc5035423805a45baa0ac099045539de9f78e770cca30aaa09c60f0c7e114c38c8666a823184c48f9407881a4fd6465887aa7d3187c93bc86f0309136626c9276829b023c03d80191732053407053e78d3208c29e5c82b12c945761a9915ca793051490d816ea77f1374270843901914ef6023827d03394ece0a2816a88770cc421d422d8d3208b23c0c5270a521e02842c789068a42129d8d06b06b530be0a28f67072e4aac61792a8a6e309943ca82330d321fe2911c82924454d863e487f8a67311442065319810e086212bc25721e54c2634d822ea5cf04fc1fe805103da06ca972c14b014602a495c5245818a4a4a40dc5bb103640ca86ed24506b52c3e86e8b0e813716bc04d52078ade481a29ac5710a694afe2c593ca91731a6c45c524f8afa493a22dc57108b5489e3ca9268a44749ec37382df252e1f1c3ad86b121a9153691387fe885310a42a6922309c94aee0f782eea55f198c9d952958f761f8a4aac52b0a520c2a1a1c34312a94a4e2469438a4f720a494a526f86962a428f3d1e7060148c627c9230a49319b49245257806639724a7c7c90296176c1c3894f261a157c6ca52498cd2182a91cd01d1eb608ec7cd52358b7621e2914c48d09c1233e42f88cea40f16dc2994e2b891a38ac27250338f7e1a9481951758bb245d220ec41d0a8547d625b84af09b902fe05f942aa3d74cbc20651e7835a0ada8edc8cb125547363bb87aca38b1bcc8dac48d0a0649325d3c60b212e2e9a8d9c79524f5373e6e78ed9037e3c721b8c37112f541762b0810b20b9469e07b8136a343156491a445791d646d422b519f82a6481c00c5181a7621fea1b8d11506e12a36546834d16b945b600f861903092a7e1a0834b153d456e4898882a27f242c9b551278f0e46ca875c03703150d261a4834b14d543761d79360955f01d455750c5838a4dba856d3db21c9428e312867688af10ac2748456a11b015c0da5085820a0ef48c0507f8c5618a448e507b91ee188482850618f761e1c9f350518c0a1ada5e3d1f1178e14e2819c38f0fc53fae02680189fd315cc94943778eee0dda7ecc57d277d22f62c488bc9e4b12cc9204e978b3641ea6aec7771ab939ce2e285130bd124f649e93e913a139c630f818692c3015c064495b98221b9446dc50d0b36167426e85650ff1030627480c0910b068c245c795067505d60b19203079a05d42458a0f110a162450288bd8b8a236a29cc5bf0a7122161d78787091605d41e6895b117a25842df8777110a05c41c880a914f125860b88a9492b705c454848dba336152c2f448bd8d7e25942a5c5131061122e24581632405) (q (ReplayFast.packedGroup 6 0x49fe14582951e8510762e4841ca41f17742d9856102d1266e2758a4a909321244cd400f801e026484951d5a852266a8ddc619267d3c9e1cd93b301324f9c86985dd028a41a42b0815f0b6537e68dd8f27050a37e28ddc27f04fa38b28cec80513a545964378895059d45661559158915722ac1a7510d912a0b2a858c2cb225a066a595c7771655423e30191d49faf1984161872c8fe723ac4be898082071e240818900875b1b341d687f29fa736542b48dd29e6f0b940554e959eb23cdc1218e949e633d4c79882431d1d3c662c192fc9c231ddc2ba4e0b8b164cda47acf5d1f3a08ec80f48e18fce4b7490e45758fc224948dd4535855a0332299cf19062a3f5a250c5c10a46102c2b8910d11c223d425087d50a65115e20585750a6a030409084569bab173426045438b0a150a6e2c201284531ae34893408daf0e5c1c046d58daa17dc36b43a3874631aa63cc819102e31e26b2c5c50bcd356e150915e986f44dc6c34c1b88a601aa308c61108a203aa608c24d1cfd2f4e0fe943a97a312cca6d4bcd84c243fa5e4c81506ed2f0e2b8865f23992f062e39456977f023c61b8868977b0e6c60d4ae5900a4ada327c6410c9d29fe6b981c51cf527664ec8e5b024e35924ecc123024236a24ead2b9045e1824185498992fe23b4060496792ce25a403d4981885613c4361920f2655256e03a8bd091b716cc254895e91af209c4ad48859b8a3f4a3d5c35324951e8e15282ec8bab01c443444058a2a1afa0d4d1e3299d059e2b987771c2103fe8de933e81cb17044c0406daa2a5434072840500d90396a8d9513100603944ef406daa26128c4d1843d2a36059ca8984a313aa200c0368589233625946ea859d141227840d4927b0816033c93f8e0a80db278c2ea842b0afa546ca89880312ca3f6c4c48a0913c203fc29185bd0eee01b41aa879d21611016a8d86e5182106a601c91fd026d059ea89880324ba10140b388db2a2627542ac855b0b1229fc1a3834d15ca26ec847888506761f1c0d486f8880b059ca8984a311b645943d187a91006259420289d50de61eac5728795211e16748d585ed05d6156c26b833b03de1df435a47abaa26236c401834724c229fa0b3d5130946236c8b287ab0f461ea4401896517a6148c4ea907928862b941a3834514fe26ec8cd919d0b3a16d42e284e70ff215a42b28e53234252dc0718061179a146429b88d711ea059c5e448db880a544c40182e7137625940728fdb0f521e8c1a289d92886236c5e18bbd177e547c5e049d9880a0b9c4dd83452a26200c39f85ed1ab62762608d5131006236e46d8c10aa3f1704036551d8b8a466aa8dc81513cd459640a8ae2880b275440184048877459421d406d8ae2102c274842b00d9546614e941489eb278427a89deaa2f11c428f434382060d0a86cd0d912695446296877ca673008499c54bba8861b7c91353c9a93636128d9ceff1c0e0a2479749e5805603ea01cc0390841275640b89d513c905ae0b6816b0ad216c43fd51a98c0e19ea4eac80313aa5444930835c94ff205453f4bd3902a2f4a5e6c81517992b9640a8a1893d305149e489db806205824eac81913ba276c4ea881513ce2014a5d89e893b720644ee83531312276ca89881913ba5444401906d15ca54543ca908f0ffe16744f186e5137625942f691ab0bd61df426b946b23522ac435a4ae590062b8440a880515c646cc5724d5b8b3a423a4edd5131032277483689db015e268a4edc4c304e20d4ca888803019e545ca8a908f0b3a20544d189bb13ce276c46383b70102277c0318d5aaa2f200c1329515900a27a2a89c81713c9544605e950caa1f171c2f6550d90322772a85c9650015542631087310d6d541e144804721765416058950390ba2202a80d3bf019d53fe5fb881f18011f7625987dca9fb18949105465810e0a442639465044153ee151936ca9f3049400e8068a9ef15ac1978b84a9eb18e43338929229a0a2c48f51b9806a46e44af54f3921e1b4aa78c585123953be3a98836a69307349a454ed8052023c9e782a528de46d405554eba29a214c9b4834700d14d2631f84510042185ca08891f0d4e4d22a74c75305e103ae01280ea919f14c446754e78e760ae2097c04f025e01ea736c20300520144942812f026a2e141938e6ca697070431f80472695539615181b2a9c7119ca6d807ca9c307bc83250e591a6214c0344423806a108c8728426a9bf498428f53e9a7d224aa73fc02d1cfd5376017925e919f233c07754dba7ae1082a6cc2a112c1535e30f840f24c7498c49a4a99805201f229aca990a69535664f85b12425534e52c856a913b227433d54d186a6122a960cab109d94ade3bb878725810536026802902992a6647a88e90181153654c854c8d2b15f43bb92b6892b1a5424a54cfa4c24bdc41850dda79620ac86e8404a99b03648ef548d828a0e5ca464a49a786175c52454cba45e04faa64c4d70705445e31891170701531e4e8880713a52da62b58463027d2b264e983b907860efc564906d16d14ce630993388a4b054429254c58bf2067a8cac6410d0e0a2c8ca54c3a29a43e485d85f7175553067aa8f0f0512386aa5fd4bf1cfa07346e754bf82f607646e742bd83624e1415e54bda0463d741458f169c5717642e68e2aa23716fc3bb911aa97720a461354b992aa416c3b785b2a96f) (ReplayFast.packedGroup 6 0x16a42af880104f6336c56b855d0b4e13948948cf503ae1b2c0f68c97067e16ac2d485a70ac216642a9813f241e049c53446cb8b5616a42af9383193e200456c46c787ce2b5c5568adb15c2325c0ea8af717262d5c36586c7173e2d4c3a78cf495ef1b042d4855f10012b861f38aad15b61b0456b827b19b616a42af80510036193467a81d710022e4c5ab86c7173e1d4c67884c710d2329256dcad704f6336c67f8adb003619345704adb8d8216a42af87f9192e07544e94aad84f6336c0f68c9707ce1b0419f85ab0b52169c2af85610b32154c09f81271002483c5344a81824e0d3a1f3cadb0d822b5c53c8ce904f6336c19f85a70aba15842a983e719fe2bdc26e8753214a0f940f68c97027e049c54086c515592bde56d83e719fe2b5c53c8ce904f6336c57b8cf503ae18e458d8b7b0d8648fc0f683e5169948fe0eb8b538c2a149c5a94b7b95ae29e467483e517e12c6e57b8cf50c72075c30a827b19b6149c36686c5163607b45a9cc97003e518c43b89110cce1e9421e845119fa48fc6774b1b83ae272a57bcad704f6336c32681ef0e9e006c64b81d516a64dda1f3cad714f233a413d8cdb07ce2bdc570864d03de006c64b81d5169a1b345bd4af78d8209ec66d85a70aba2bda56dcadb19d92bde272912915c31ea467a4adb8d822b5c53c8ce90b5616a42b087eb070e33fc0b48ae107722c6c57886c315ee0b943a4953b15b52c6e13d8cdb0b4e15742728aeb811e5362570c6c10b4e157457586cd0d8a2c6c590875309b92b5e53c827b19b616ac2d485a70aba157c2b082a327b20a842728ca519da05bc1c38ae102ca2c6c56b8b2295c309ec66d82a119da32940b2827b19b614a42d58a790b520e1c2958ce919da0d94672830f03564da416b8561054205bc2ae85a705461394a30838f15c151869b482db0ac209ec66d82a10b5605bc65282a319f2157c2d493d9098e33c456b8ad903ae075467a8c97271711c49e64ad784f6336c1518cf9054232942638cf126d20b6c16f85610b5605bc3618ad703ae075467a8aa1192d4da653c8ce904f6336c67683cf0b5616a41c38561054205bc652855d0b4e0a8c2728cf90abe4f64294852b188a0c3c0d1816515962ca459781d70fd61b0c67a8cff0e9e2cb2622cced079e0cfc2af856119ca0ce41b283131889460e21e845108a633bc7928cf09623007c0e7817f10ea214413d8cdb25e62a5467c8ecf19492a5601f806694f3056c655812302b60cfc7cf827b19b62c4464b815b1956149c54a8a7903da29ac0eb8cf5264233bc298878119f929e613d8cdb1622325c028852b19c2073c53581f51ac254ac67b824500524e2c53c4b1182b632ac19f85270ac2154c03081d5024a04f454a8b1119fa51a4298887519de21446b08527006a520421e806a9ac333f458ac7a519e92c462a9815b067e1584030813d195604940ea8a6b004609ec66d817b2a5633dc8b6887510a22c44652803f00c92c46030852b0aba154c02b808f003200d46778b11225233d423d8451151d2c4629485271ac208523c0c6230f011876a9f8ca48bf31e9467e43a182b632aa17dc60d0c3a1e0467e427b8a4e09ec30f861919de0be66858cf684f709ec43d886f037a149ca308181004e008c6778cab1a1654ec0ad8ce884f733b418b81bd0a4e09ec8b8886d05f211fc0cf8cf50be25184013801f19de4c8464b42f9837a149c000804328c2518c64b861f19ea4c8467742f7808e0a4c0cc427b99da0c5c0de85ab0b52169c2cc827b03364da41388293192e32949078be484f70bdc6748ced062e157c19f8561032a0cec0de85ab0b52169c2cc85f905f2339417d91830012066413d83b907420edc6708b1107f21fec9078b14962316ac2b0816916210be62af833f0ac2065419d895485ef33b418b855f067e15840ca833b037a16ac2d485290a560e2c1c3830f19ca0d9417b82f900125312a9fc0290a563fae0478feaaa7b54ec6678241196554ee124823d19ed50f62a9943caa7306fca9b48ef893a23baa9bc64126b654d68ad86d2aa6705c40325531a6b6220442e80b2aa5f18e400f81d908a64bb2a96c7530a3d54ae3148780a86f17fc30086f69e57149ca1b4de59e5641540e68de498f3201463c5529946a13e451d5527802a005c0644c23903220546115525926a4ae480052f183da4bc2477d47f0896438447784fcaa47112499b4bbb8b7615e45dd9204aa431ddc1aa551f8e8a51025d9cbb313cd14d604784d700ae14d2a8dc73f17fd208e2b48822a8cf0a44a335479850a51e2a08c02128214cb6010932ca88f187ca2351f9900a47e28bfc5bf22fd4cde0139336a417203490554d7804e535aa68c10d29a12d1e3ca8b46aa270e5c200547f8c2e51faa84c61f2a254ade11d92b6a8db1a2ca84461b841251b2075c61b01d548164029204aa2b1d9c8a1409b8b4e026a5e9c02d17a54c2612f90fe84d709ac549409f813e4c22952c2a722be18149a04455901a11528fcc5c123f145fe2b9917ea46b20149524a8d901248d219ec79706790d261a48a8caa27009c208550d80ea2c320d6c1ad0675461e1ef9186a96f185401192eda5da05faa14c12500d1508e2e685cb084d4cde30f902912694bc602894fa9bc7414c77781d91bc5497e01a8d0b097a4bc492f4ecf855a3b3a95cc61903054ade13b8087270d)))) (q (q (ReplayFast.packedGroup 6 0x33e427f86c719b633fc0f9864d00ae525c0d9874d172e09c49098b9b173e16dc67682cb0fda51d222ac70117fe33e427f87130e12336c67f8cf703e64e4a1d0c3e7046a1d220bdc1d1003e0bec43a8851152a329443b89110c2a4d7c67c85350fb105a664b801f02f6115467081d105f621d443b8851122213340b48cf50c2a2b6c54a83a1194a083c29a935f19f10e8664b845519c207444e3845519c2325c0e8816919ea1334293855d0aa6145423d8d0b19ee1c6c5b2416999c213341d086cb19f22b84284801f03a20bec436914d0d9633e427f8cdb10ea214454a8ca500ae16ac2b0808f02d2032a570c50119c11b2e0e8801f05f621d44288a95194a09ec67386cb0fb3336c02180668e93125c259933719dd1b2e0f98ece87433384266827b19ce10f41d0803f0086329466d850103e63b3c67c43a1887a0e82363c01f03a20bec437889507ce08d48c38cec87433384266801f03a20bec43a885100ca140467c86470e7223dc1f3817b04de04841d0452f8e7209ec67381f30cf9140600f81d105f621bc44a886d229a0f9c11a827b19ce13fc66d81f30c9a140467b8709059a09c4142915f1949140631087430cf113fe13f90c4899b007c0e882fb10ee244443a88f110a2177c64985210a4e16642a98cf10bce040467a84cd087a112c67780352901133613d8ce7003e074417d886f112a21d442883e7046a2a540338ca50086336c0f9864d1d9e457c6888cf904e233dc38382cc8203074400f86150e4e114c54a866709fe019c03585010c7218f431d857f0906040448188eb0999115664b827b19ce14bc3638455037208140f58cf519b6010c00f82fb10ea214456d80668d8f16642a983fb235514be00f87010e9233dc30c852f19ea076417d887712221b1c39e875319f233c431c93668d8f1d2467b852719fe1f54363452f8b32154c3a787510bcd115615d8c9704f616ac2d485a70a4e15742af856105de1f6436584e715ae07640df8cf519b6193489493d9054619fc9c989cd194a05bc2728ced08ca188c0b28cef19fa28244dc89b7136614bc22a4ad7803e16ac2b082fb10da21d48a6885112f232940b7803f134254cc4e242fb87ce08d417d46cb992e007c1f382350d962b5c17dc2fb03052b5e67885a70aba21b443a914d10a225e465284df007e272c4e884f100cd25e613882a5054233e49b78cda8fb30f9c67f826304ce1f62419c3e70b52157c0df8cdb27b20a8c67c8ced0fd6295c382826719ed1b2e64b855d0aa607640df8cf519b619f432690a308ed0f9e56b81b9106625e436583e70b32154c57582f095af09ec6738ae1003e008c64b8ad719552b864bc86cb07ce09ec6738ae119ea2bdc17882ed040607ac1388c9719b6247c43d8b1190de518a57bc83312f20f9c2cc855315d71d4c2f44ae1840a1d3c1784adb8a4e460a56bc52714f314ac4f2c13113c920ce1f386cb12f216a42af883710661cf440049798d9633fc4bc8c790b52157c3fd49798b32154c8d547d788a25042365c6cb07ce09ec67383fb07ea33fc3eb8ce88e9316642a9874925151b2e67e85270ef90f9e29383e70d8f1df467e43e799c21b1c1228cf707ce06e40e981bb03a233d466d8c970c9a006ca9f8a8105690f9e1f385271a1633bc13d8ce70d96002c2938b6302b614c465546cb8a4e342c67783e702b632ac2988c2107ba33b2363c5270bf31ddc5da43e787ce33d40e98ce90486149c13d8ce71376002c1f489dc87cf33a4121827b19ce149c1f38cdb037626ec00589dd07a233b21f3cce9048609ec67385ab0b5207cc4dd81d1192e4e241938ced070e33941b28bae84f709ec66d8a7919d20f9c67083e30486073c36385f910e621bc4578895059209c44bc86cb19492a06294862124e125e63268ce919c20f8c53b915f062207d41a78127192d17e61f38ce1039e29e4674824302fe06042fc861919ed1b1e1f38ce1039e29e4674824307c633d430a818110de22543638cf70e360b4a363c3e719c2073c53c8ce9048633d430a818110de22541f186c7192e54fc65282c90d970a0467645f98a4e009c2fc46c799ea0f9c6708a7919d2090c19f817b0a4e018410a8b1108a217e66858cee87cf09ec66d852907ce33e43288adb15020f3413d8cdb07ce33e49788c9703aa007c56b8a7919d254ec0bf8873115e17e40f786cb273917e613d8cdb07ce33e497886c719ea2b8467785f90a4e154ca2480350966249c4bc4ae184f6336c1f38cf925e2325c00f81d514f233a4a9d817f10ea234467b845128fe33c429a8ca5007e4e5a540ca7919d20f9413d8cdb07ce33e4328852915022b6e345860b0c4218a46b04a8195ae157453c8ce92a7609ec66d83e719f24bc464b81d515021cf495d8cf5003e05fc43b884710ea234467b85270aa61f6c67e8adb16a64cc424b944919de11ec2288c6c95b7149c38c86a319e24ce467784b328911b1e13d8cdb07ce33e43288ad714f21b1c5408aad8e6e1a2c37c4a8199fe1f6667487d919ed1b1e13d8cdb07ce33e49788c9703aa007c3288ad714f233a42d585a90a5214ac39e83830df21a2c67683872a760f3c0bf8873115e1b1c622830f0d970c4454046c7867e16ac2d485a70a4e15842cc85531056483c97391f3268633f40f78b1487cf0f9c0b1827b19b633b40b28aeb19490f9e36086c707ce) (ReplayFast.packedGroup 6 0x3b4655813d024a098c67a810115b62a3a131c0091966189c077803304d2064a0cfc4ff04fe07148a940ef8b5616a41c380ee82f715842a9813e81df33a400e8ce10a5214ac2af8561061a339467683d106ca03bc0bd8ce706720c4c602417b992e00246598033003a3384293816f19ea04040ef8adb16e6002c62d416f83fe45ba080c5270aba154c23d847d09662dba077c01d19c233a40048cb301ce33dc12380331b8a54fc67a8ca50e3603bc67383e303ba04040f38cdb0c7e09f418a90b082030024659943b1ac103be67b8ce9001232cc5e987db19f903b6293852b0ac2154c01b813f01f500760048cb304be002465980ef22aa03b464b8009196603bc96e8cab003a06e40f181f703f6336c6738cf5008618fc0808cef08a250a4425914d033e0c4418a912119c904060048945196503be0048cb319fa03bc08081f703f62c546734101801243ac65940ef801232cc0778ce703ee040487d8cf4820332ac0048cb301de339c0fb90db19de14c407685610aa604e42ae855301da196423d8c9719de11442938121156503be0768cab001232cc2b08553067e04f407781fb162903be0768c97024a002465985a90b4e149c2ae855f21b633bc2988a750392078466d8cf50c4e4e94894864d05464f641fa8cf909ca2b1456186c3157903b60048cb3160a002412f8cb28013149c295827b19ce040400489e5195500260bd8cf5020209ec67385ab0ac2008c0768ca502de002467081d305f621b48a683a119b607c44d0816519d90026004827b19ce040410180ed194a008c0bd8cf507ce0b940778cdb0382011c17d886f10f609b423f40ef87ce0b6413d8ce70202080c131937a801316ac2b080ed02de32940048cfd02020f9c13d8ce70b52169c295855d0abe0be466d92f119f2139407782d727b233b40b28263238e0e245878b29165a1b0c597426399da008c0bd8cf50c2a0f9c11a827b19ce0c441938ce5030e21b48b8910706ca098c67440ef80a2080c294852701de06ca17cc0ed194a008c0bd8cf5038218fc02382fb10da453417c43a18c7e4ef2077c5ff0efd03b6a9f810080130f9c11a802302f633d430a818710ee2444436914d020209ec673800919de03b466d83a1040603ba1d0c17b19ea18fc0e0810110da453467093bd0c3903be0bd8cf50c7e07040778ca5008e0be60ce829319d903be080802f02f633d4293804d00fe10f423380d719e21c6417c40ed8a5604040178051003202841f340d78c2a070431f866680130f9c11a802302f633d430a818710ea2344439885f10da4534080827b19ce14a4295853101d610f407781b903e2336c076800901ae11fc6728311061505ee08083e7046a09ec673852704124c8467780270c3e05ec655878119fa14c40c3887511a2210c075843d01df020408d80ee82f70404293827b14f2339a0b4c87511a212e2080c5a70aba16642a98c9702f60e8467881010c42189467b84c119de11dc24e844b146904060bd8c9702d206fc66d864d0202338413d8ce7040a19dc1fac7450e7627320b4c3a119e2325c1fa8ca5007e15742d384df0202338413d8ce702f608140b4801f05f6272c4e7887509de1e4a1facc9702f60404670912919b606fc1fa801f05f621b48a6897910ee211c43a88d1074233c413d8ce7040a0f9c11a85a90b4e14a429382ef0e8a1cec67b8cf90d3a1864a3f8e61249233bc24b841e87eb0404670827b19ce05ec10283e70b52157c1fd82e519fe1feca6343a18202338413d8ce702f6081464b801f0b5616a42af8751074244a466d8ced037e0bec436914d12f20bbc1fd83f50ff60e1c56489bc87430e840808ce102d209ec67385ab0b52157c2b08ca508aa0fec0b78ced19fe1fec0b284cd9372204c4da4455992e05ec0808ce10ea209ec673820505de115456b43a182f604046708751074232942d5856102de33b40b289b688ab325c0df8cdb0202338413d8ce702f608140b485a90abe0bbc41993d9106a33fa1d0c17b020233843a8827b19ce081464b801f0b5616a42d385992252336c67681bf05f621b48a6897916aa0a54907913519f105ee67a8c97003e076417d887510a20404670827b19ce05ec67c83a100ce00fc0218ca519b607ac3288d5a87432b6c64b417b84f6339c64b801f0202338430a81d905f621d44288877122221b48a68adb0c7205ec67880670cce00fc021870b194a336c67f897903d60fec852417b88a6019c01f8043194a336c0f58d5b1d9e18dc67c870d0ccd040664b801f07ce08d40e882fb10de22540bd8cf1020233e438a82cd050633b2080cc9702f633c400f81d105f621bc44a8877122221d4478885107ce08d46498521074233d4393845302021096169817700d50e863238a81192e05ec678801f03a20bec43a88d107ce149c2ae855319ee51fc6778625006a109405493d282f7325c00f81d105f621bc44a887510a221b48a6817b087a2b6c67a83a108aa329401f8065099a14bc66d44cd82360f9c11a827b19ce09f40cc82c9062243d222acc9702f62b6c67a83a10e7210f40b484d70a390e8664b817b15b633d421e850119f105ee64b81d1003e0bec43a8851152a3294436914d02d209ec673817b19ea0e8422a84cd0d8f1ce45ff44cd99ea139c64b801f03a20bec437889510da45340b483e7046a09ec67385a90a4e)) (q (ReplayFast.packedGroup 6 0x4a521d1cb2118ba0e8c63d4b21965a2d0c1d28b2098bb0ebc1dd8c5c9c67384480f86bb12ca2dd48f28e3317424062708c96523ca2ecc5ba8e11010219f47ce8dc12032077c53a4bb39766291435489d697671a945d94e1194f225945ba91e517ab020433e825f10212f3e13793a7117245f25d1cfd11d96527c0ea92f11b812dfe6428bd50d462f3a258d21d09621afa593c60317452c3e34c87ce95c31e1c3dd8e1095b72c3c56d823715c12c965928b2692df2dfc50c896f17ed239647290d2990b1a943548c848f2f2b9c0c58037026d06b63cb81ac95731a943548ab89b43472ca904c718d4a1aa463847f3a6b210022e9c9c500c628a22c8c7870d86174c21585908ba71e1c2e9865f0fe610ac92745758eee19942ba4d638efa40926b0c06f026d35760f487589a8f1a1c02186410516350e0ce915b0da133fe3d28f9493034b5c33a43e3a86e0f8a396c4f10cbe1cb2474c79909811cb6361872d128e23a45d8898097a300d45e84cfd8c82523a67cc1bf292930be9db8c2e8ff7183c3fd48ef804223ba5ddc8171775339e2df8ce699b71c3466d4ae58ae62b92411c56110451f660e694128e67007c3ec413d8e6604f23eec02128fd168601a87dc8137168404d4cf7854a44d267ad47129cd33c605086ba96d3162c5b446fd891a1bf20b3c5bf02cd33be01193e899db0734a7a45638ac64172674c27d2665040e2bf8102978720545e14ce790323572672c0872a0d338630a934a99b70a449c04cb3905252ea655c061297d1a562748694994b4bdc86e47ed8c721fb24c4c1751309140626382972a6d0c9628083248d9b2514470461d941a1a8c50243ad8d9a26241d644c58c3a1312650cfcd1e820a447044c9792ca282237fc2a90dfd259e293896698a3037c3494bf9a63a18da5c5cbf918a2065c5c54b19802606da58bcb1708162c621f1c5c507c5324e74b8ba4991f15ac19894848cf3189433c4537a59214da636cffb07ae3f4205dd18d017520de3ca88370ffd316e7038da11e5d31163ff87fd0ad2517218ac31516b1310e25484b50b6530fe5ce826e97fb1674944425ba41a15646b24059822a1e542ed850f193e53540b685ab0b62016412d85e50ad52fee0dd8ec0910f0d4c44340e58f0e1a8c3dd880701c91ece3d98bfd19121b145fd47b38f66323a5fec6cd0d862ff2610c65f0e512fae005928297b3502428d48e58b5a16bc1c247e58f7e1f92297c52f23011e6635694828b27002c47244d98f9213622c8c5930b2113660a885dd241a136483c443b88760cc43cc45918b22430a3b3c32f0ecd04262c48108976b498ca844b9d806645ba412c1c11e0520466e08ecb03b24062407c81116fa203c5c04811904a20445ce4b7b846e3d6a5b9cf3116f608f45b94b7b96f63b023b3c7670f312ebe30191a88743071c13e917707412e6e00f8b97808618fc6214b939eb20a146fe45f18be217cc3694b7b9e6208e47504b739ea608dc7c94a519e762dcc5288f9c96e74b3c11c8eaa96db46c45b68b730472091c7494b739d4a09047434b6da3624b841248f3496cb07fc87d4b578c3e4dca5a9c68728c922fe41f88be961f2c3c71b4b4d84fa3bda597c02d21e502ee05d909296532ca409081231b1d2ca66b181271c8d2c6e1da83c115f92c5601681e703152c3e56d823b1c812bde96a867a95eb4f9c2d94aeb83d243ea573c02d03152b8611f8e5895b7393472282451c692b5e53c83fc959329e44dd442988521162562c25125e92af63ca8115157a0cea561c5a924252af6a6a8ecf02d922ae18b88aa95670cc400d4a8fa3ca1462540c96524c203ea53cc2e1137d29d64e886a3139127961c091c3070d27364e884f9139125e640b8815173524862ff8605244923c641885ec8fdf16743fc47e59f4a1a94458896b0fc904e61ab8f69026d042608481388e531fbc8c88728908717142f648358b7e1eec405834b0f0e1ddc8e08fe889b3157c26c4833a66a20cc0bb8171136920ce51781731359204e155804d09ae1f6a3fdc70317d51fb638189208fb70264066437380ca0dcc9b747d98c2a07640c147938d0e0a2c10e47819016321a3bfc5db0bb20e0a182c62506091d2601a94228df3189c0fd86768ddb1be437686f48de307a476746cb847609dc89292b68d3b16b42ce927d0bd118de13791b100d918763e287c70de24892294cae70a522bea308c3b115e9169e31f918a8b3320542c2c817187d14be3e287c719424892294c3b3076e2f621fac3f51b09148683f87570a031894311891c88fb004403f447b873e3fea1fac3f51e1d11de2c090c688ab1614863441f85120a4478943f583b239ea1f3c52b294d0f8e282848d24110f4630c947b0d550e26153941486cb45ec41740ed84fe03b219cc46723f90bee14282cc85f32db45c983c115a109ee6a18d470f4a3472136ccbf03a634aa134c1c70741098e457887e827b1a2c4ae40ef83ce006a076c6410335007613c936280130024659801d1b8a0024659801d005a03bc13492db19fa33d48b081fd0f4a339a00ec009196603bc0768ce7003a07fc8b0412591a224e449793310ccd007667a801d19c2325c0ef8009196603bc0768ce7006609a456d916101ce056c0c992db128a079467b8cab0c1a33f46778cdb0e36184431f8101a3b6199a076cc97001232cc2b08553067e) (q (ReplayFast.packedGroup 6 0x1ae427c93fc908308d435d46b9948a13ec51a447fa022407c3af849d08fd1a3e31592208c8b114c225901908ff53f480343778d721a44528435f9c4644a478b42f79b823b2c40881bf0c42538478b42f1887a081c0f6846720323c5c808871901ad08a618b82f6843f0c5c23f42198c8a49842e3837704520bc438088c70102370410f821906be3e7442089bb0d1e09ac528814b0b8e276c9e3484183a2076c0ef8ecb1fa22d9480c468fa03e3e74138836313763174576435f86be1d2ca87435f843209c493085c7118e02046e08363203e0d7c3478f1705420a8c14d8e2320463d7401f80870d060884446888f108e27bc86d9117200e238481280211332210429880d3006603ec73549ef8e023b2c4088619047e1d44a7e86ab20221274803468f837e0734765930920310d7e6e089bb06be3d7411f8ecb21f6436c80c944d0d522e0a1afc9bb04e21c0414d829d053e3c5c71190230d064d6ca9b887b098e21bc808875120324d2480390db22da3b2a10cc27124c2171c46380811b820d8c16c82231f3a3d741af821903a209ac7654219846a1c04891914d21f24ad410c821b1c46001c2fb8687033a408c7678f1686bf3d747ce823524c2171c46380811b821c041b1901f227643e444989ef0599087e32292610452171c1bb82f1118e02046e0821f06be3e7434789bb13462f141358a50934734f46a08a9f11e90d7e93085c7118e0204174925d28ae25942f692410ab61d444f490191d0e51344d7421f8c8a498411485c706ee0bc446380811b82087c7ce835f0d1f07440e281df1d963c5c80c864d0cdf189c33d435f86ee191411482f124c2171c46380811b82259495989991392271c34a89ca843f099c17292610b8e231c040821f04be37049308ecb03aa297a10fc25104be407c7ae82e5046a49842e388c7010237041b18ecb237621b487c821f010e388c2f692b314de033c451835e85e319bc35d901f0d1e0bc449e8f9c8d1f4984708466f8cde268c8f28a2b1f3a49840408dc10d1e07440e281df1d963c5c80c862d20c91a3e51592610102171c0a58d3d1a8244dc8df868f203251344e34a2b9f3a088c51549a38cde088c138836304ce3d7411a9261203e44ec44490d723ca08d40408dc104be3b2c8dd867d102119be930866f05d63e7435d893d1c22407a337d2610b8e052c3378f9d134647940408dc11a7a350489b91bf0d1e4064a2681df138d268e4d1866f1f3a28ae930901f23ca02046e08a7513df077c61f9018934709743378f9d24c2407c8f289a304aa3b2a4d1c0811b82074453a466fa4c20bbc8f28bd514f108a632285c706ee052c69e8d4113de268c16e8c4d14562ecc4ee822911ea294489b8b2c84530b747ce8c4d13ba317480f85c70452231c93092010d7a4f1c01a866f203251345144c5d848a3b2c01993c6965b18b435e4aeda03e3e747ae88f5224a44ea555c08f1c45268e51585c71a7a35044d18a9f812605024d1ca2b15da2a7c4d188f501ce29424d1c9a300ea2782515c5c7118e2a7c555896516ea28aa576ca9f05ce2aac59649ef8c8a0ddc4f78aed05b6100a616cf170d0654da4f7c64513de30b4626d50b080d30b61bb864515db2a7c9308bb3135a30b455449ef86ee191454f85c715da2ecc4f78bb306ee19145768a9f145725949208a2b200d2ece1bb8aab0c892c5e0fc81fb162d2bb617086bb1766407a4f7cba5019e27bc7114aaf8f921ff490684d10ab2179a555ca9f155529765578a5c955747945764a9fa4ba156c6e946459c9a0ddc4518c5d1c9a0ddc54f95130a9e0b9c3224a9f9c9a2a7c8718c4d15560d1c71a4a9f953e393262ece4d06ee228c1bb8e4d18ba320c54fd0e3153e38d2641ca2f18bb317483695130a9e0b84322d3b706b9012e322804b033931a61348f1694db29b452a4c458dce311262bc531133130568a6912294df3704172875105c6097c2e9881114dd2cf611a80aa964b00a4a0f416b828a05ac2238161080600c40478f36963b08d41784b17a89a40621bbc37714162c06987925c95e71a648db4a6d948613dca944a2d8372081410181f703d640646e08ecb1e2e185499f91fb01ad0ee62989006876331a462b83b118050dde1bb83b915e527be4d689ef015e28b21afca6d06be3f42579ce4d23c62594920900715da28ae5158b2495db2594920900724c22c745804a5f86c23f4222bcc8d0816320a1dccaf306ee39342e392b30772506474343b9a3ca49742c09241200e171c2f692b324c22cf458b9419200e297c0678e2308ae3e74173875101023fec80c944d07722bb2579c3771c9a2bcc46b925d0ab23054743c0cf1c4601d44f980af14812bce46b85c724c2479492e93cb248215642f69007182a297c0678e2308ae3e7439f87fe88af28244d789b313622bcc142845695e72bb42058af29c9b298c4da4e47aa0602e258ec1711c892c5e58b8b1c96032c044d84aa980ea2aa2722c075132938d61ad8fd0967b2cf45a0840b1671037e06f85b29c670aec722437786ee38cc9308b089c670ddc9308a6286ef0ddc71a8e3313693916397866114f138d61bb8e3314c5317635d8b7f203d298e03a8a4294bf297c531840b14b92d0e3bb93f286ef20cc4b28b4318ba47944d892cd14120ddc4d74c5d82e226225a1c833165b259451591e524822c948034b218b82) (ReplayFast.packedGroup 6 0x273403c884900e64064390826f08be388c96f849b1e2e41f432882a9036e1a5c17e8265274d117e7ce82452022047c803931b20321c8422f902322b2153c0bb8a3088bf0914979411f893a4cda06ac43d048a186469d8d3f09ce119c23890072032009c49a94d70e3621cc43b856f253a217c48889151232199c486863b0c7a24048438fe9023e03540744191a03e3e74765824503224044212875f0d71109630c86592636401c49a849d10ee4cdc5da884709de15dc2db8e610d72290481186e515c2291a0c8c5df0a3e145c80f80291f3a3b2c26181910eae1b84374845f0e02109480394db010201f4915804f02da02f441944259c46406480f8f9d1d96091430c8027126a21b48a682691e2e006c0f8842483231c04122931b0e72401c81189350d0621b44878cfd1e2e01448cb4041808200cc0c8825f0b0619c60dc818a8b07370480f93092032097c019944b01563d7404786851c46160c8858f1705124d242d3c945200d160e4dd81e306f3169c78b4191808200cc6e082191f3a06440dc81df22de40620c8c033032208d486688f486eb08d48c241919f3a370480f85df0322406438d837920221d7c1ba847916de160c493849b933629121bcd01f2032183c7ce871b093610f42dc8e2325be1b2c78b8f5d012609541bc902326be44c417d45b9a03e40643078f9d0e3600cc04780ab04aa3d7434284fd1e2e14d4811875726be18e413c851b1252130ca7944fd84e618fc333891128bd126e7ce901f09fa117e981851e83233e746e0901f0c4e0644808872106ea117c71186cb28023d7222fc08f203e3e748088721006602ac12a8f5d141a40447ce875b0ce61bc44e48f1709d609cc4e586e913790dd687e8645200e127451a41919f3a00cc6e085df0b42401c0108191087a0dd47118a95109643e495b849a86eb177c6e0819108da117c21e85a1200e008401986c720460dd478b81e9228d0dd6021837509fd06460c884fd9c4600cc28f87010d96126e72e8f5c8323189c019851f0a2e1b1c38084c320461a0c0228f1703d20642022c4ff22b633f2020cdc1203e0864765801f0c3201047ce81d1048a46ec43a887710a22444022843d152a388c24d90190e364d7c06b90231e2e14d43af8a0c8937007c12281d1237621d4428843d0c32126c808872100d605dc8c9449b803e09140e891bb10ea214421e8a951c46023c43690f90bbe34ec69f84e70b42401c99b94d70b72126c2b7929d122a246448686c7204613f47ae801d04f2022c92c913a89fb196400f824503a246ec43a8851087a2a54711886d229a34f46a084ff1e2e193402b82a71472032453b86710ce604544c08785239901166e0901f1d9608640208f9d048a07448dd886f112a21d442885df008a13f480f8ecb1f3a09140e891bb10de22547ce901f20321c6c28f85172602388c7fd828105991a6e093806a89fb08647658f9d03a2407c12291bb10ea21444378895008a177c27e8f5d0a3e1c0439c902304f20b3227ecf9d048a07448dd886f112a21b48a68619003e08642ef851f0e021ce481184ff1e2e0bec7118a3903e610967c69192808b3e7480f90110e42191421240419d96370480f8d3d1a82010411a823f1eba024c02281b9102206fc0ea8f171fa2193414d9157028206c4234c327229d011680f8ecb008208fc7ae8093046a4c5c81186191b82177c022843d08d24044a258031006a39ac80384fd203233bc1af44fda89600d4803843d01264c5c81187510a36130c27e915705d60bb4102951289fb1a0c138829d0536388c78b953926b6511c43d4469887a08fc7ae8093046a4c5c811801f09ce11a4711803f00ce214c47986a909f911a60499317116a0a7434d924d177d011680f86190bbe0114808944b0a3e00c401a8e6b200e33bc234462590de45b2022c093262e0114803845d806a512a022c6452046407c38384e7093a1f745c18c7f11a61d54429944b008a00c473540419d9618646e0801f0bbe1174808862523760104436887510ee168401a890f10a2244480c944b1eba1e6c21e835f2046546c54a8e228f371a1480885df23da147c28b90250e021cfc26190230b761f4c31c835f20ea1b3c2bb828f0f3625da312cecb1b8234f46a081b9102206fc0ea87511e2e3f4428d851f22521934a358823086215ac197908f1506218c151854c86bf1c0c9ae404583de081478b8fd1008653e2020d0072022177c6e08619126a21dc48884690a3e10f4a6b929d122a15bc69d8d3f06be40649cb8041007e011471189012a3618ec81187030ccd0d7e9cb803f00860d7a234c7010ea21cfc80c902308a24d7222ececb1b8234f46a084e71766401c01a8a2d037220440df81d529fa1894234845d1e2e3f449e9864d10464464197867715062e1416c8d0e945b139c30c8dc1003e46ec43a887710a224445ea85ff0c4a18bc80c902508a61c643ec86670f4a019c78b86391fa200f48118a2d29c92f5601a8dc12442109c21e858300ce00f401f80431c463c5c89482a1124e21a25d9cecb0c32370400f92650fb917ce94d9023165a0b3444b8893125a43e410e85f30bee199a596c27704e6388c78b81e71d9d2bb611a894494eb18b41308e7e94df1cd45ff4a5faa364bc47118f170382530c4368934945708d487949ef889210324edc02d009a4c04100807e8d73)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x408c43788950112404439086ab059a1a141388f5d01524c32044c041092e3e7480f8ecb0c3209146e0801f03a24ae443b884728e6408c437889510ea2344436885521f2453469d8d3f09ce12cc803840d2a12113c221852d00e60644711803f256e3d741bd930d1e2e09c49de819905923fec321831f0752154405880b711da022426441919d963e741228dc103a226ec00f92b910da43e48a691730a6a3d7478b820b0d0a010c139800b0436066423d89dc80e702a4020c219008206441338073005202ac04a808f043a09d439b944084eb4044711902309c2131c503421d832201cc01483768323039c039821d202200a40c890cd01562944047809509ea278427584f913c647fc4f3419180e608748088ecb1f3a00a411a825d01423d7421290190e4e074c22f8275087a06448038d0b0c56508c243847f1e2d121e0e98273086911fe028908b27b6058221ac6150c7e035c494892b229a21bc0ce81838002060a0c8cf9d032210d213ac61503a61c9c35c94dd200e009c22494d7266e10d42758275146e464c88d86e5147d117e80c86151f3a074c80890230eba1ae421e935f125224ac87c886f003a000c0c1442584ba3d7411a931b200e1094811873108be06e47d0445f8d7210f498d9007266e273427c81f5086a09cc78b4425805234f46a0871504f210942318473086a06e40e781bb1fa23c5ca38812f0ad510d6968843390de4daa212c029077206e40dd807f00a23c5a1dcd2d110da453487c91950dd63c5c71181f5279d08767658f9d0052177c10e90cd1eba109481187350d7508762ef83b92032074c273869f046a09747ae842520461cd45ff851f1c4610f42338277010e401c96894d7266e21b42db929d21f2245c10e88e30d121292212c3b9203218540e98425087a119c9af9007125621bc968442584f20ee480c870f03a6145ca6e84c3200e41d43db92d087731d0ca8b407381ce01ca1bcc4c72a6d0dde133874b19e202aa039cecb06f2406430a881106ee40446e0807304ce34f46a083b908f200d4315942312be1a3435e43b988a6177c35c95290e6e408c31c8667125e214403589c705ce05dc5144379aa3e01ca1bbc0730e965102039c0e700e501e60108613152a30c49af40739b8234f46a0807300f20ddc23c80351a1618ac92f85cb086610c421a908b226e182c35e80a1233242b43b492e886ef40647ce8dc12022114c35c8a350eba13ac51b86e9178a27c47ae819184ea3fea03ccf9d1d96188403c81910c420ddc992901106ee188469e8d4120461c5424d924d0b3616bc89c4377887a074400f87010e6219cc81189bb04ba3d7413c929b059a001c9a740798c423e748088ecb0d7253f43228731200e408c03c8191846a432c52840798c3e074499f939713be21b4003825d21f200747ae40739b823e7476581d1003e177c03990190c2a01e421e81850c2a074400f887510ee21444888a9526be388c537902280f33b2c30a8dc11f3a074400f851f0e6a408c3479007289a4d7c494892b125e45344378851126a2a5411a8a511c4631ac27f8f1680e73b2c7ce86210e8601cc11a837680e71684803861f0bbe1d0c28f843d09ce074400f869f267e535c99b886d10ea16dc94e914d21f2214448b8a9511c6388c2528a6f090e408c00e84ff1eba3c5c1538bc4808308640208073177200a4a258f5d203e177c69e8d411d9608fc0c8807920220de480c871903ae07047e88f1725e24a1402887550262422c73680a1176d0de62ef8ecb00f240440dc802928963d7411f86190d0a34f498d9007004e12741bc843d08e6103446889391cc21aac81184f31746290409791c92a2a409478c8ab086f34c6c803849d0052512c7ae86850d724f3c380873b1c461aac85f902280f306e40148d3d1a8201e480c81d703823f4478b812f250a014409a807f170a1184178c32f0ad5064680f802928963d7411f86190bbe064480883b920321c641bc843d05e227343aa92f11e2e109406b42f183224044014944b1eba08fc21e811f200e18641788425925621bc0c04379a032404480f802928963d7434284f50d720b8c3aa93cf25e20de471143b9a636401c08f843d08490646014944b1eba08fc30c868500f240640c8843d08ce401c52f89352046093e43b891106bd064603c90190052512c7ae851f0e7e408c31c8191279e01fc711805123163c5a0c8c02928963d740f682e31e2e02ac8c58aaa80f31d44a8b4073808200a410c8f9d00e601e40dc8dc52032071c0ee8f171fa201445e9902500f64f0c0988b6f1cd60ee450440ef881a009473540d5825e01fc230846f29ed01e680f8f9d0bbe01e48088721005239747ae88f50d0a035421e80ef20321d7c30784fd139a079c78b40efa022407c98d8201200e12744e440d58bbe01e480886b90ebe11fc10089c880f33e74014901f1cba3d7447a8079087a11c42dc90191c461c6c04385f280f300a472e8f5d1f3a407c28f85170986276c7118079256e40643ab88890dc21ba441f80ef18d101e6380820127364e2c39c825500a2408ca5e8c2c80e73e740208d3d1a823b2c03981b9039e074c0dd8fd120323c5c028938928e20cb412793cc80e7407c7ce8ecb048a010410c8191087a03548088721023e401c98d875f13ce407c7658f9d048a064421e9011023e401c98d875f0bbe) (ReplayFast.packedGroup 6 0x10c0df864101fe0672045c01f0c3244a471191670dd5022630c804904a2022478b81bf267e26ec4368205229a3f441818ffa8113024c0248251008207bc14d89bb04564e740ea8fd1064e4b92024c041092e3e7404480490116404404680ef005a18b41549019065e08d40c781b903ce3c5c13a84bd200d09d631f87270c2611243338929125645344658269081a388c000917304e90cbe045901105524064077808d009202240208f9d0e4e125c25e826b200e06e40f381fd0c26112478b832f0c7e3d743338b2d063724a4495914d11960674000840c85531094077c08d011640440248f9d00823b2c07790190e4e0aa411a8a5106f645cc25e8bc51e2e388c803827108923382154cecb1f3a03bc80c81d3011640440248041092e0aa2077cecb009202340778257846a51b2077c041011201240468f9d01de3c5c0dd87310c8e125c25e9007266e10f447b40ef8e62191c310868b03ea359c76790810dd90236045901100920224020808d046a2cbc11a90231f3a125c69e8d411d96294425e9007004e187c077901903a6112420691db26bd03be25f84af15be1a445e28093005212f431080ef056e01340a9913d174e1f2c3258d870dfa19aca3740ef8c422f14028938900e603ba046c08b20223e74811871500920224020808d084a406412b8f5d0d0e12f413590070372079c224861309fa3c5a12bc08d009202240168256811b022c80880491f3a010424b8ecb011a40640e982a9897a548c803408d9d96022c8088f9d20461c540468e23055251dc78b42a99d9602340248621011219349c481f500360ad40448051009203be0148adf02a6479a046cf9d204601240448041092e03bc78b81bb097a02348038f5d266e10f41dc408d84ba26ec104808c81df012404480411a7a35040fa93890c9a1884014808f279e045c23184730cee15ac35687912491022e10e804880e707d451c40498092404480f845f2032183c7ce871b00e60224020849701de0aa478b81c70c7e022c11a88f522e64c34711827104d2220c8a689111126199c168844918da401c0fe90da811711640458e2309b63d72154d01f1f3a079c76786511c46006c1548f5d11ea1042077c45f00921d7c8088f9d203e406438d80730112408c34180ef046a23d40498b151e2e071c13f83791c460c6c0fe840312790c6e7e8802d1f3a013420380191ff631b418b8a1912de0bfc9ee40efa03e012422f875f1f3a406438d831a8093117c03980890082407c80c8f9d0e3600b424b8d3d1a8212d42599007009203bc11a88f501260dec8b9930d0d2e3c5c711823104d2052c43d88db11961f2c1bf83ab17a607f48759025097239aa1d5cffb1e2e3eec18e8fd1066a527450c86310db903be25a860f1f3a1c6c24b80ef1e2e071c31f808b1eba095419781fd13750cbe12a808c81df00b469e8d4100a2079c9c88ecf0ca201fc03d810d00361444281846108de382c2b590991ff6255c197815307464ea40464049a00e407c80c8f9d0e3600b469d8d3f20461d5c0778f17009208d447a89a3075607f40c543aba0463e7478b827f2032071c01682b71fa2024c7ce8d3d1a8201342038ffb18da0c5c8458019143225bc46d82ff27cd012613f81c70c721a0c307871b0fda1fec22684411266211c8a6890f0bfa226c076819d0da21e2c3e082cb0756012492a87f081df00b480f8f9d00a2079c03f807b087a03bc23dc235031503be30787ed0ff6077449b8fd121c204c4077445f80e610966e280888753013403f408b8d0a09cc94c945e80e73b2c039808b0ebe407c7ce90110e42091418d4073a03e3e7404590110e42010476582450c32125c1d48f170376109481184591c4601cc7ae868504e61aac499893721f2435c9c38003257101ce039917288b31c8413e8d29059a458c99844258376091430c8e6104fe24cc49b914d21ae4d5400092b88753407c7ce808b20221c8476582450c32022402084970c9a07d400d83a91d9e0aa47118f5d08231a1486092b68753407c7ce808b20221c8476582450eb60c6a1bbd1b528dd0c6e02080a913cd022e80f8f9d1d9609140448041092e12cc803808b2032074c5da852d0eee358a045cecb004e407c7ce82450c3234ec69f8659024a3c5c0dd92b9266e2ed443688770ae2453487c884728e6408c18d8f5d04de09cc4dd938700960824003808b1fa10c6e27380611a7634fc4098e2304fa011c9de804b0332190c22c88d512020c7c7fd412580a207d49c54089824a039c0444275833a09cc7ae421d896e0102092d01f011237047ce8125046a23d413a9011043a4c341bd82711e2e461480c891f268e1f6210ed023128a087213acdc10082125c2599007043a408c986837b04e23c5c3eb91852031087680386171b82010424b91852032077c10dd44d04334ce48ed835e824b407c7ce812520221c8403989e70ebe46140444125a03e02246e08f9d0082125c25990070c2e01cc8c290190e36077ca268125267102367ce8c6d07fe2772045c61710da21d48a690f911a206649c3913b08220c6c18c808b011a16fc3df8596832307a45ce40899b8201040448f9d1d96074400f8497096e12f480890070c3e112c99b840d046a29444698853152a019c711804318d63c5a044c041092e3e7480f8ecb0c3209146e0801f03a24ae443b884728e6)) (q (ReplayFast.packedGroup 6 0x406402081b9039a063c78b800d29f50106024803d0116010453a8dc1092e12f4984826b200e40640f181f7162e008499c8f171fa2232446980430c7e53aa045c089009200f40208ecb011606e406e8dc125e23c5c0e08fa1203103fe014812e81bb3b2c345873700c206fc40882f71e2e191c894908124d9022e01e8089009201040458dc1043a3d749788f171d96099c06e8e2328da406431f80ff27ea42ea06ec2670e6e0a943d182eb04061002045cecb007a010406e8f1701164044021801f092e12f4803861f089647aa10ec03d0112012414f8bc481bb3b2c00f8089007a012402082a30ca22ab4246808b267a06cc0f7901901fe234443a94628117087401ec0890092010480f808b20320374765803304be19c406e8ecb04be00f45828dc0807b0374765825f092e00f478b832f04ea4042197c0ef1eba125c25990070fae0a240898e2284eb1f6449588cb2672169a089c2a50e7e135c67b94c910d2044c6d5403d80c20a8c32881e30366436c01e9007289a4ce4010932e81bb03bc7ae8685092e08fc06e8dc125e23c5c0e092f11e2e18fc0778f5d047e1a14307918b1c460a94026886909ae404438c86ab225e24da06ec60f092e1ccc43a887711a2211c99c86ab200e1c64259901081170224024804101163c5c323873b203e4c2476580ef1eba1a1411f8275037206fc6e083311c462eac44480dd065e401a06ec02701b90cc601482a5009a4f3c5f2941f271621a423591e9091a167c2604275a6123b2c0778f5d047e1864323873b04ea388ca61886d237624d46e09007040e0cbe235867884eb4c24765873b054a0cc47e882751b82081c1974275803e4cfc43a885104e90cc6102832f95920bba13ac04326ad03be14f86970119022e04480490e76010415181ef01520baa044c0490082408c044808b14ea3704077901904ea3c5c0e686391b82125c25b84bd2022401ca26870d0c260406080933884eb0124044808b03c609aa077c04901122f34045c08920460104765808b203203bc78b84b7097a03fc808900711a21c34224892f01ad03fe30a8497096e12f48089007004e27ba077d0230116406431c8ecb0c2a02240248041092e03fc7ae84b7097a4044803870d004e112420688c911a2243c4978cdb0cce388c077881081ff09d4044408b9d96022c04490230092010424b8745235e3c5c07f94bd096e12f48089007065e3704103817c865f187c01381bf0086112ca03935484eb012414d8bc482fb0baca7682b881ff0124044874501161a446c340dda1ae39c2045c08904ce0122044d0230092010480f8089046a03fc0458f5d047e50d2045c235160a08d480f8683092e34f46a08ecb0c32024c2e6814104e20a7414d8e231e2e011c320808b20321c0c0e080dd26aa401c43d88cb121654243b9852d1ac5022e76580290b9a08d40498d3d1a82050414d8f170c820a7471180471ff609c430c8683092e34ec69f820704ea05f4a4f808b0c3604bc80892d50e0e131c3698941127e20fc87081a1063e0c8418e832f28b6401a197d509081a242c2b88775087e1ef448342758c321a0c10d900701ba12cc38390108437009c9b940ff811208d4811901f0092010424b8dc101fe09d47ae8033261240643078703065e19c410d432fa612406486d84b303c6404478b82a988a633b213acdc1203e1a0c0248041092e43a478b82752032183c38181cd0436037669e8d4101b909d687f804881ff370404482352046407c34180490082125c69e8d411d96186411f8f5d01fe3c5c0df827520321c0c10d80dd8966037480885011c4509d681181bf203e022411f8f5d003e186411a827526e6388a13ac049008234f46a0829d116a027c302860901ba09d410282eb0ea2173447442759a8234f406e829d013e09d46ea40dd853a024c06e4275853a1d4420082ec81ff407c0448ecb047e3d7404986191b8208d481180490082125c69e8d41053603fc80c881101ba086e6e0821b200d03fe0448235203e08fc7ae809300920a6c11786050c02408c0208d3d1a8244a40f78e230cee1d4480888ef200e037625d81408113408c80f86830092010424b8089203218e438187fb126624dc87c890f21c2037407f8dc103f200b413a8f1705523d74a5e86eb0f261b4c7118085098651ba154c1f9182209343188633204a401c25c90eb1cd509d601681f91a7a350487480511eba1bac7118d5b0542507c03f937b021a162c19840ff81ba408c02084970ff624dc8708933229a4ce480380ff1e2e247c14a8ffa81ff01240f1825f21b503768118041092e1fec49b90d7126643e48a680491d961ccc6e080dd1eba1bac71180ef1e2e07048ca40ef854207b40268869236a4f3a06ec041092e1fec49b90d71d961ccc6e0892d1266453438180dd1e2e070406b92b926b624d421e80231c46401c0498e6b009a2d2490a40dd9d961ccc6e0804903da0a6c06e808d84a24a1a044c08926120122044d01f2046012402080891b82081c76586190d06125c0468f5d01de388c375888f108e398435590110e022a82077c619009a4f3c9c5843d08d640448038e61004e2334206408d9d96186434184971a7a350412880930b9a0504138829d0536388c78b8641011640443838e61098e53cc499408b840e1d4455040899d961864811804901123d740458f17297a) (q (ReplayFast.packedGroup 6 0x1854399887712224d7c3d0843d08a240744b99000811700f402087570c6e024c73d82a700ae1f6c06484d31986110431b814507e228c42a78af313a23cac5ba4089811200f2022d06d035d010601e8637012601043ad808b043a01b466880451f263e5c6828f990e0e1a0c27a81410b8e17845bf4045807a0104045821d00da010c220853509fe22044288331048a1a0c0228ec10a02130c13a8dec8663402c762801f00ce10f422594fd200109d601e806d0d0613d45df421d808608d410e8f931d3a3e5c00f91bb10ea234442887dd1f2253f421e8066843b010c220809720364034763801f237621d446888510fba019c801843d29f9025e27f827f1829022e01e80410eb618dc0458f931d3a3e5c7cc8eff043a08d41308e07012e23bc7c8421d803e3e4c04991bb10ea1f5446888511f361f743118f91006a53f4213843d0db6087454a8e06843b0a9c53b93712595022e01e80410c6e022c03682f704c211043ad8637012e0cc413a4097806a4332045c03d088201043ad8235012e10fc10e901b1d8e0cc4045421d846a00f402084410eb60874198c1f313a1087601e844100821d6c252821d011653f48058e1d20fa3332045c441003e087430c91bb29fa21d421e8851152a022a04bc03d0c6e08d4220833101260a9c02b8a7720da0322020c03d0082025c243806d1f2e3e6438286831a0a341c31b809309ea455c0a090790b8e153c63c445f81a603a204bc46d0082168401e845f0882025c26b4535a036091476340978882168422f89d10c6e4334018800d0e0212ec2618bbf012e50648f1866d09d714bc63c446d808200f4243846d1f2e3e6438286830c8213ac703935b052e220c48986d10fd63e3a275c46d1f2e3e6434187051a0a01b46688637012613ac27a91570282153c83c85c7104113d6320827126de2d1474f44eba19a00c40068f990ce6025c26184eb052a3e3a275c6412a6a4dba26dd09727cd11b6220846d09af065426d8e1d1bf2406c26b935a89b701b41228ec709fe09fc26bd14d11260fc4168446d8c6e433400680310976130c04b867308da497428d44bb80da011480d84ff04fe220c48986d50fd63a7a022c2451d8e1a0c02240978a2e025c5ef44878b4208d422f8e9d1f2e3e6400f95250c321a0c43b864f0ec2450c1dc445f846a121c38f823508be121e80d8ec509fe007c8de952488bf08d40448ec70d06190427f827f0823220c8a6891311260de6368880b0595022611a832e808300f4020808900da0de42088f971f321c143548b8c882300f42208379007a022403682f700822e3425d86a91d890de601e808900da0bdc2d0863703e6098413a8e9d090e381a13ac44106f23afc7638ded1d5e008413a437980da117c22642618126015c13042f7882239ea130c389054e462445180c88113010401e82350112098417b803d0c9a0de47cb87d504a63e6a1bcc44113a1098631b8a3906f23bfc38f8f10811308d4020808904c20bde77f8f111e261c2421f42618b4207cc1308e9d1d8a3b1c38482f684c319342d0803d043a381c1dc8623007e16847c89313272d0876220801f04c2187c10e808b81163822044c041007a022474e8ec51d8e39ec38484c983e61296757847f87da0ffc5184089846a010401e801f01123bfc7888f130e121864234c3f12325022601e8637012607cc1538a7726e20ffc04444418e3e1c4c80d4089a17200f2020c03d0c6e022403684411d3a3b147638e7b0c9a01049528ded050a11a474f87eb08fd11a63548b508083168475f80211d8e3a743808637008207cc6f68eaf04eb00fc13a4441807a02240368cd10e0218dc0498411094a1934952844d09763e5c2348e9f0882208c201816d02ca0f84565447fa19a00340da8c270d522e3a220cf990fd63e0c1ff844107b62e043009079046111a66828093273a455c23f8f8308d2050225dc03d00da18dc952844d0c9a334422f88231d3e0f7c201816d02ca2b2a252c03d00da1c0431b81f30082113422f84879f2e3e0c23fc03f003e049c03286251099117e01f801f00da09147e5901b04eb0fb4142827505a1113670382451c39104677f82451e21010604981f3054e46240208bbe81131c0401e823501120de4208843f9dfe39ec7888f131bee46ec56e82fa882308d438085a1007a19342088271087e3a747628ebf1bda0b340108897109e1f5454a8ec9087a348a21fc271003e10fca92886f112a0b3422686230771116649a9000889b19346838f971a0a208c3ea8f9b0cf64b5c2628766887f10fc130821d0772188c220c3ff1f063e647c787eb07b613145c0443f9c2e381c70f8e15084b24d456e9186882300f431b939d01264dc48ce803c87733e5c1d5c7d51f350dee70e87d51c410de611a863714720de2044c2350e0200f404483799dfe0cc673d8f11065f46ec169c86f112a03761f882d2811308d438085a1007a07cc04480dd05ef3a7475f8ec71d5e37b401082fb007e09d644b884f26ad037611a870101ba098600f90011f8a3e4430c808a81bb08d449a887510a2187c00f870101ba00fc032821d024e3e0a10ec93510de225430f801f05f6464c1f68fcc81bb007c11a8e091c0e022e1f69192811307cc01e863701260a9c02b8a77009321a4020d3710a1a0ffc63c403d8092022401e808b14ea09843168dc121fe) (ReplayFast.packedGroup 6 0x8c4fc82851ab2385c6f3805108ce4f6c92041838d0621b443b890f1222060c1428e1b0c724d7c21e88050a32130c367418390de22545aa8379059618e41f68db903e23f22056c5a1015a060c1d58e1d20020f569ad91bd12690eae13f86410b420de449a8d291c2d060e7858df7126a0a14437889507e20b2a056c5a1024a36d449a886f112a461c6d9408b846a00f42208041011636ec05683ab1e2209fc7fa87eb230e225c44990d7107e243c9aa83d503050eae11a863701260cbc09290130c2a0eac2e3815d0a3e399c21e846700464d7c8fd9524815b01046dd804d046a00f422086370eae01242d0938b1e224004104827f126a3f2c43783ed2219022e01e86370082029411a84410d0602b4022808b04e2098420484250c820de495c800108224d52045c6370882011430c80a5046a022c2e585c702ba147c21e8427088609fc5aa8b7529fd110e787842526be10fe8fd8934884f16842388e3b1b0a549406ec64104fe0de2045c63708820114052809301160374212827f16aa083c1d58b98884b3c2c6c2846706f7536c90840dd8d0618dc1bd8235012624d4436887710de45344878847112a022424f87d501ba337c6c28b99028a08645e7408b8d06029411a85a1011624d4436887710de45344878847112a022424f87d501ba3614238840f809a0f26a6f807c808b024c153832f00ae0eac2ce85cb0b8e01145ba882126e21fe432981b687570514a45437baa7e326a10cc4d90a9e42e2056c235007a110402086370eae16840248219015a09c4130c2610c820de449a92b91fde00048c3912d26a90de6341886d10de243c44a837884c33c2c2128f088433168434182350b6a172c0ae8e3b2a4a21b4437914d121e22543ea80dd0efa3c52056c5a1014a08d431b8093011624d40568877108e0222045c08b1b6902b63418235126a127c436886f229a243c44a87d5015a0376320827f01da0b2c5a586d0815b029431b80931b0a022e5cc8471009a05149088b4902c101263ab8093054e015c51c8a7703e60122020c03d0082022c3ad80dd092e3a747cb8f991f261c1c34180ad046a341468386370126086413083318b9a0502130cf970d0618dc15384f51dfd08667cb8f991f261c1c08240dd808200f406e81a58a6a054e054806c81bb022c0a98ec50d0632fc01e863700821d6c22080a900da0374668809313a217340a081a509ea39ea0d2c4410eb613220a9c08b007a01043ad8441015201b4122900b1a6218dc66880930b9a0504138810504c23c4474f84ff07be45da082c44d24523332045c041092e12cc0458e9d1f2e3e647c88619020a3e542288218820b022c01e8041095212d47cc84971d3a3e5c3418705015a04147038619003e054c9b98efe82a700f402084a9096a022c32684971d3a3e5c7cc86830e0a02b411a8d051a0e18dc04980a71d3e1fac0a986230755054e0a084db098a16cc4e981a52115041611a8f970e0a1a0c6828d070c6e024c10e81051dfd02b630c933b2375022e020803d096a12a4259849702a6022c03680ad0a6a0cc47618ebf00f237b2198c245089a404c03c9000811712cc24b823501164054763900308a24cda0a9c03d0882010425a84a90966125c0a9806d0a6a02b4198837a870b220c8a6891311261b4440582d086f712d401e8ec5197e01b466886370126050474f87eb07be1f547648623098a100c5194331807a01b4226803d096601b41229001007a187c142806d003e3a7c1ef82d1112e0c8686b818484eb100c0b289ac815b01b429a8cd10882139c31b8093015a32fc762821d0d0639ec082c4f5028102b6036853519a2110431b8093003e09146988d331a5e400430f821d1e2213fc25d887b11961034221844f028213fc43f88c104fe02b4036809309ea3a7c34084890d920f7c11884cb06c623ac1e483c7020a0c84481421d87124d04197815122f9054e01e8041092e12cc0458235088209d2045c2350882022c7628ebf0d06185c35588471136461c75e408b846a110400f952510ee21bc4238895230e3fd4044c61928e5010601e80410112022a06ed4a100c214d406e8ec51d863b04341860f0c72114c9af89291256453448788cb09fe1f7417b8ebf006a054c6f68285098e1b4a0a9d2a507124d048c48057042a054c34c83270709037600f82452016404c229861526be2c44495408b8c6e022c74e8f991f2e186400f8f95219a00c401a8e511f2211441af892b10de232ca34840f2a223e6a045c06d0eae14d40458ec507e2100c638408b80da18dc122808b202501e622880788117185412290cd006200d4733900108a233bc9af4089808200f411a821d0882022c13a803d088208d40448ec51d863b04307845326be244444d80dc811300f422082350112402c80984530c2a1ccc8fd935e865f0a9c4b0408b807a010411a821d08821d5c030808b032a083c4e8421d9d3a3e5c7cc8f950c3246ec3ea88771f3624441af843d08a225cc7c8408b846a010401e844101160cbc80d90151d8e183c10e432f88820cbc7628e1d20260bec56e8732865f1104341832f1d8637b431c828505f6224c48788050da10cbe2208619237621dc4378911112a0bec70d837b06be10f422889731c2d022e01e8441046a022c13ad01b065e3b1a10ec01f08d1022e01e8441046a010404580892026)))) (q (q (ReplayFast.packedGroup 6 0x1fac36883211281022601480930eae0494074827c809300a48668636808b000401e80411b3e01b4022875b1f2602a47cb8f990e0a1a0c74e80491c0e140477f80891f2a4c6c0fa8f91093a2e32044cf971f3218640698f91011224ac3d0835f1f3610f44b940899f2e21bc95c83b90046218472840498e0a18641308f9126360c747ca843d06be1f544958f9b10de218495c80231ca1011601e80410002367c0148f971f321c143418e9d0092011470380890eae3e5406e80511dfe0a5ca9b8435098610f428c40dd8c32538c1e48f91087a093c49a40898b4204947c883d51dfd012630c849709661aac86c8f90808b01040008d9f009a00f40148f971f323a7430c94e31f2224d443b891107720114207843d08e20d7c7ca4045800201046cf803d005218dc74e8f970c323e643418757009211c43118eff2422193c9eb91408003010401e8637088201143ad80010112037429a8259197e3b0410c9229199a37b212cc0dd0a6a00f431b8041008a1d6c000808908820914698900b020a086611a8029009a17348458e9f0fd60f7c08f8c7b173e054e62692ca823f41e4a0b40dd807a054c00040898306054a000c03d008218dc000823508d1012e2038bf6800301143ad803d088201040008ec51ae63b1c341804b1cf609a4320844e809727440f884a4800300f4022875b0882012c08f80012036403470f89d1148a1274801931b202a4b7c78981f10f523f32000c03d008a012c08f8441043200047888e1d0c8234a2000c4430d060964044931b084a0de495c8001059a225c449883f121e4d5436984c71bed0226341808901ba3c2c2808e1684b3110c786864106f224d495c8ffd00464c6c12c4219823e00a4036875b088218dc0498051003208648058e1d050a131c4fc89d11496088c0f8854d20e63fd41ff83a2843318641698180834b2d2403d411f8eb6110431b8093009a047c80d900d034a3c4c13090032636405418e843d086a09c45cc80cd249a166c10c88b8863b00a41bd4261893a29120d2c9d103e211fc7e6411f805218dc3ad8441023e069498d826904c2404c7888435087a0dea134c27f1e1a543c2f08a5484c31a0c98d8425009a024c1bc92b90002008c12c89f904c2032c26186d31282243c41f889326aa461c7844261818e03648598e431cca10f421a4259a012398c43087a1201d06960d290011e2224d413f8432834b022406e8f0b04fe098206ec935093a0374786411f8eb6110431b950f023e0a0c1d5863701260cbca878073009a101c0d282590c7200a487180d900fa397c21e94b684b33f241f685e118ed069680487a91f8d047e1538b55050253fa025c045007a11040208db71b7636f40258d59050a131c16688971126435c42a92b90002000c059404b808200f42208dbb1b7a012c6c2806d0c6e024c1978057014a4a82069c449023d012e30c864104fe0de40c04045807a01140d2803d008a110402086370126034c11a8cd104d232fc7628d730662012c12c81250eae3b0c1d587a91d5d09666f682710d0639ec320838526b5012e31b809319a208d465f833104e23b142598ebf0c2e00a43418cc1197a12d4254821d1d3e03a473d87eb07be096432086d11d86250441f90c90f4e1e743d080ed00960c7418f87d1120d09a66688235096a12cc2208637012609146988dbb200200a4013861f04d209f409280510eae422c74f88db0fd60f7c9f387c918f62e7c140c1f107fd09f6226937305ed09a631b809319a208d41228d31066200a42599001096a12a424b804d043a3a7c17b87eb07be03a412c901301ae10f490893cf04d2083206bc61f004e10348ed80d684d304c491e4259809a00a4238938b2422082493084070a3a31ec84590ab282d03a602685070a22032c871921081a700f40a98044811302244998937229a435c49a92b91e160004045c27f26a9011601e84410082022c76385351b7a00a40228e1f01a61d5c80a80e91e2609a431f887b10de109a074c05129c6400c49a886f112a03a41408ff681d309647fb40d38b4204948018f13126a09f42194045807a01040458dbd0c6e00a429a806d1d8e11040228f1301a6103c21e847108ce4054801843f01ad034e020808b1b7a013401e8637012600a429a8ec70eae168423890032422009c49a811b10e6217c00c8b4901a603a4734404580920112045c03d008218dc045846980da433401481839ae609146dd408b807a1104020823501163b146b98683030637b423487571d861ea475783ab1cf620646744469850a04942388e7b2a6e33a426183ed0a2e3abc93082090101060e0458ec50d0608d401e84410c6e060c0228e7b0c8209fc227cebd0fd6461c05686d0830701040458d73009a3b14341803d014a08d422086370eae0124238938b1cf64844104864104fe4984757851707da130c16586d3015b244c44d408b846a00f42208041011602b43ab8183084a113c70e8d291e21113e221842506f2109a221c27f050a37da213c935084e110c233924112ca147a221ce171a523c2a213cd851b724b7c6ac44258c72190478741838c6e08d405681831b76404c3d48fcb075707c44e84183814a08d4049818304e20eac49a842508220144a714411882236ca212cfef08230f7c2018a30875721bc1bc88950c72461c7f941838c3208d40c189352572) (ReplayFast.packedGroup 6 0x2043268d9f1dfe072416742d38eae3e5c0dc820103d2367c167cf991dfe1c140198e5d1e5e20146a342cb9032205c5be42c78eae09a631384ea809319046a14045807a00040248269008a00cc054818a808b01142208c4d0b09011622080448583157c2d487f884fb205c4fb4275913a31e2134c04900021d5c31380a92201098632b9274849f02641974233903228c210cc12f080d03a640f878081c331cc4048c6e809303840248001007a1d5c22080e9006639742018218843b49848f28080843308649308584843301eca0f938d015a0b1c5aa40e98eae07f4220858512ca50143be90170f523f3a070c0491b8a0002025c81718ed01260248001007a012c07080e91b72071c6c240e983be071478740e1807a000402480e1009700cc72e844101d20acc056804b16aa45bc3ab404b8066397407480ad05661104025875713f1025e40b8c00809700cc72e80e9015a0acc22081ff01ba0fb402580331cba1d6c2d08673088203a40ff80dd07da02b415982190a1a31345f8809717de2fb4050869511c22fca10cc40717e905be40b8805180503a60198e5d0882023c055823502de1d5c10c80e913a108662208819043103a60748c4d02de1d5c220858481d300cc04780ab02de1d5c10e82351cba1104074823323ca259487e824e84671d5c4108441046603dc5b7824e81d300cc04780ab031205bc3ab821d046a39740748b6f2846108c29d925d104208cc22a8259a4a61e3c3fc40e98eae110407487e7049f1df4a0290171e2a40748028f5b0c1e1a1422884fc81d320843f482331e021df4a0280e8846720dc1ad416f843a00cc0b7421d811e101c04b42199b2236f46c282730596225c449883f030f43e48ca4183902e20149718c8708ae401204bc033015608d4500844107da36a47e680971e0503a678a90211a8e3d6a024c049000203a401e4153902e28ba070c03301c103a60dc8033287603a4201815281d30f7c0744153888200cc0708757146104160828db903b63f22082c1df03ba36a2070c1b922dd0126000803d08820124070875713a103a67fc87d51fe903865ce804983d2079402440dd9c123f2c3658f40815b2e4c13c82771c3d014e7aa90130d96386a024c7570882101c022c3f11461000601e8637000206e40228e9d015a012406e8eff257a3e540298f930eb63e5c7cc8705037202a403681050052024c1bb93ce80a7341468380a90305012602280531f2600f40568049046a3e5c7cc87050d063a7400080dd1dfe4af47ca931b1f22009c24e83d081bb00f405680290c6e024c0228d051a0e3a7400081b900a203a403d807f0032422c7ca858b1692038408381d7170a0c9c7c14053815a011474e80010372037477f92bd037a3e547c1938b009a014a06ec045015a34146838e9d000206e407480d51f2a075c7c140ad808a367c01e80450c6e3a7400081bf1dfe07647ca81d51f0606e451c8d070c9a208c703816d1f1e100c0b283e11359011600081b9007a1104022823519a202b406e815305ee4af40dd81c31d863abc65f86370c36060c3ad8d650b09060e04983312716013415b4153807a000402280ad01ba06e431b80510052024c03d811f969248f206ec061046a11a431b40d3848a404a056c03d008a18dc00080410112060c0e881db1d5e3a7c0dc8cd10c9a208c11a92a5058237b40b68274808b00f403680a9007a110400081b9008a034c76280ad1cf64af40e18ec31d5e4c6c75f811f00a6037208fd31b1d7e3b14026938b01bb1d6c1308ec0815b00f402280d31d8e3b143418cbf1986110400081b90c6e03a4761863903ba3abc06a8ec1015a37b414284c70da6243c44983f1059d02b60288029012602b403d40d3807a110400081b90c6e074c0e781bb01ba047c7878f031e224c6c78580d300a74e2c2388053010249840988517284e139208fc03d0c6e000422080dd039e074c01481b900a203a43ab90151c3609b46968fc901aa4024263807f20fa292a06ac05100520352074c051007a00040dc812527121d6ca21802900f64984717882081bb06ec0e980290372024c02693cf00f602b47878f11263611c478580d38eb6098478640ada1c60cba022c001008a3b1c0e88dbc808b000402080890c9a06e401e863714721104022875b015a3b147608d731bda23bc8518ebe815b06e451c81d11ab236dc14284c71b661fac1ef86d5015a0b3a044c0891ae6077c761408983a607446dc40458002010401e81b9008a02247628d7303be3b0c32687d504a63b22044c045007a000422081d10821011601e8001008206e43ab864d008a3b143ea8ec90c4614bc33d85151881011601e87570b420114000844103a236ec6da80271ab218646d983df030e0a148b240458002010401e81b90c6e024c153832f296a015c0d981150c0a374c119404194fe07440dd8d84800300f402080011f2e3e646cf86830e0a011411a804901121d6c7c980d31c0e48a4263850117220bdc0f88f8307fe3a7c1ed8c7481a702243ad8235009200a47cb8f990e0a341431b804d0b9a422c08f8e9f0fd62e7c0a990b8811308d402480291f2e3e643828e9d0c3234146838637012612cc25484b506623e44013808901a609f4028908b1d3e047c3f58a5681a73a740138271046a3e5c38286190d06341468386370126087477f8e9f0c82)) (q (ReplayFast.packedGroup 6 0x21421e83db07be183c31f8ce11d8e3a2c34186d1128224fc41f90c9222606843b0822105ea0c3c75643e1a88624840da437b80da0a84a76818385960dec0c1825984b23c421efcec3047e3d521edd0131d8a338478843d186f6060e0e081cd1ae503fe064803d000203fc1c28d1503060f4462043d582c2394c3f742d39e020b4c2bd43d185ce510c0d782cf04f90f261d88e1c830701243aa8d15011e2efc88e80ab0a160514018803502d605842e5877d03050ec66f6823f1bf90dee7618db9037e3c3a12dc37b04b63c4c1438f5886f73d3c7fb828b1e1103fe00082e305ca032401e8c7917ea03fc16783798582176ca2187ff0ab22a0a07fc00105ca00f463c8bf505c60b2c05080a50192012407f875485ef4f3c285945085a71df431a40ffa8864e0c07f93cf0a1651ba07fcd8901fe096e14a828f1ded03fe7f98f09039a36ca064c00104a200f406482df22ae0bdc01e40c984a2024c0648c79250203869f387fc81930124a2580290062094468a808d05d2455c3028c79168e4d840db924306b60842024c7510e02038480d900b1d8a03247ab868700920b9c17282df1a2a4de47888641051603fc70e8087098e1404a9c86d3037a36ec49f8fcb005201ec889909306a608842948ff481ff0b9468a82df2016406c12d911d20da05140b583871fea17843f583b080933d5c3438751201634d4698870105a609c416c82dd1a2a0de478880491c3a131c2809539037a36ec7e5802900fe118c23980ff19ea15aa024c27129da36ec7fa81bf00861fac024437985ba4e3c6138c7885a70b4c17481ef06f10b4e3a8900b046a0b8c16983799e220a2c5fa42d3a252193400d8e1d1b7600fc26394668193038476287512016406c380809304a2512c68a80291b7603a417382df222202348ab809f1e221a0406481bf0a023872070c75105a6038407482e705ca0b7c0368d1504d231045ed90d1273a447416783118bc227da070c25101c20b7c17ed15705ef41e462040c98fb6032426e85671ba50386128806d05a61ff435480e085a71d4417e86730cda19a416942cf859e3c4c77b82911bed0b4e17b8da718f20b9416f806d1a2a096c0b781b305a6096217bc5b10b5a168c2ce869904a20bda17ed4fd0b5a1d4462093e30f921f1c8d180e905ca0b7ca21806d04b64e7413482ab09c2096424e837b171613bc52042cf859e107c1458e1e85a70b3c145823f1d8d0b3e7ac82971bf90aae75f823f1ea109a67a9823f1d81096e68a85ad0b3a21a404780c909ba159c4f442599cf608fc77b4189811a014e16f8c78800309641d18053007a000413482cf0c8e06242e38d051a0e18dc34b809306221bcc15580a9014e08c40a5825b0f92236a155c5c7151e3e4c2f38587216509a61d1825900a6000401e826905560b3e1678f948557191c0c4c627031109a67cb8637055609a47ca42ab8e2e0b4a134c6970b8e191c13482fd189a0aac7c78e0706f225947cd93b307c205945954259874609640298f95059e00f212cc00104b20e8a13ac81904e90ee605e8406875706fc6cf43a388060e16074803c86f7205c63e43798c8e1bd4649906e86ef0ddc0dd81c71d850dde73d81d31e1d014e01e80530806308a1afc05f21150d66379832f951e543a025c81500950c462e386370d2e191c84d8bf902961f242ed8aaf245a483217bc093174e08c2169c403216d09a6323867d174a1bd20c4d1e50ce9054e2ee94d281bb29640b64053807a03740294105a1aa49a206ec403085a03a2029c403007a000413482d300a603a42e38b7905ee1d7c93085c716f2020417b8701007a495c4b281050b8e1b94373831080a7495c0a981b90dca1b9c380818900a61ea406e81e504e62fd42e388c712ca28244fa89f30d2a27c20c4c6e50dce2efc0c4852e82a71ce4a8783f102a50b4e20182d28643310401e431fa1c203aa139c31f1bfa09cc6fb431f84ee2d3218ecd5904ee3642188d135288a0514954410586c2041406e87a900a50bde323866e85a700f41f88275900a28ca134c001007a100c07485c7118e4984134808104b2022440c8b5c84d303a42e3863701261a5c13486e70dca4c349d384950f92052ca1e91aa84d303a416380e904d2171c46392610c6e09643af850d04ea083c014807d2402005411a82f70a1a09d4049849504b206e493085c70bae1c041ad831105a616cc0a589650df609c41f88fbd202e3c5431f90b085ef34ac3d08d3885a7171c93085b112ca4aa213ac6970ca21bfa134c5c7118e4984a1282598e72543a074c81902a501160168c98800309a4022803d000203a47ca825904e90b3e3d08f9b058f49742c0877c84eb1e848a28f9a84b33e547cb8275189a3e643828259216d09d696582598f423e6c31882592819012e40c804a81d309a4074827523ca19f213ac045000207a477f82011b3e03a462681b90b8e09a47cb8f990d0600f438282750fd242da13ac0431a0a341c0248d4704e23cbc12a8a9e81d301141348001007a3e645ce81ff080e3e0c7cb870507de012a070c0e901c109a613480010eae2e740ff840684d31d5c3ad803d000209d4289826884eb00043ab8045007a0b1c0ff827524c20d8213ac62703fe2a8c01e8c7904ea189c0ff86691b4e2f6c1ac4275a3c209d2163c7570c4e1d6c7cb8f83058e145493082d30cf6) (q (ReplayFast.packedGroup 6 0xd4c20040af82320b6c16b82df00820a8c05780010d7609ac25e84b708f225e417a822b07be103a08cc0af04e2010400082c1080609ac165808904ee09b4028802923b2500c2c5804b18f20e8c6228c270eba2e1406a9327023216c41ea42f1865a0bc2136c26d1a090b06074859918821b9c93d87ff0af616745f582b18ab2148213bcd2d1a0e074c661427384d6022212dd44318f102be000825b0c4202ba12dc25b000217ec02042618936295212dc0e9008207bc1fa42199d8e37b41488e8a841f3e6c5bd8ec882fb386c13b8f54820b2f1405640418002010462085990dce1b940be81050d661ac45df4105988201042cc80010dbe1a2c082417d988201042cc86e700021cdc5e2827280830004020817d20f22b7a0bec17d259508362e692aa82fb05f40c4c40318f1004e009929082fb01040008691031105ae04990ee80830004073817d0562096c0be8c41000201040b586ad0d6212dc188875c82d705f462080e905620004020820f04320834005835704c205ac5f242618eba0b042ed83770d5e1acc1d5846121aa09821d5c54d0a2d0dde01480ab1a2a4804845809529c6172c2378f190b6614849294219841e05f407483c90081083e0be8c4101d20ac40008041041e4a34139808f04321abc188d0d50755086605580310052082c946800b0d7a12ac542417d843205f412dc25b012d08ae39187112029086602082db009605f602080ff85ce03a2020c32101fe0104014837701d2000410c82b1045601049bf85f5154205f432583112a7e329c6828d3709c651e20bec5f50cfa11cc96a40ff86ee000413380ff1b0e1814a3e40ff82fa03fa08fc0a3023d0dde074837700820ac40148219188210446d58be488230ddc158827384e609f21bbc00101d21d143a582df05ca03fc12d816f005214bc3ff86b10ab2159468a847500fd0c467c98bfb1e1908ae1bb8eff257a3e52020c31100823bfa029c22b00a5103e40b8c80815b02b462d43db80a20f6c8ec408981123a746cf81d91f290fd60f98406863b0c746cf43ef83d211c4016940287b70d4c9bd43d184fe45dc27f43c98412101a1d5d3e30ff10e8e63c86e717e90e1630d812f25a909ce13991b28643205c4e7431180820eac74e4097902a025a17ec51d2526147a115c653163208aa16cc64d0df10b4e978944326f5038607780e085135364836907084b31dac85a816081c341e407041b38e161c5c80d41a58052500a0c5cf11037a3f2a0c1d4991f8d054e2259528820300c4a1340d79e823f2c11f8eae8003000440a803c800300042c2803c8193054c876404980924f247814049809206fca4d8eae809335cc0de8da88003035c00080490a220e8c1c282df05ce00f406487550ca24bc49c28479082a489c62040d780020e8c1c282e70152029c0c5800107460e1416f803d0152028c06b931705f9035e00080490a220e8c1c282df05ce00f4054806d014609a4064837b01ae060c0d2810104b106960248001074600f4054806d070a0b7c288831104d1060e5cc818325d5040616c81c107b5035e01e8001015201b412c80c906f618fc1e880490a221d54134843d07460e1416f80a30e0211e41f780ff095a10543338929229a247c14480d712861b7c0678da721a1035e01e83a3070a0b9c8ce40c9809219b401e80af8a5e3102024c3a3070a0b9c00080a70152062c00083a3070a0b9c06b82df01520404024915701924b941938400809302a4051803d00da029c173940305be0fbc1bd80490e7e19449c28ecf04d206cc83683c908a606944f88a37015e26ba0d2c48d267901261bd82df05ce125c3aa850709660aac024933908a2232448789c703b23b1476381a51d7a1a844a94101807a0e8c1c282e701ae0b7c39d939d2886310206bc3a3070a0b9c00080a70152062c1d1838505be0b9c01e8001015201b405180d70e761cfc077837b04d2096408093cf0bc20f6c0e082d913ed040607f83ef08a6271a06bc32107460e1416f82e7007a0004054806d01461c0483c944322ae04043a884b301ae0b4c0404101815201b413482590bc2273c4fb8197142d035e24b83ef02020fd41988cdf1986349c06b8d2c87eb337465f8d251a56035e22880d68203125c07f810107dd0fc62628c7882030dec12c804907a218fc228810087df327464d833105d10aae02b886880930aac8004001800201241c283ed85ce0b9488443df87be3ffc2298db487bf11242258db8809300f40008049070a0b7c17282e71a2a4db4172806d0e7e03bc13482df05ce1cec1ed806d01de09641bd81c11d163af4143831087b717844e743d18c1e1854762437b87be404a144c2590792530416c82890c2a36442298b9a85eb402476081d91b6d0ba66b98dbb047e364216cce8b1cf60a246f6426984d2402a167c2cf1d8635cc0f08eae859f0b3c0ea81d71b710b3e7e481d91b5106c680a8f550522386a0d7cf4f1d7a08fc7fa40498092000412f8033035e0b9c0c541af809200cc000825f0156023ca25800104be00f40d782e903c60b3c5fa41af8002097c01982dd031506967638ded05323af20c1c04d0056069207fc3d107e903260d781b10026443a029c7f926c208b2024c03d0002012438080c901fe09c416c82dd05be01b468a80530fd2510c940837b07920f8412c8183008e00a4055807f002e) (ReplayFast.packedGroup 6 0x4a105c04f1061041635286a91675034608585890b8e013c04493c31e0225a4233854b23d9026ea5590e30fd2004e0278089001a478c418400d9532004c006804d01b9013e79f804f1056283a027c39b105a0fdc1fc808910060e2c04d80d1009e2822068c7bb0a5a04143be896b01a22ec435d920522f61b0450f8276809f171c2eb85810d7e1b34027846702b64e8204dc39b072e0e2c04d84cf149e1df450480d18f7615cc2df8777020a2b844b58bb113ae4814352870f1f65026e871858922f6270c524809b1411013e4b48527010201f4915804f0649026e2df87bb0ae60414570896b0cbe2ec49058b312836317a044c09b14020e6c068808904da133c1058a0c84e729a403a8aba8417082c97d82728503281413ec075134d09ce0ad8d6884db0e6c41583970b8e034419f8089100645ec139826d141a283c13bc78713ae281c50186a50d8613c4610427381a2082c1a389fc84170cfc105898c84db175c4e18a1f0aa6155c2ac855b17ae427c19d8c510ca20ab437b42678b12492a12dc5892465034604d80d1140108ae5a181048433296483442158c024bba107c7c306e10346401808907f20fdc4158a0d041e082c1cb80d1042a056c8ef4215842a283a068c39b0d9a1afc068815b0fcd08564c6857f134e27fc5b089be841f0e2c50480ab141d082e0ad8136836f45cc92d40d1842a082c232864d01a105f62878d4e82db1e248e8410982ea26aa081c1711605026e08483cd0112533c2e38803013605bc0a28c9f02da45ec0be898d079a0d6c09589ff140627f45038765073e174421589591a32040a0b6c3cd0112533c4c683cd0112533c1c58109013605bc0a28c9f0256171c401816d0b0e4f042f484e7140e27fc30e8a0513fa120c2bf85c106461e240b389751b8628244738771153905b6084816d140a280c5e48a0881370f34044883101360f3404494cf02dd04260448a0c813705142e387c90212026a0d8c171137106264ad8ae282fb123428289c3143e23c43fa943c82df269c0b8898c813705143e48fd3241e026c9d94109822a12a490740c191fa5482044c089105a2802044d4ab0112056c08440898112209c5074089a956478c044882d0e02200c08a85130a1a1d1c3a680c082db056c62340c1871603041cc88a302560d6c4c6883514121b3410a8a0513ae26fc354945481831eec3c3838b073a08d44c6857f069627fc1d293b5224e25ec4bf8983140a280c503865b0cca197449288ed118a0eb47068b2101820fcc3b98683227d053ea868a46823305d44dc40ff924a041450440e98ae61ddc2df853681131d4c08a85c70ea6042c07480ff0e9e1cf441688030bae177c04480cf27da4fac50f814f0d7e17a434e81190aa60b8c4af41198ba604620a7caa914b502263a980e9104e20b4401838b05ba022208cc36106923ef43be8db081d31d4c08a8753104e03a208ac5c720d2156c2f440e982160e2c35f80e881ff20b407f8a00820b16fc24240ff8b8e1d4c085882707161afc2f4855b02da03a64c480af941205c441a89b88113478c35f8088815b39144c240ab8b7e1ddc2b9916a812f00fc5a94089938a28cc5048a290f0e1eec2b885bf0ae9017635f8a0880a721449ab403d800200f2025c263069d010604b8ff080030104029805d05420004044804b0e6e02b4000805d00961cdc044805300820a8402b82e318f2510c0db85ff0caa1d2c39b82a1055647d424886bc809702240254097a01a0a3c7a9408980a6000402e80410542015c04487370e960b9c1728d5b270617fc30286550d7a1e0c06780cd022a053a044c04100a6017415080891d9e4e0ca2192ca81130104029805d0542015c00082e1259641440db9443011e0a2202ec04100a6015c02e8ecf0112025c9bc840300960bdc3ae409781120104029805d00ae100c9b2953f164a4f3c2c5804b18f2309c94b856917090226020805300ba3b3c044837903110226201804100a60174767825b00020174135804100a6100c02b908d271e17fc04484c5101d017602e804100a6015c04b83b910d231e43729443124206da04bc04b0082014c02b805d10d200041ff8351036e195483891f50f5d0176029804100020ab402e81f503e20ffc014808f00961d7425b8c7901561acc262405d8082014c15380010806012c02e81f303ca31e426286290d6601b498887a1041d0176201800100ba085431083f080bb012c000862d09d5014e02080af00a601740f692f1012e02b61bc8c78812f014c02080af00ba07b49bd800114ea014416992cb02de46741728097222208ac03d409780a207b49bc92f1043206c41ed81d7194101760208053015e017400d865126f60004a21809680bb03a402982810081014e0578053008201741bc8c40812f04140b7405d80a602bc0208001270a017439b826705d501767d08c4100ba0c8407480890c5a32ca02ec27312f1014e02e80ff015a010402e81eb03de02bc04b92cb00960b84a21907900a606c43d48ca0815b017400087370b3101760578001178a0174056827c80bb02bc0008bc5008219442cc87310e6a03a413e831d0232101c1a881b700ba497c23c931508a2205c51d411982fa3e52057c0af00820464151800104ce09b416e8c7907c215ec3588d1484db012c057c04102320a8c16f82db015e01441f092ca8457))))) (q (q (q (ReplayFast.packedGroup 6 0x4b2c726409b817a08ac05e89bf04ba0894172839b032e02a41409431100a26e44018c41148e171ca2b93f912ca293451f809b14110a06140881705120d4ca10428983720cfc1ae89a72862284414493fb05a509de5d680f708320afa12ec19713fd089611290e320da4ec2115d06d21c60d72112c25d04ee0d441128311100620544b294050b8e200c2f684e723ca259450489d1015208aa188c25d0bbe0bfe0548280844b089413b425d85fe166415e8b09057a097217fc27706a62a5c13b8353130a09dc1a992d285eb4c2c4d84277817a09dc1ae422b948a28f43328063045509de1cd827727863c045d680f70c5e02a40529221057f4afc845427784ee200c930859884ef09dc1ab8197067e0afc6078c0514462bec60692f70ae62d3c60942bf84ee065c19f82bf067e282c97b89a707660b4e5048ae5141d0afe60b82f515fa4bdc60e83c115c909de1ab819713fa27fc40b89a7076609dc3be83fb156240da13bc789102e16ec19f83b325820cfc17f8a0d102e16ec13b84f309f228244df8ab11406281c50282d3057e0a2217fc8170bbe0cfc4178a0d0b761df413b84f309f226fc5588a03140e28147d182bfa38a0afc4f542f7a13a4b0c18342f598ce2c7c06080a918c10b7616e8b13076e2f8a16ec3b30c210b5e535835316b10b4e0dc87770cc23edc8eb8fb0832f065ca46819705a60e542e3814b014a05841fd82510dae036c54042d3832e0e54054840310060b2e2ef828085831e1c40292ac8557299403a8ab684bb02a4531419794160e540cb82231c061b5c97a87cb04ba41b4155425d84ba0af60b989a684bb0e540cb822305ae0af436b832728160cac17f832906a60b5c1ca8223055e023c36092f52562328c0a580a908064aa4417825d1142267c5dd91d515210af60cb839504464bd436b8e030f960aae82d92aa84bb088ca1782af0dd2032a0cbc19720da4edc8354197934e05cc0cb822586a626320cbc19702960e5412e8225243d09761ca8ac525550896112808c832f065c05e835d21be02a419f825d101215e4a0e927312b22ec48f882a993da0f0c4d4425d867e1e3440485bb14122ac4572917f056213b41e083bf093a2bba0cbc0bd072a0cfc1ae90df0152065c4e985bb080615e440b8829139a178c48c890d13821e247f48b62832f283c054814b072a1f2415e8403070e200c414819714320aa43be89ed1562284c15586a3285a3eca0cbc77d14122ac42b787891fd225644b188a5010609740cb89f9261627ca0cbc197210a3ca44d886a3136d0ac63c387bb100a1ddc9f28fe8855b0d0c1df88a923dd0aae33082bf1f5d0aa615f89ec821b04342ed8795191e5342147c01508f90a2650789fd116615e45ee427789f6197c3da426d8d8a0efc2998fbe846727544f241b79fa606dc292422b8b7a116a105c70d055103560f880d4835300bca71416d868e05b2074c80501d100e6128803880f3077c03c41a5901a1cb20c4c013179505d60f681a482cf0a84155404583ce0112095c1cd172d046640387288213170c23b400180023e72070c803000103467a181271b2502ae3dd880911f202aa02cc14300b102be2e69175214101b61a380d11411013e16f804e80b30edc7d2404f90521b9c93d9297098a1674158403981260382009c0af00b2004c2ef804f07364f2c251877d02121aec01c806d0bf2062497d90588073013c1cd805902121aec05793cb0efa004c1cb838b02561aa40b39059102a1aa482c925d0ab2543c25193cb23ca171c93085d7007249e44fc8a25023205d201ccd451a924b1c105803914ce2a9455a809b157d00e601c81a92079082e59f8c6519121efc0a1848326e906a62058c2a807300e419c8e6e82eb085c7bf4167a7962ac2095c04f0736016408486bb015e4f2c3be84a3072e004c1c58ab102560cbc9e592c724ba156493c8a45144227cc0a183b70fc904ae59d81051b1904662a98141045a429a084c04f002602bc46b93cb09460e5c8f280590bbe281450489a7140627fc0848a06809f013c09581750026498402c85df1846046403a816682570164057801323ca49049309487025505d6009926100b202bc0ba85c7118e4904095ca0514020d6c501812b0352102c50441a98efa2ac47ef4175a4c2177ca4381191402059c40c807482cf05bc57f4119983e040e0818a908213026c03a40c1902a01d2057d2a3002625948f2926100b20e2c5588a09141e28142de80ab01d221e409189750182264a04dc48309d2128202cc0130b8a466c009907700b23f6c009839b12ca2ac43be8a0d102a280c4eb865f0d4a415483d905880b3280402c81191311016640c8059015e026c0099077085a004c64b834b071605d408490a90f7e08aa04dc01304ca013c04d40598026543c2898059103a08ca02cc01324ba1604a8780af00b2026e3be8ab1013502be08c801312ca0e2c057411980262c02068c7770b7e3fa44b68dca81370d6c0958fec809f2594009c013009e2802009c09b25ee004c0b74089a5ee05ba009c0890b8e026c97b800d0b0e17a4233917b23a6004c401838b0256263430e8a0513fa059c2bf85c10f1228245858dc28137082c009c09b009e209c0098589035203447398a47023230f40ba90e316462ce46d08ce68233026c4138175161a21c4009c013104e026c08c4013904e) (ReplayFast.packedGroup 6 0xeb68178f6304823fca0c3d14d030d057e72c83ad1cce32c465789d72212057c56d43ad93ae090c8848e408757024c1988d14874b07249b743a381c2407a107c143041d0e769cc81848737018c83c943f0db208ba0b6d1f1115205b21ccc7bb0f0e1ddc9f28bc286ab120c1aa840b0d5247da154c5bf05510de61c78b5a86ef08e49ef42ff9f5a0bfc7c443719ada39d40e48e8886db09241b68daf037a362a1b6c1d5037e3c1a0acc23d02b10d861b08ee3047a3dd21b0c24904823a4219dc33b03ae209219dce7b03963aba12ecfc904ba3b0a196c0630d75034e1968ec301a63e52196c32d048609247d6432d9dc6091c75142cb80c644220adcec91dda091c754415983aa365a012c025072e2b7a012c0e7069212f425b84bf0676018c0ac895d1b0e1adc306815b275e00940b4c0a3014e0862012c349092e05a40128fa91f4e1e947c34025859638dc74d80251d510b2e01382cb065a3eac1b88e54865b0b2c19683951f5d0cb6013839506e2395a165c0270026393c7c58531160e30e40b9837682d30d2424b806313ae0cb41b0823706da05a41658f4882d308dc0e78169072a392a0b4c027072a06140b48f7886db009c7248f4706e23dca1b0c349092e0d8476f8e3d004a3aca1b0c349092e0d8450687271c7e009477343619d7638e42988a08865b0cb476b82cb1da90cb611b8f6d1ed60b2e3938a0c82b3039c1a484bd095e12dc25f833b00c62c9c346832d072e180424b801302b2056c907877b06f20b2c1b080091a123e7c680836d131d0de66568cb91a06343468b802306e10cb6346868b0c02039c1a484bd095e12dc25f849700c62c9c4eb815902b61dec1968379046e33cc67d871514190de66548cd5198e32ec012c02506e10cb61a4806313ae0b2c0048237141a0cb438a8cd286e3048c1bb433b81ce018c59383710ef20fe419d8349092e12fc25b84bd06f23bcc6a98d511fda40fc826839520aa056461b43958c3e009c0eb84492052518a1bcc37115610dde46784b886e3018c5938349097a056c2e4911f0a8d0d862e680df87ce037a1adc1d51b310b7631f82dc8693018c1a485bb0676283497d8a05141a0e2c1ad89170af24c2a1adc8e3124a48c43f143498026282a1a1c3971e4d057e031839702bd0cee009859886730f14460885a865f13145a3432d9992332c2d9415fa1a6024c0ac815f15e909861308905065a13cc521432d920a2902054c0a913ad09be1378b6d13ad0c96352836881874ecc8c6906900aa030c43443238b8e004c64543218bfe4bfa18ecf7b20310c460708ffa8603302c6098591180d03fe3e193c300c6275c1c7880523e203fc4bd42ff8f4a3eca17ac2f507d20fac7e542f59f2e0f947c442e184923aaa16ec16519c90b2e2479137098106b60d68300857b1f7c4174289a9a220ba13bc777253d09760de8f0e841f0eec1079094847703dc62382258d7e12cc3f34197848e08ec7aa8f5b0f4a3d020a9d32302a63bbc1208e9882a708f41248f80823332ac6e791ad1aed04361208de881eb0a7417540e596520e4c12089d881bb026404f836f0b6503262e494f081831ae4536409b844a0a22031c09b00c606245de842f0192018c2ef906d05fd02860388b4880ef052c1c3406380c60e6c04d88030801018e031839b04b9018e031839b013645a4506406381521c04064906d0736026c03b851f00c620bc203827705c2198433e90450d72065a031c701015201dc28f839b01360ff415e82e10cc219f4050808101ba0d347f08dad00c654a2050c7010cfa032428f80a529b64574a68877d2806028497190432076054c6ee40a18efa1c0435c8ab1208501de1cd825d015203241cd809b1c2641b42ed879507fa0af4170810d01ba039406080a100ed039604d80c90736384c1fe82e1021a037415e87950bb602a483680a5014203042e580f502c103062bf8a090eee49ac4b1808301ca26d40608a4281cb05cc17a40dd8736032404d83fd01521c0483682ab109215e498f891b129a38cc35189948193026c0648bbd0736171c0508119059602a40a28161014a039407184a31432037416e93b914110b766278c5317923152072c09b01922ef42e38119059602a450c93c10946286c60480e51815046616580c90946026c5de842f01920b2c08c839b0b8e05140b080e3014a02a4050809b177a1e241a392ad05ba282406ec6bf01e6037428c42dd8b8e128c054809b177a4f045078a05140e0394506411981920b2c3c482dd0152026c5de831d0622438c4ce898b132a264c36286a30cbe13dc08c431d8b8e4f04188831d133a26540728996863b175491b43118946438c4cf42e5868a2d9a165c09b01922ef40c480a9085e0b2a15fcbc714110af604d8ad684ef026c53c840681930afc1cd827704ba029405082dd0bba149c6d593b30ab6159c2b480c884bb026c12e427794160af413b898c85bb0e6c04d8e1285a70d341a28a88857f0afc53c82e5141602a416942779416026c1cd80a904ee0afc53c82e505a72ac416989fc84ef09dc2ca42d3941a0d143c48d8314090afe04d839b07f90aa63bb9234844b08944d283bf05510a2650d89b9077a27ea140c2dd163e0b745f483bd189109763f983fc821b5344038858b26da2b0c086422b96d219f2112c3c1055104fe2ab8567027d037606180dc832f)) (q (ReplayFast.packedGroup 6 0x41b418389fd21c6043c507878d131a205c44f82ad071e26fc79e80bd068e0daa107d06d028a018c61792f5001e08ca08ed06d21c6003416f93b107f9043e0a288291b56111c08794cd255101660448a0100b20b7c0b1811d1416083c4018829141e50cc00682a91c5e27f2154c579001a43c44be94b3121a49cc19f83fc841f0224500805905be08360068402823b0b7c006882d080501660448a0100c6016450580f9804a20b450285c123ca2f0450189651562281c2748355141101660448a01001a177c02c8a0f105203e44f58063001a27fc1c7821708ca0f5207cc82902961f249d6811d070e4f1400b839a80b327ac0448a0100c620241e180f913fa05cc878898d12f64454492805913fe437c5048063178e47e4071820d140903e61e188090112280403180f913fe0e3c10b820e81f3177c0b180891402018c07c8a050d5250cc0448a0122ba0aa450440f9811228040a585df02c600342e6816101c650cc8ae82be81130f3404485df01f2480a044ca0b011203a60748a0e811305dc5058827160202221c2c161006210421a5c7a51fe50c560de831484ef201413b432b8042127210fc1cb043d0ac62df82b085831214031427d8ede0ed213ac0271ce10826195876c815f1dfc05741b1838e13f2081c209070901d65688075171103a640580e90b8e231c5809261004a177c3c380ad069605c44d889af1fb2325a074c5df100603a402e827c81d3009408181b10216478c3a9877d0026490450480e901c60f4a0d8c05d004a2c0c012810314120ebc9378ae482071014012805d27a2040a074cbc701d20f3c160405d81b20c8a012cfdb1402009424080a90a260e4441a805c804b0e341e6827501521204289834b072206c419186bf01c628243bb8539255a22dc9538971114600920d8c38d036212060548fdb071a22f41c68fdb0902144c4cf839113120c8c35f80e301d22822240c38d117a264222acd590482355a20ec05f0031104e24a83e10c02338a204cf071fca1f5c7ee43bb9b5e09046c740d781ae0eec74482491e950eee11e82411d6d0ed61bf8b0e804b28240128d21144d0e5e0408fc51b523f3c62b8e5a8487090c65b8ccf048e32fa121c3970486092468943979a6209146824009aa7a0024698823f197d0e2e04f84a5277d0d2683e828f09250d0e9ed8a7a84273c1419d821306da07340f08e7884270db47828d71039635aa0b6c213068605b46b74343848a091c6b942139b4a35ec1218dba82db09246cf4143832628ac2504129840e0bba07fc08f00ae0062061c62315ed02ae4d784fb136d01b614e93b2809f03dc22a40258b7e21e2006c013141600341cb841c801b27fc40b841d001a00944d38dab0ab60d0c871906d00c627f402780c31bae20a4094404f8f120e2c036898c804b15e4006841d00c6173c1c5814325a616ec40b87bf29661f844b5897512e222c404188fd121a016498f89eb09ce013c5048523240e230c2048481093228142e6922309822834012833f017a37244df404f801a10740278f01141a0d2420990671405003650789ff0156107400689a7102e0e2ca0d84b912f645744928ab1151902ae4ff841d001a269c0558a0f102e506c4bd892507161f0c1dd85bb0fc21dc407f40ab897200364ff8817141e16ec20e806320da438c4fe84c5140a22cc4bd8925076a1f0c9d8838b131a02ac0b687e119d60d1c50481950ee219647c285410576071c0068213137d1316459897b124a20ea20ec41d02c613121ddc3b30776304a20ec9a701f3438c07c898c82ef05dc4c690e3231d03e60bb8a008187375c1a480c301f21072262c013240512ee3b893c3294912e60099432896b1a5c11844ad8c5a21f2252c697045d12863138758893f038469e449d8c261144095449b896e543a11ac23529d10ee611a83b8892b08d48a8415f846a057a1d5c235075506de11a81b682ab08d40aa432f846a0cba07ac23501e9037611a80dc892308d43cb406380c6275a247c235243508ce11a8232891308d48284487846a34520b5c23502d5121611a88e4890708d45934331846a0cc223fc2350d9911f661f89d688ef08d45734475846a2d92239c235220511be11a8aea88db08d458a409d846a0272234c2351b0d119611a915688c708d4a8c4389846a0e2209ec2350279116e11a893c88af08d461b444f846a43aa226c235177d110e11a88da888308d4a76443f846a46e221ac2350f4510b611a94a8885708d4a514427846a4f9a116c2350459108e11a9414813f08d404f441f846a4b6a20cc23512b9105611a894e882308d4866440f846a4e6a205c2352729101e11a90fa87ff08d444543f7846a4c5a1fac23525f50fce11a8a9287e308d496e43eb846a48021f4c23523110f9e11a905e87cb08d445a43e1846a434a1efc23521790dbe11a836e832708d40c9425584aa275a12fc25f13ad029605289d6849b09344eb425184a2275a0c6c2350319063e11a818e85d708d417542ed846a0bb2171c2e313ad08c611a8230845f08d41174141846a050216ac2d513ad088e11189d687b700a40188dbb0242399a1eac0e11eb90f260ae9062877f438c4db411f814e047a11bc009077e08e411b8cbe877f341411e8cb6877300c40ab913d12bd0ede7e587a520250bfe17f83b7048248e467f8f82876f3ce479687a51e65) (q (ReplayFast.packedGroup 6 0x20bc02dc5d70b1206d40bd91a104ce016a0bcc2a305360b6c16f83fb07f20aec031827b051e28342448841272645ec50f81b527de08540bc82ad93a60ab40938ddb0d86272a156ca73034a29c2147d43305424eca13dc29b05b60b7c1fd83f900c620ac244823b01762af4933423b8fbe3532112c2db059508567a48fc9047a09ac75a4179869a2632065c3fb015a45ec07c882b141a171403180cb178a2b7c15484b705b60a6c95586bf0216038c0408b6702bf4fbc78240cb815a0fec051917b01f228342e280630bae032c16d808d0282180430482150ef61a9413d40cb819602b40778a1f01f2018c17580f50536057c11d8527044a055c0bc423b815a03bc50f80cb02be018c07c82eb053645ec33e83fb0146029c2e280130bae08ec15685890216158c5e894cb0efa4944254828f0c6a055ca5c81ad17290ab605680ef143e032c0af806301f20bac14d80f522f619f41fd80a3014e004c0408213055a045c8e7855f0aca0d7c0bc42ad905602b48bd80f9141a200c03182ad094d08ee05680ef143e032c031882b01f20bac14d917b0cfa0fec0538a0d1006004c19b823b0102129c10982ada7462d7c35282ac847702b48bd80f91056283440185890216494427380e305a5057e031882b01f20bac14d8013015a0fec8bd8a0d100617142d8827d02c20cdc071815f0476162408584e705a70b94180423b8cfa02041098b6682bf08ec16989be8197004c056816907f6028c8bd80f91056283440185c500c6175c0af82db053619f406585810476089435f808102ae12a425982131e564bf43dc827d0ee20cdc16b86a51fc90b5e566865f27762dac5d48b8682bf03bc0468141042a057a065c013015a05a407783fb014645ec07c882b141a171403182eb0cfa03d414d815f019605840bc80e3084e1f2c16b877d0c6a12cc9f78b670216020478242d78ef64fbc52994a51fcd032e053917b0b8a004c0a58157092a104c8f985e50966032a0bcc0a3014e45ec2e280630026175c0b085b308860b0408585e901b602042ab855b0839057e68e8d1f0e06346a065d251072e02041098378815b03e40318013002201d405683fb1082283406b84110b8e00c404d92ab05b6032a056c0130802259403a80f900c6002c056814f06b20baa056c965001601d407c806305d6479433e815f053e02b20afc0f900c6543c8f2851912ca002c33e925d0aae01d417585c70026285459e803102c216bc27280f5015b210407c80630026054c0568306829f1ffc5fe87fc80eb01d4090c013080502b6506880d0cc2274a03ac0f900c6004c2ef880310562104506826f02d6104404985c702da00d401887e725560c8c11883fd00163a7c56080d3029e0fd43308b1b02be048416b401180260cfc1fe806306aa171c00882db01f22834401833f0026121c03a81612556422c014810f015a032e087802910820a6c24a8ac104260de41fa83db14d502b606588410026177c07280ac80eb018c1aa882b019601d42e3801105b603e42ef8a0d1082200c00985d70062512c2478b3d0012418c3dc81790cc20c1c33e85870bd2139c7eb894717624cac0a74179802621043528df3022205944d040cba7660c8c018848e80eb0174031801301f22104506801105b6171c243833f00ea03d4047848f0882032c018810f2782039433e93bb060d01d62e3801105b6018c07c8841067e004c243807502d60e14049829b029608c45608213137d01d62e3801105b6018c07c83551082200c00985df00ea4f0433e8ba1060d01d607c8a0d00c61a9400883550d820ae4031801301f221042e382db04e2177c4158a0d10060cfc1e68df30222059403a8661069a0d1418381790cfa4e3c4358587117617a41e584710d86099c530407580ea1b0c56c401181f20d544158a0d00c6210400980110b8e4f041c1848710d24ecc04d86a51be604440b2826d05322692136cf7d203608f4775409b88ca052c1c2401180c60d5441580f905d6283419f8361040e08542e394fd011a14fc90e8011291a4aac0188b3d0136099c2a4409b9082004c352809b0223083c7fa4011a9fa48740098841042a023400482eb03de081c19f85d713d60fd49f080110cea181c32386490f9e04444338309283a043c1a3826d1535004600985d70c062a1c43380110062043c18680e506d22a2a1b0c361002603e450680631082171c0a5838511fe0c1a1b0c06306aa20ac07c82eb0bbe28344208803067e004c2eb836107fe002418384870cbe1e942e3836b07d60844857865120da1bdc52e869302ae03921b0c06308ca018c1aa80f905d62834420880300260c1c32f87a506d601741b0436b80c6004c5bb877d07ea4f821b0c013090e44742ef83eb14ba049c1748b37071e2f9a1aac33f0026100207cc0f900c50c1e1b0837a857f11fc03142ad8b7e0e62154c48911ed06d6040805126fa4ca40da4277a2f62102119c01700222cf210bc1d71d02090473a420f841e090411e8ed0841f3a341248f64823b27ac2948afd077a3012087c029006204da079c3e70c06416a044cf67041d016602c89a700ba047402c89a7001a0224500801100c641cc871810f1ece27fc24792eb01e62824507906d13fa09dc4c6411d8112280402c89a7023a018c006820f08ca282c0448a0100c601644d3811d13d6003410789ff042e) (ReplayFast.packedGroup 6 0x2fc35282df141902fe5069433027e062c273836d047a055406b829f053a02fc9148267010905560de8efb017e110414f8267023e4a4c042413f9d6e3b44740831713f90466a1982df00c6210400884e707f60fe413384af023e03140428a0c818b10e406284de810b021427884fb1869021661484f3184900460088063010a0b7c420816928660464008806305be210431482db07e604fc042869f00b60fec15d88031056283405c88fb0102057c4e98787114e4fbc397894b121a31643d6411987f205e4008806305be21f4346807700b6055415c884105b60fcc09f80850d3e0fec15d84b7097a110408c8159000a11e44158a0d0d7e287c4cc89d3056239dc156417980c6004416f81758d2221f20acc84102d24d0c4c7838f009104fe00882db05be018c2448d10810b0b7c16d801100c612241fc83fb1082099c02d84b702160a2408f8015090602142fa830b1cee3b647f08f1d062a3f0205cc27700c5025e24485f4810b29d409f81368023089400840718d4a4fda008c01102b202e414e829f05b60b7c1fd83f90576200c03180a7276601c40428061012e19f403f924505fa271c2be89d113964fbca5088d904923b6204bc267268502160388011053a4ecc0ac80a7012602e402d82db07f6021402d8011053a024c0ac80a7030602e403183f907f60b6c9d9807102ea173416f908b247a05e404b818f884e16ca0c1c5610aba14ac20e4179814e024c16080db00320216042805f8aae156c02f41758aaa021204bc14b287216ca042d4cb268501c60ac80b900220a7414f805b05b60b7c13883fb07f205d4038833b04ba2a840c1407187f20fec13882df05b6016c008829f053a02e40ac81752766018c038808504923f8c7838aa10382248a042ceb31d723adc7588deb1542059404b8703136d01c61fc83fb04e20b7c16d805b00220a7c14e80b902b205d403180710492075c0de892315423c7a038c3f907f60b7c16d805b00220a7c14e80b902b24ecc50680852866047c92280710a3a19f476c417580c60124109836d0cfa2b048d1817504ce08520bac06302ea1a9475b417586c6018c1e681750d4a3a020bac1c91aea35f46aa8165062e190402381a1117e0f120acc0b900220fec14e93b3286602fe087944a8173032c0084097924609741248eb4810b072c0eb8e810e063a0a008c3f900c6078404282df141a0fec1fc806301ae0b6c008917b0cfe05e2042c3f900c6078402d82db07f6021405f8097031e035c05c808108e20c1c19d81cb042d025e03183f907f6016c0f08085017e0434088816505be48dc4db86a500c60fec02d83f901ae07840ac880305b6021425980bf021a04440b2923705be26dc15d82b90d821cac4a8808302ea025c03088dd128e2ec42548f01023e01c428e86f303562cd43318aa1060d06ae94e8b4116664abc2bb86630b1e10a20bacad51e024a74569415987f20fec02d8085017e48dc031810d0222059406b82db05be05647628f11037a0c5c1448ac682b30b7c4db86a500c5044610781ae821b37cc1d88249021902fe03182db05be023c22080b90222043c09b80f1245e02fc844851c817302e406b411182d24d0a042c3fb07f2018c06b805b05b60b7c28d84c3010a123c22080c7021e4d0c05cc049012f0db40da837103920904740408580c60fe424383fb01ae016c16d93b3010a4d0c8ec81ab009209041248370810b018c1fc83fb01ae016c16d82df04e2043c59e8085012e02e40888f4f047e3af2088d3b3022237b40b28104822308fc6fe8ef702ca06f44db86a7159d02e60888df31d8a3c440b281bd062e011c7238198812f046c1fd83f900c6035c02d8271079a083c04b823d04923bec0de88aa812f018c10783f907f6043c59e80852766035c02d82df04e20f340868165020a3a047498317008e0d9c19c80b880b70b7c1fd83f900c60a6c15182a100b6056404b81d502ea043c59e809528122f64115c26103c309a40f0824104923a3a0f0cf71047a3b6a0eac22502b2016c150829b05b60b7c1fd83f900c6035c10a928527664d0c35281ab822207540f0823d06b5025e0ac805b05420a6c16d82df07f60fe403181ab02ea035c04b9285042a4ecc9a1823b0d4a075617481d51d8908569d993f6812f016c1fc829b02ea06ac2ed82db05be0fec04b91a1021e018c00480a3023e48bc038822b1cee0c1a04bc3f9012d05d60d5815900b60a6c16d82df07f60fe403182d9092201140ba8033017505d69a193f704761a940ba41e1821a05940da8127130906d66b682411af504360868df28357056416f882e831f4ecc9a1415980b60a6c16d82df07f2018c506815922f619f41128179a7de0c1a0bad0131b7607847e5415980c60b6c8a480ac80b746bc0ac83f907f6016c16d826b059e26fa0acd28504f605d204bd28500a2047a02dc09700b60b6c16f8e76812f09ec0bc405b82f209ec04b817500b504fe3168037031d016e16f9441097e12bc0bc83fb026e0b6c16f83f900c6122402d811f02ae20bc0d594b106f1025e0bc82a105460a6c16d82df07f60fe403181b5105621049c98215051e05d409f91a102b248ec9ec851d0d1a12b44428d791be23b947488ed906ce025a147c06305be099c42041b582f206d413dc3fb05be0fe4a20826780e2047a0dac06305be12241fd82db05be)))) (q (q (ReplayFast.packedGroup 6 0x24c008836f0082176404f846502963cac077803707f60e2c3a9804b2a4e44745f293ed090e0eac2e6817b01f64aaa025ce2b281101060318011019620a41758037002e0fec1fc804101de11945e2804b082a15642b485cd02ba52b404d80948083018c1fc8011019e4ecc065882905d600dc00b83fb008204440868165010a028c06883bf097602fc35280a11ac2047a050c0a101ee14743be904881a3033c9d99432810b146c115404180c6033c1759441091212dc05180a7155a018c24187df276628344f580d1219e50cc0508887010a04740208ecd047a3d82068d3b3247a005409c94328197016406540cf819e1132065c037105d026e226851b04c24ecc0f086a5013605ac712902b02ba0e4c0654095812a113410a4095819e085201bc017002220b44158095006d032e0b28984812b018c04a85c7278202b42828a1f0d7e0f8a04ad441091244cc50f4037905a2834415801700220fec1fc880300c60e0c056849722f6033c9d980cb0d3e2f1404a84b7097a0aa42b68581085a034401b80e30f6616fc3bb80f30cbe28fc36289f081e740c435a8f7920c20a3457c40e391fe3ddc11e8ee4806f0e0c01b80e31f9a40843d2901481c70a643d98777202e197c4f840d187060344071823d1c2e386c70483951c31038e6fa8df10e1a37ba068ce051c021c346ff40cf82d2033a065c3f9002e20b44158a0d002202b48bd83830576018c9d980cb022204340b286a504da0a644f88af9034a2bc2063ce2d049237d204ad4410b8a12dc2f44083931e4fdc40d857912ea020c98f404b90023654116401787da0fec1fc8063018e0b2c0fc80e70096005c1dd8da8802f018c1fc8011018e0b2c0fc83fb002e039c071804b03c602540688d991b2628344f587190e060a4c41c8d9b02261152068c0e300c607e40f180950c7e06e40798db3062e0a1c0cd887f115e0342079c063012a18fc1e682411b8e0c5c1438367033621fc46083c502c605946af80cf0b9a130c2468aed062e0d9c143863f033621fc46083c502ca357c1e387e91106244c43d88cb2226125c6e684c10c2653246ef868720ea0884001865f081902566c58d8504823602025c3f907f6031c1658017092e039c07181e303f207ec0dc80630096048c120813701e6049c04a932d1e3503ce0318241092e010c04a80f3022a04fc81340f3879a03ca09bc241092e3c1c7ea828715da1022091c04b07f20fec06382cb002e039c07181e300c6048c7e58fc31e060a1c9a4891f1f8a220c25989110fb23f1a091c0e707f2031c1fd82cb002e125c07181e30372049c0918095265a3c2a091c127092e018c021813f15da018c23987a52009012e03180e7018e0fe41fd82cb002e038c0f1804b1e963bd40918f470e322832091cf4309663d149a4927f05263d340898dfa8097039c06383f907f60b2c00b849701c606e409381230086012c7b281371ec212cc7af813f88a24ce401090e4826f1f646188c1a8247039c06383f907f60b2c07181e300c611cc3d28efc80970f34021804a81c7078c0fc81fb0372018c1e683ad024604dc7ba8ef91e92049c18b80e3069e0a4c14a88ad1c023ddc46581131ede1f745768f6c826f0f3409b8fc901e63c3a09bc063079a09047f280f31e45048e6ec8db90482365a079c28701c7010c0938317069e098c0cc40d180c60f341a789d90f4a0fc46df409595da018a025c3170096087a01bcff906963f0a00bc0e70596078c0fc81fb0372031c00883fb07f2018c00b80e507e200dc04a80f3048203440918ef501b2123c0718dfa8247049c6ce87a51b2d03ce0798fc3024e36ca079c3f101e63c0c7e48da91e820a1c9a48aed1f8903ce0938db90f4a36fa04ac11500c603cc04a81271bc104567ea81271b8d0256031809501e73c1c7a58fe5091e0b747074095824e1e946ec4017859607e406383fb07f2018c00b8137012a513c1ef8033090e123c845909302c2171c091409580c608cc03182cb03c60fec19a8017018e0fe4a27830d0c0645e200bc2cb03c607e41fd806307e200dc00b833521ce036c3d58aed25fa03ea00bc0c707f2018c00b80f30701005e0318115018e0fe484e8017105632141b48c18802f018c01b813f00c60044165811503f20fec401801715d20a045f0803702ba055c1399179021605ec5438442802f018c165803703f20fec2478b3d002e02540aa85d722f211fc54380fb02f60f220aac063018e0fe40088155286e45e20aac05b17b23d8481582411fe104560318033022a04fe24793b2822b0fe42ef80c7057a0fe4019806305962cf400b85df03c607e40fd80c700220fec239917915da180c186812329664eac08a80c12a5a40b2091cab905e5045619a811c81c70a4c8d240c78022031c031400f9ba6003c52c40c7811a18048bc405b89ce098483e80c08023038c008805b05be4ecc063816904c1038e02d801109ce045202dc2df141a018c35280e305be016c506882b0022139c40186bf141216fc33085730eee418450740e38022139c02d86bf05be283441582db00c6274c4d08b6718b2282435285bf246a038c15883c102462704994898680b7004416d82df07f60fe402d93430232099c4e389d109f6273a08cc9cd139d016e112805a81af059405fc9b309e626d202dc1190022016c16d82df07f60fe403194330512) (q (ReplayFast.packedGroup 6 0x11ea00bc375002d00667cb90130e1e406a00bc2ff002e065c1bb83b6802f48e412382391efd003e01b8169001e039c00b400f813a2f14006800907fa039c56f8093006e12dc25784bf097a006434f803102ae1d8c88285a90b461f2c0078909175a38bc08f80f128b204c40968133018a20bc21d874112620102007cadf0062003ca19800d00122b7c00c803707fa12dc88288df0ec61a4425e869f00c620b490e921708d22834005804105864fbc5588fae8097012c30085cd25561252025c03300c6012c31893ff0145027601b84bf25562b7a038c05722390066073801580e2024c00a876b0012018c00692f919a2090c00c90b5013a036c49d883d02ba00c41bf948921220ca40a0919f01e604dc10484391b45027600680150ed642d40a48160803300240068063002a01c497c824319a20404053806301260cc405d85cd01b624ec41e815700320dfca44909106520c9c8ee8c4304120d4429e86bf1142259c9a180c3126101c6004800d04de005c0b48036802b01c401b801502d2005a00ac06300e2027406480370b9a005400692a900c601c404e80370b9a003406d8160819301c401b85cd00c6149c09c8017013a032448e855515be0dfc89e4139806e17342ee814520da12bca5c8544819312f401b401580e200dc2e68071027a04e401b800900c6003425e84b7019204fc56f8bc5012647a41bf814f227a45d42ed8cc50dc638bc08f8161014e0ff42c9801520b604c4a2c8baf192a271c17c84ef139d053e004800d1c5e255209fc13d23d2005a09ec063013a051400b409d8b6216942d5859f013904e603880370b8a04e425b8908813b0df404e413980e2018c4168483006e171400684b1026f42d40b080db2551037e09b8a7c80e30034004813d01be20a401c8063026e2ac49e194cd00e1037e0068063001204f409b824319a209bc13e813f1562037c9e194cd027104fe0068063001204fc09b413d80c600340048a7d04de024c668813d007204fc0a380df036e2ac49e19432828f1f24213413f8b962ac209ec063001a002453e824319a209bc13e8ab12786172ca6680df02730df421f921d2865037e1f080df092904de0ad8249048a3e6a091c009001a0ff2090c4ab092904762cd85cd17b1045610180d082273b643838ee48223044438c870d1dd5044676d87031db900e64158038821f1d3c1028b1c821b1d3c20b410580b22832080c5cd04b103ee0268051055e12d415b40f7858a2802079cc630b65039602c94ce81c712dc42040d180b22c7203dd38d00f5033e019848e8197127c66b82491a9502fe73e82491e3d02e6259845c815f3b4c1888249206902ae7748e85039a35fa02fc0930ffa41e421340398312018c05580ad015e062402f804b20ee171401280a10946018c0098039029e25948d585ed022233dc005946b021a4c1418340af80be012c0508063002609bc1978ca4809700cc025405f9086141483b85c5004a547405081890946018c00985db024200e40a78965235633dc190800b0aa615642ad82a31922020402f80af060e0444982810c815f25940058063002600cc227923c81570afc01980a3801611ea050c49b006d026e00f9372812f1a5c345826e80030034000408381061002048c80d01f22832044c7e9188203e4217407786a603ea025c19300c500de03180591081005e02c800900c6003400b804b108212dc5b984bd08321a342448037027a08dc65a83b9011210b43f3872520de4c4403b93f68113018c42084bd006e150c21640778e4e1c3403b404b801a012c041c00907f901de74a8f99047a3a9a025c063002e00240068059065a01dc2588a0d0172002c154804a80ef005c02c832d017a0024031800d002e12dc05380a3097a016404b931100aa047c00a94591ced01569fb86612685012e9f7931080830cfc0058a090562274a01bc4bf1081005e004800d04dd00460828ab902e63212004c01700220fec1fc8063006e01040258077019620a400493b320d2156c2b3805503c2020c24780c10052312a041d0690ace05142e6848d0f061fd4907405582d25102004c5d900120154a2085cd091a029c91484df0fea157421c83b92479015608881e1021a05944db89b509f202ac84089b080130bac2ec808f223a2f94a6c8055090e10e410885cd091a1e0c32382570fee002418284c080ef00dc3a9882f0112018c008875305d6139c03b804b0082176401b801707f60fe415d8803013602fc06786c109a21fdc37780830122028ca20952d0222002408685b3079205942da8a0d020a1cac4a48925248e40cc4c7408380c6026c17584e70106173405384b7001202bc0ab8147247a04e40d382f70141020ea208b3d0052043c018808301ca0aaa067c8010aca420c91d84e502022cf205fc063011e549c88e8be529b2044c26a848700aa122c40091f50f1e468418780a081374ecc83481130ad22002044c3f90b3a16c40b080d90b5a00443a980770096010401b801707f2026c3fa8089011e028ca0440898f8a16c42ce81610062018c59e84b7219e018c044811081434fdc192898e812b16c45d6877c811350cc443811c80ef012c020803700220fe497a80770fbe4aac2d687cd01b2022404a809b8ea620ba04ac4df09c210dc39e86f68113023c417873d0ea64efa025c01107f2018c232808900c6) (ReplayFast.packedGroup 6 0x340dc81ed0189031e006935b03822a8480940c3801a1d4c17183a30a2a039404040b980b200340428dbb016609447ab8e1d0dd6223c4898cdb2026081c44490d70d8202d40148ec505de02e4a07846b04ea400205cc6c1057102ce00686c1010a36ec05a82bb1c3a3b146978d3301a2045405981b903da081c7e5900b29423c448098501052e1a043438ce11eae092c2be879f0f4a1124222808d092a2244422901d200201640a580fd063218bc0d68a18816b003400480f1203e081c173901303662832059c00d010a36ec70e8ec50816034480981b903da185478880b5090e06a405940b5801a06e470e8f111d8a12cc059c21b20010216030800d01c636ec0068ec5003e387401f86c101e603ec08080d10372021405980b905da10ac3a780b481730034138829b1fea030c78840b3801a007c01f84c3098e402c3a980b90a3a146c800843d092e031a042c00d03723b1400f8e1d007e3d5c04284970166130c263900b0ea612cc28e9001087a031e30f91ea81670034148808703723b1400f803f016502160068e1d1eae0a4404381b91d8a007c01f80850167031c0598f1110b207bc86b94632025021600684c3098e02143a9900a8203003412880a91eae519c26184c720161d4c28d40fb801a200c01f85df01ca263407d80d104a202a47ab808705221bac446885d0162058c0b894ae81f703944c680fb001a06e400f86c1024e3f2c10281eb202602d478886150856524c9ad40fb801a06e400f803f0d8209c402c82d5024e3f2c10281eb202602d4788891f11022144033843d08a2400402584b31eae146404384c3018d03ce0068e1d0d820e8c072898d00b203ec07980d081f700341d1803f04a202a47ab94670986131c547900a81e7003480f83a32a1e47944b281271e4a3f2c800820503d6404c78881b3065503c60068009043a0e8a071c00d01c5039e06880e38012038600983a2815711ac990810d0155037e01283a281a700fc14981652a0a247a064c00d100617bc07040c7808e0a5ca9840c5a6b63c42061d35b02ca220442e8094817f101c12a40bb9432114c1a08347269a0b4205bc1c5008609fc1b940b5801a406c0dc900b2026528422986390c2a04ac3338f11125e07ac428869b1f9502b600681df03a2404c2038ec48157003436d83a2814f0f747fa40a3a0260cac5769000814318fc18d8666813b003466c409b86a60c2a03bcde3049202aa018c00d0062055c0ae9105287a416c06d92fd00ed0246352905280bf00a47f54005820a003414f809100be026c0028063001211d404e870520220924770400585360a7414f8004813b40341248edc8137003414f809100be0414383871d01360a6c14e8005800a016458e82508137018c004847520460924778405f85360a7414f800500b2094402f80d10026016c91481052856282a02fc25105360a7414f800500b22c74128829d1c4a0a7c815810500260024825805f02ca01b4266409184a20a6c14e829f000a024404d810500b20284823870b013a412a050c10500b21c343919057013b002458e409b801a0a7c08294a1013609248a4811081370a7c38c829d0e06389c14d8f21008e18fc138824d0222070490c92d88123003414f810529420a6c14e8005013609448a4809081370a6c14e829f000a09448279041020a1c44829800901a10016082800d0372081410181f705aa528404d8005012241047148ee3209e3c8c00f84c726e6281c306861f245241f49109038813704441248615013a374405f90470136389204ec61504921c340638ddf007e007c229839c8123092408940059bb200143838dda809712cc01a84108027003c4b2804b00c6004c8bc8097013a024415d8ab101bd0246031804b22f202b4007950f0a0a025c04e91e5020a259401c8a0f0122280c35281a51866416204ec00f058d025e00780a08097004c025806308fe025c8a4404b813a00dc2ff86030096003c2e2806301c617b204ec00f014625942e3877d0c6a016404e40a392ca171c2f58f250bd9027600789650bd6004c33e80978016020a025c799006d01060139462802f0f840c7401599a2090c198400f801a018c004800f002e00540208093005205ac0258cd104860cc405d809707fa17340318131023e4aac07d4097810245eca194095816a001c05b406f80de047a03ac02d083d00560208017001a003c004804b00c605b400a807500b2041404a8495012e26fa04ac00d229e30ba03ac09d012a005c006800f0012012c049806300ea109c3e592530efa188c069805900c601545068109006210440be93ee813b0254091835d00c60034025800f0012037c00b8093002a121403a8147084e0dbc2d8859d070a029c08b833d212e027420d8ab0813b130431a874d06ca19fa04ac00d001e0024025806300ea02540514075809601d4006800f0012018c04e80a3a966037a04ec017001a00540319105024101d6007804b002e01d49a1800f002e012c004800d00c605b403a809d00b2025c9fb409d802e012c0068063012600548828230812f0b0c04b8ac101a6076475287031d4d01d64168a0d00720034004801500c6441403a849506ca2b049f780d28097048c0208063089e005c025818c808302f40914017801a0024020800f00c609bc019841f002d0106004800d001e09bc0198063017a))) (q (ReplayFast.packedGroup 6 0xa9c1118f111fea0f740cf8dbb00be46340068f9707ba018c16489ad143a225c1d9883f01d900960068015004609bc7cb802b004a0a9c7888ff507ba009c6dd83d10e26407c00780f6804f0034026805f02d600a48c6811f26a2140c9084025801a3b1400a802b007e4004013808f04de3e5c6988d3508460dbc1d5911d02a2228c62183e9091e05ac78883db016e36ea011c00d0082008c6dd802b002a3b14012806300fa09444368f57030e3c4402b912902ce01c4809802f03d60b8c7e587a9203e00d4a77800d1f96018c6dd850904b6049c9f88aa6806b0034047843d08a24004259803508420d0c28f402f801a0bbc852802e804b003407182ed08560e8c012850d089901060068ec5004636ec00f802b002a09c41508f1126de21ec437807d016600fe2598035091d008e0118104805f14341d14023801a0054026802b0046404c103938a80470034380801500463f2c36080b500563b140d9901f005e08d40f68ff51e220c0c0478029167a21ec259886f00824002017c00d1d8a185400a86c1016a0604436802f05de07b4788818700f100be00682a1053a3c440c38f568047003436080b5005600547629491040604547338023005e1c0417782a1053a3c447ab8187154221b48959012805f003476280152922399c01186c1016a0454015802f087a11c480986150c724bb2017c203279d00ae00680151d8a1b04805803f1b760134015805300c202d4a4882030096045473390132942008c30a8639225621dc4888667087a112403f802f2001018600680852015014e0068ec500a63e5c13781d30376404c0398f1080a700340dc8ec52922012c80981c11e220a849c183270299012e0068ec52922399c01180b5022a34c469a861b0156400430f8029279e040c21e80c9203e1d3c129901d24ca03aa015c00d002a3b147e5802b039e075c0de80499f2e404c8948f108057003400a803f1b763f2c0268ec50056399c01180490096014ca348185203a187c800846b264200bc90a853b251e041c09d4053801a00fc6dd80151d8a399c011887310be514c02f800d08be399a025c00d0d82012a024c00d1d8a00ac7338023007e36ec3608049009752840824049801a1b0413780b500a6081c43680d1009100ae0068015007e36ec0268ec50d8200ac025901300c221b4034826f016a081c03f80d108d61162034c00d007e36ec00a900b0d8201a4042cf970e2a0412034c0b5053a01640944061801a012c809803f1b7600547e58ec5229a014c0398f1106063fd2029c00d21f2453400a86c11eae09bc05a9129040e3c44068919480970034805870d02090126006817f1d8900fe00680151d8a018400f803f1f2e012c042912900d23c447e5804902fe00340218ec5003e014c43a4085801a402c360901329421854a974069801a012c01f8f97002a3b148948f1100d201e61288f5680d306fc031801f00f2046c61d404b801a402c01f8f970096021469a8015053a34c423186c10132027ca80815101ba0f9430091291e22010c76281bf003e0eac3a480cd2002493430f844b01163f2c093806924ee2132045c00d040a043407080d0810b0034762801522523c440df801f1eae01e40938fcb040a039a03cc28b26de2204428804300c9012e006803f1f2e3b1480580150d82404ca5086150c7207642298667125e214407180d100963d5c1058f1103d63f2c0938c1a8097038c14e805905d900fe006803f002a0aec137804b1e22093c1c488a307d1012e0068ec503a2402c38a80a707a100fe03182bb0116280200ac00d1d8a38740428f9704de0a1400a8dbb003e0744025900b098e1c5401f82fb112e224c86b890f0be24cfa01fc00d1f2e402c38a8e1d01261b0401f81271f9601e478885010d020adc1174079801a3e5c80587151c3a131c360807909c248a42cd85af070901e6525939f139500fe006900b0e2a131c01f828500ca212c4288855121e226404a86d505a20ebc7fa404b801a38740428f97002a36ec76281d1003e00fc137807902360194426886f00fa012c059d0010c3e061203cc00d1c3a02147cb80151b763b140e8801f04de2634059804b2002187c0938fcb00f24dcc7884079801a02147cb8e1d002a36ec137804b200201e48098ec503a207cc05c805913a102e600687010e26116c007901e816700347cb81d1050a01f443788950592022e00680a71f2d01f60068733126a404c2d09000802b016400a405181aa3f2a00bc00d023d00560068029010a3e5c70e86c1002a402c2638715149641f42719229018210e4085807c802b003401480851c3a3e5c1428ec50d8202cc0dc808b03ea01440f880191f96005405481a9200210cc49a4015801a09bc0498d311a6a2cf400a908b0b9a068c62180171fea28641bf83131f71022e00680b3037202141378f971c3a3b143608f11008e022c320887b10de02e40259001004e2d5a05cc00d1f2e24d480085a1003234a2059c00d005202147cb8e1d1d8a02cc78880470376022c43d886f017224d4800846717a2020205cc00d010a09bc04986c1167a0adc00a40b3801a02147cb8ec50d820494809801903a62742042c00d1c3a3b143608d311a6a02146dd8029016a02cc1288f570dd6222486b883f0172402c06180c5018e3c44092940f01aa404c2338fcb0c2a40040eb8864818b) (q (ReplayFast.packedGroup 6 0x2c07a40118056018c0048003002600040778019002e17342e5800b05d603d4036805b0022412a00bc063002600ac00480010052000c0778093013a00540a592ab004e050406c829d27ee48a4352904b01ae38c2004c013006e05a4a1940038006025c02c80150296007c3e492cb0056000c01b85cd00c600540a580590032120c955801f0b4616a422b8169004a006c06d809b20b60d4402a400380b200ac03180230006004c00a4003804210ba000c0010012000c00e400980121ec2000c00100123ed2003c015044e168c2e685a90f924b2c3e587cd0296018c955820d07ca0a6c96280070832115ca198131009e26fc5588de4800f173400a92ab0f924b2c0318017000e4fdc02a8090800f018c0158131000e01dc4df40178b9a0054955867d286604c409693d5002d00ae16580bd0031003600680ca805300340574027801a0e12012c00d0639008e0068152804300343ef401f801a0e1a00ec00d1d95006e0068380803300340414003848a000a00ac00f001a018c4ff838f0079002612382e0800f003401e4003801a001c0018009002a209c40c901e802b000c00380e90013000c00380f91401000e0068007141a3fd400180131401000e00683cd102a000c80f4007801a0e8c007800d074628047fa8003801a000c80d83dd07b23e5c7e5873d000e0bb417781b9040a080c0f581f7202636ec7888ec50c7e010c00f912b0c2a21b467c914d074e0672003c00d07ba3e5c001901b04e20a94151829f1c3a3c447ab8165008e021c00380b110b2215c41f911317564c642fb839f0341001e006800320361cf421a8e1d05da0a7c7ab808705463c44023827101a206e467280b10c7e2164809883f021e08a47e54003803a000c00a800703c60022003c00d1f2e001c1418ff4800f0034011801920163e5c38a801d003600543608021000d008e00e800300320054360846f0eb10086006801920161c5400e801b002a27440f381e503d2068c6dd8fcb0176404a00ec00d0032402c788801d1f2e1c5400180150d8228340198142803b000c00e80098012034200ec00d000600540118dbb0032402c0fd858d0145001e4de8d5d13f1000e00680192016006c00a825f04aa3e5c7ab871500064d4c70e4003801a005412f8f9704aa3d5c13c801920161c54019801b0d82000c6dd80070eb200740f38f11030e448a00ed41f0152042c08c40079b8a0052001c00d002a097c7cb82551eae09e400c900b0e2a006c94d82cd0006001c44b8893109e061c0338f1108a606448094019801a00940108f970036006405389c48033003400d8021003a00940138dbb00323e5a013c00d05ea280200cc0150d8207fc0f2901300323c4413f84ff065645348008893007618cc0c982cc804b0034010800f0805007600680211f2e0054360801d079a018c20790130032009470e8027008a0e847884027801a003c93083a2804b1b0400a801d00c600b404780cf004a46d410c9344804b00349e7806f24210076006801500421b0400e82010032041200ec00d004e3c4400e804d00423e5c0128f5704f21a1c00a802d00361b041d4938b087a119c80980192002184c05081b1092e033a013c00d002a0084012801d00be01340168f97003634c469a81e7008a500c06a858b020e11847e58b850ad60ccc7fa838106d20f5c5b8401d801a00840128f57002a00b47cb801b1c3a021c0138f1103ce500c1f7843d08ce404c800861326be24a487c846d0039009e0068e1d1f2e3d5c13c86870036005436081950c820acc8c589bd081e07f48098fcb0f4a11cc80e4025802a09540068015081e404c01281fd1f96009c3d2901c804f01d400a402588ee0052010c00d002a008412680251b7607e407880d0804b038c0068015004243a47888043049a006c06881f703f63f2c8098127004a09c414e83a51c3a3fd444080d310a2000c0324025849a495c00682ed0856037a010c00d1eae003400a802101ce097a004c00d003600241d1901f011200e44e94021801a00540118dbb003607dc0fd81e31f961094788812700860a2c0ce888110a22634032806b234e008421e90f72001008e00a81f90045006e00d81b90052005200dc00d037200547cb801b1b76077c056901304aa11f200dc00d002a00cc7cb80251c3a06e4360801b008a020478881c7202602fc238807b20160d24a3c401b802a06e48a5800d00363f2c09a81b9002a00cc0978f97004a1b046988d351eae009c80981c71e220ad45594027801a006c7e581311cce04d40dc8015006604bca1d901d004a38746988d350c4e101c08186eb28b62bdc4449001087a0c7a00dc00d002a3e5c01281b90d8207740ed81c3202636ec78880bf0c9a0ad400d4025801a00540128dbb001a06e40138f970053097c07180d0804f00340dc81df173a404a012c00d002a06e40118f97011e017c01380252025009e00681b9005a507c083804d00fe162c6988d3503ba071c7e58f11170a46341788431268900965ce8014804703c4068825e802b003476280150056008c0128dbb009a00340dc8d311a6a4e2c80981c103ae01447884025801a07640e881bf0091008e0068015004a009c0118f110052029407f4029a31a01c2011c00d0046009401380151f2e3fd400683dd033e36ec02f918d17c9009e0068025004609bc7cb801504e2) (ReplayFast.packedGroup 3 0xc000817700050006505805d02de0004072400394020006007800300c6004c00a800100b20014113820d07ee41e4965400580b2000400980150006018c965920d20f209949d6878f260e1292000c05900260054001801900c6002486f93b70efa000401b8691090605d42e6820d011a18ac95584af000e00c2000c0190012004c00a93b706ae000c01580630002027400682eb000a000c0778013002a052c00c80630016009c0038c428013004c01580630012003401580630012000c009800101de0054008800b25560364a19400b8006006403185cb023a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38294 : (runProg 6 (evenMask 217) (s38294,get4 s38294 0) p38294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6695 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h26 h70 h72 h78 h90 h95 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3997 u8 8) u26 26) u72 72) u90 90)
  have u81 := (R (R (R (R Z3998 u8 8) u26 26) u72 72) u90 90)
  have u33 := (R (R (R (R Z3999 u8 8) u26 26) u72 72) u90 90)
  have u97 := (R (R (R (R Z4000 u8 8) u26 26) u72 72) u90 90)
  have u60 := (R (R (R (R (R Z4835 u8 8) u26 26) u72 72) u90 90) u124 124)
  have u62 := (R (R (R (R (R Z4836 u8 8) u26 26) u72 72) u90 90) u126 126)
  have good : Claims4 f s38294 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3263 u95 95),Z7778,(R u1 Z3 1)⟩,⟨Z1031,(R (R (R (R Z4828 u8 8) u26 26) u72 72) u90 90),Z1031,Z1031⟩,⟨(R (R Z1674 u80 80) u95 95),Z5577,(R (R Z1674 u80 80) u95 95),(R (R Z1674 u80 80) u95 95)⟩,⟨(R u113 Z2507 113),Z7102,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3505,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1156,Z4969,Z1156,Z1156⟩,⟨Z1890,Z5807,Z1890,Z1890⟩,⟨Z2681,Z7407,Z2681,Z2681⟩⟩,⟨⟨(R u43 Z521 43),Z3716,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1293,(R (R Z5238 u26 26) u90 90),Z1293,Z1293⟩,⟨(R Z2075 u8 8),Z6450,(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2840,Z7507,Z2840,Z2840⟩⟩,⟨⟨(R (R Z905 u17 17) u26 26),Z3885,(R (R Z905 u17 17) u26 26),(R (R Z905 u17 17) u26 26)⟩,⟨(R Z1513 u95 95),Z5381,(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u107 Z2269 107),Z6793,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7629,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u60 Z3281 60),Z7794,(R u1 Z39 1)⟩,⟨(R Z1068 u17 17),(R (R Z4851 u8 8) u72 72),(R Z1068 u17 17),(R Z1068 u17 17)⟩,⟨(R Z1779 u97 97),(R (R Z5611 u26 26) u90 90),(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R u113 Z2549 113),Z7143,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3557,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1180,Z5006,Z1180,Z1180⟩,⟨Z1964,Z6008,Z1964,Z1964⟩,⟨(R u62 Z2743 62),Z7428,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u16 Z576 16),Z3765,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1378,Z5264,Z1378,Z1378⟩,⟨Z2102,Z6562,Z2102,Z2102⟩,⟨Z2856,Z7554,Z2856,Z2856⟩⟩,⟨⟨(R Z962 u17 17),(R (R Z4768 u8 8) u72 72),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨Z1574,(R (R Z5418 u26 26) u90 90),Z1574,Z1574⟩,⟨(R u109 Z2319 109),Z6823,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u60 Z3063 60),(R Z7663 u95 95),(R u60 Z3063 60),(R u60 Z3063 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3325,Z7833,(R u1 Z90 1)⟩,⟨Z1104,(R (R Z4876 u8 8) u72 72),Z1104,Z1104⟩,⟨Z1840,(R (R Z5646 u26 26) u90 90),Z1840,Z1840⟩,⟨(R u49 Z2588 49),Z7198,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z343,Z3610,Z343,Z343⟩,⟨Z1212,Z5042,Z1212,Z1212⟩,⟨Z1990,Z6315,Z1990,Z1990⟩,⟨Z2787,Z7455,Z2787,Z2787⟩⟩,⟨⟨(R Z617 u80 80),Z3821,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1420 60),Z5302,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2202,Z6600,Z2202,Z2202⟩,⟨Z2877,Z7588,Z2877,Z2877⟩⟩,⟨⟨Z993,(R (R Z4787 u8 8) u72 72),Z993,Z993⟩,⟨Z1591,Z5447,Z1591,Z1591⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6855,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R u45 Z3117 45),Z7718,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z141,Z3418,Z141,Z141⟩,⟨Z1134,Z4930,Z1134,Z1134⟩,⟨Z1870,Z5727,Z1870,Z1870⟩,⟨(R u60 Z2646 60),Z7258,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z455,Z3671,Z455,Z455⟩,⟨Z1238,Z5215,Z1238,Z1238⟩,⟨Z2046,Z6402,Z2046,Z2046⟩,⟨Z2819,Z7478,Z2819,Z2819⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z3862,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z5345 u26 26) u90 90),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2234 107),Z6745,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2893,(R Z7606 u95 95),Z2893,Z2893⟩⟩,⟨⟨Z1009,(R (R Z4805 u8 8) u72 72),Z1009,Z1009⟩,⟨(R u16 Z1635 16),Z5521,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u16 Z2455 16),Z6879,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u62 Z3181 62),Z7754,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u62 Z3267 62),Z7782,(R u1 Z9 1)⟩,⟨Z1035,(R (R (R (R Z4832 u8 8) u26 26) u72 72) u90 90),Z1035,Z1035⟩,⟨Z1731,(R (R Z5590 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2515 113),Z7128,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3521,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1160,(R (R Z4979 u26 26) u90 90),Z1160,Z1160⟩,⟨(R u45 Z1904 45),Z5839,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2700 49),Z7413,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3722,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z5242 u26 26) u90 90),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2080,(R Z6462 u95 95),Z2080,Z2080⟩,⟨Z2844,(R Z7531 u95 95),Z2844,Z2844⟩⟩,⟨⟨Z922,(R (R Z4736 u8 8) u72 72),Z922,Z922⟩,⟨(R Z1518 u95 95),Z5390,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u107 Z2275 107),Z6801,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u60 (R u43 Z3009 43) 60),Z7648,(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3299,(R Z7801 u95 95),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1083,(R (R Z4859 u8 8) u72 72),Z1083,Z1083⟩,⟨Z1784,(R (R Z5620 u26 26) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2553 113),Z7163,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3579,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1187,Z5013,Z1187,Z1187⟩,⟨(R u70 Z1973 70),Z6176,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u62 Z2754 62),Z7432,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z589,Z3793,Z589,Z589⟩,⟨Z1389,Z5270,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6580,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2861,Z7562,Z2861,Z2861⟩⟩,⟨⟨Z971,(R (R Z4772 u8 8) u72 72),Z971,Z971⟩,⟨Z1578,Z5427,Z1578,Z1578⟩,⟨(R u109 Z2323 109),Z6839,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u60 Z3070 60),Z7671,(R u60 Z3070 60),(R u60 Z3070 60)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3339,Z7838,(R u1 Z102 1)⟩,⟨Z1113,(R (R Z4884 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1849,Z5658,Z1849,Z1849⟩,⟨(R u113 Z2603 113),Z7221,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3632,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R Z1222 u8 8),Z5197,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2017,Z6326,Z2017,Z2017⟩,⟨Z2801,Z7459,Z2801,Z2801⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3827,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u60 Z1431 60),Z5317,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u43 Z2211 43),Z6695,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2881,Z7592,Z2881,Z2881⟩⟩,⟨⟨Z997,(R (R Z4791 u8 8) u72 72),Z997,Z997⟩,⟨Z1596,Z5456,Z1596,Z1596⟩,⟨(R u109 Z2360 109),(R Z6860 u95 95),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3147 109),Z7736,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨Z165,Z3463,Z165,Z165⟩,⟨(R u70 Z1138 70),Z4936,(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1877,Z5746,Z1877,Z1877⟩,⟨Z2660,Z7262,Z2660,Z2660⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3680,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1248 u72 72),Z5223,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2050,Z6414,Z2050,Z2050⟩,⟨Z2823,Z7482,Z2823,Z2823⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),Z3868,(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨Z1471,Z5352,Z1471,Z1471⟩,⟨(R u107 Z2240 107),Z6760,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2924 113),(R Z7611 u95 95),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1019,(R (R Z4812 u8 8) u72 72),Z1019,Z1019⟩,⟨(R u16 Z1639 16),Z5537,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2483 u80 80),Z7069,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3211,Z7764,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u60 Z3271 60),Z7786,(R u65 Z21 65)⟩,⟨Z1039,(R (R Z4838 u8 8) u72 72),Z1039,Z1039⟩,⟨(R Z1756 u33 33),(R (R Z5594 u26 26) u90 90),(R Z1756 u33 33),(R Z1756 u33 33)⟩,⟨(R u49 Z2524 49),Z7135,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3528,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1164,(R (R Z4983 u26 26) u90 90),Z1164,Z1164⟩,⟨(R u109 Z1930 109),Z5865,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2714 113),Z7418,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3739,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1360,Z5248,Z1360,Z1360⟩,⟨Z2087,Z6476,Z2087,Z2087⟩,⟨Z2848,Z7535,Z2848,Z2848⟩⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z4741 u8 8) u72 72),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u62 Z1534 62),Z5399,(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u45 Z2306 45),Z6809,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3041 107),Z7653,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3312 u124 124) u126 126),(R Z7810 u95 95),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1093 u81 81),(R (R Z4864 u8 8) u72 72),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u107 Z1815 107),(R (R Z5631 u26 26) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z7169,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z321 u8 8),Z3589,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1196 u95 95),Z5022,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1981,Z6220,Z1981,Z1981⟩,⟨Z2772,(R Z7445 u95 95),Z2772,Z2772⟩⟩,⟨⟨Z605,Z3800,Z605,Z605⟩,⟨Z1400,Z5278,Z1400,Z1400⟩,⟨Z2175,Z6586,Z2175,Z2175⟩,⟨Z2867,Z7572,Z2867,Z2867⟩⟩,⟨⟨(R Z984 u81 81),(R (R Z4776 u8 8) u72 72),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1583,(R (R Z5433 u26 26) u90 90),Z1583,Z1583⟩,⟨(R u109 Z2327 109),Z6846,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u60 Z3075 60),Z7681,(R u60 Z3075 60),(R u60 Z3075 60)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3357,Z7844,(R u65 Z117 65)⟩,⟨(R u70 Z1124 70),(R (R Z4890 u8 8) u72 72),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1853,Z5682,Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z7229,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z351 u72 72),Z3639,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R Z1226 u8 8),Z5201,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2025,Z6336,Z2025,Z2025⟩,⟨Z2809,(R Z7464 u95 95),Z2809,Z2809⟩⟩,⟨⟨(R u109 Z660 109),Z3831,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1444,Z5332,Z1444,Z1444⟩,⟨(R u43 Z2225 43),Z6710,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2885,Z7598,Z2885,Z2885⟩⟩,⟨⟨Z1001,(R (R Z4795 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1627,Z5484,Z1627,Z1627⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6870,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u62 Z3160 62),Z7740,(R u62 Z3160 62),(R u62 Z3160 62)⟩⟩⟩,⟨⟨⟨Z176,Z3491,Z176,Z176⟩,⟨Z1148,Z4943,Z1148,Z1148⟩,⟨Z1882,Z5764,Z1882,Z1882⟩,⟨Z2670,Z7289,Z2670,Z2670⟩⟩,⟨⟨(R u78 Z486 78),Z3694,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1253 u72 72),Z5228,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2055,Z6426,Z2055,Z2055⟩,⟨Z2831,Z7487,Z2831,Z2831⟩⟩,⟨⟨(R u16 Z783 16),Z3876,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1490,Z5363,Z1490,Z1490⟩,⟨(R u43 Z2244 43),Z6783,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2946,Z7619,Z2946,Z2946⟩⟩,⟨⟨Z1023,(R (R Z4817 u8 8) u72 72),Z1023,Z1023⟩,⟨(R u16 Z1645 16),Z5544,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2490 49),Z7077,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3234,(R Z7770 u95 95),Z3234,Z3234⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u62 (R u60 Z3277 60) 62),Z7790,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z1063 u17 17),(R (R Z4845 u8 8) u72 72),(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1772,(R (R Z5603 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u49 Z2529 49),Z7139,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3550,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1168,(R (R Z4987 u26 26) u90 90),Z1168,Z1168⟩,⟨Z1944,Z5984,Z1944,Z1944⟩,⟨(R u113 Z2725 113),Z7422,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z559,Z3760,Z559,Z559⟩,⟨Z1368,Z5260,Z1368,Z1368⟩,⟨(R Z2098 u72 72),(R Z6537 u95 95),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2852,(R Z7543 u95 95),Z2852,Z2852⟩⟩,⟨⟨(R Z957 u17 17),(R (R Z4745 u8 8) u72 72),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u78 Z1553 78),Z5407,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2314 109),Z6814,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u124 124),Z7657,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3318,Z7823,(R u65 Z70 65)⟩,⟨Z1097,(R (R Z4870 u8 8) u72 72),Z1097,Z1097⟩,⟨(R u107 Z1828 107),(R (R Z5638 u26 26) u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),Z7192,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z326,Z3601,Z326,Z326⟩,⟨(R Z1200 u95 95),Z5032,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z1986,Z6304,Z1986,Z1986⟩,⟨Z2783,Z7450,Z2783,Z2783⟩⟩,⟨⟨(R Z613 u80 80),Z3816,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1409 u95 95),Z5284,(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨Z2179,Z6594,Z2179,Z2179⟩,⟨Z2872,Z7576,Z2872,Z2872⟩⟩,⟨⟨Z989,(R (R Z4783 u8 8) u72 72),Z989,Z989⟩,⟨Z1587,(R (R Z5442 u26 26) u90 90),Z1587,Z1587⟩,⟨(R u45 Z2331 45),Z6851,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3105,Z7701,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3385,Z7851,(R u65 Z127 65)⟩,⟨(R u70 Z1129 70),(R (R Z4924 u26 26) u90 90),(R u70 Z1129 70),(R u70 Z1129 70)⟩,⟨Z1862,Z5704,Z1862,Z1862⟩,⟨Z2628,Z7234,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z434 65),Z3654,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1231,Z5207,Z1231,Z1231⟩,⟨Z2038,Z6348,Z2038,Z2038⟩,⟨Z2815,Z7474,Z2815,Z2815⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z3858,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z5340 u26 26) u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u107 Z2229 107),Z6739,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2889,Z7602,Z2889,Z2889⟩⟩,⟨⟨Z1005,(R (R Z4801 u8 8) u72 72),Z1005,Z1005⟩,⟨(R u16 Z1631 16),(R (R Z5509 u26 26) u90 90),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6874,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u62 Z3173 62),(R Z7746 u95 95),(R u62 Z3173 62),(R u62 Z3173 62)⟩⟩⟩,⟨⟨⟨Z187,Z3498,Z187,Z187⟩,⟨Z1152,(R (R Z4953 u26 26) u90 90),Z1152,Z1152⟩,⟨Z1886,Z5782,Z1886,Z1886⟩,⟨Z2677,Z7401,Z2677,Z2677⟩⟩,⟨⟨(R u78 Z503 78),Z3710,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1276 u17 17) u26 26),Z5234,(R (R Z1276 u17 17) u26 26),(R (R Z1276 u17 17) u26 26)⟩,⟨Z2063,Z6438,Z2063,Z2063⟩,⟨Z2836,Z7496,Z2836,Z2836⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),Z3881,(R u16 (R Z800 u14 14) 16),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1500,Z5372,Z1500,Z1500⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6788,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R (R Z2993 u124 124) u126 126),Z7625,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z1027,(R (R Z4822 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1666,Z5561,Z1666,Z1666⟩,⟨(R u49 Z2496 49),Z7091,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3258,(R Z7774 u95 95),Z3258,Z3258⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3264,Z7779,(R u1 Z4 1)⟩,⟨Z1032,(R (R (R (R Z4829 u8 8) u26 26) u72 72) u90 90),Z1032,Z1032⟩,⟨(R (R Z1675 u80 80) u95 95),Z5580,(R (R Z1675 u80 80) u95 95),(R (R Z1675 u80 80) u95 95)⟩,⟨(R u113 Z2508 113),Z7103,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3506,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1157,Z4970,Z1157,Z1157⟩,⟨(R u45 Z1892 45),Z5810,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),Z7408,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3718,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1296,(R (R Z5239 u26 26) u90 90),Z1296,Z1296⟩,⟨Z2076,Z6456,Z2076,Z2076⟩,⟨Z2841,Z7522,Z2841,Z2841⟩⟩,⟨⟨(R Z906 u17 17),Z3886,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1514 u95 95),Z5382,(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u107 Z2270 107),Z6794,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7643,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u60 Z3282 60),Z7795,(R u1 Z43 1)⟩,⟨Z1070,(R (R Z4854 u8 8) u72 72),Z1070,Z1070⟩,⟨(R Z1780 u97 97),(R (R Z5613 u26 26) u90 90),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u113 Z2550 113),Z7144,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3559,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1181,Z5007,Z1181,Z1181⟩,⟨(R Z1965 u6 6),Z6012,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u62 Z2748 62),Z7429,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u16 Z577 16),Z3767,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1383,Z5267,Z1383,Z1383⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6572 u95 95),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2857,Z7557,Z2857,Z2857⟩⟩,⟨⟨Z967,(R (R Z4769 u8 8) u72 72),Z967,Z967⟩,⟨Z1575,Z5420,Z1575,Z1575⟩,⟨(R u109 Z2320 109),Z6824,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u60 Z3065 60),(R Z7665 u95 95),(R u60 Z3065 60),(R u60 Z3065 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3326,Z7835,(R u1 Z91 1)⟩,⟨Z1106,(R (R Z4878 u8 8) u72 72),Z1106,Z1106⟩,⟨Z1841,(R (R Z5649 u26 26) u90 90),Z1841,Z1841⟩,⟨(R u49 Z2590 49),Z7206,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z344,Z3613,Z344,Z344⟩,⟨Z1214,Z5043,Z1214,Z1214⟩,⟨Z1996,Z6316,Z1996,Z1996⟩,⟨Z2795,Z7456,Z2795,Z2795⟩⟩,⟨⟨(R u45 Z634 45),Z3823,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1421,Z5309,Z1421,Z1421⟩,⟨Z2203,Z6674,Z2203,Z2203⟩,⟨Z2878,(R Z7589 u95 95),Z2878,Z2878⟩⟩,⟨⟨Z994,(R (R Z4788 u8 8) u72 72),Z994,Z994⟩,⟨Z1592,Z5448,Z1592,Z1592⟩,⟨(R u109 Z2356 109),(R Z6857 u95 95),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3121 45),(R Z7733 u95 95),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z161,Z3432,Z161,Z161⟩,⟨(R u70 Z1135 70),Z4931,(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1873,Z5738,Z1873,Z1873⟩,⟨Z2647,Z7259,Z2647,Z2647⟩⟩,⟨⟨Z459,Z3672,Z459,Z459⟩,⟨Z1240,Z5218,Z1240,Z1240⟩,⟨Z2047,Z6404,Z2047,Z2047⟩,⟨Z2820,Z7479,Z2820,Z2820⟩⟩,⟨⟨Z724,Z3863,Z724,Z724⟩,⟨Z1466,(R (R Z5346 u26 26) u90 90),Z1466,Z1466⟩,⟨(R u107 Z2237 107),Z6751,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u49 Z2902 49),(R Z7607 u95 95),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1016,(R (R Z4806 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1636,Z5527,Z1636,Z1636⟩,⟨Z2456,Z6880,Z2456,Z2456⟩,⟨(R u62 Z3182 62),Z7755,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u62 Z3268 62),Z7783,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1036,(R (R (R (R Z4833 u8 8) u26 26) u72 72) u90 90),Z1036,Z1036⟩,⟨Z1742,(R (R Z5591 u26 26) u90 90),Z1742,Z1742⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z7130,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3522,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1161,(R (R Z4980 u26 26) u90 90),Z1161,Z1161⟩,⟨(R Z1913 u33 33),Z5842,(R Z1913 u33 33),(R Z1913 u33 33)⟩,⟨(R u113 Z2708 113),Z7414,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3733,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z5243 u26 26) u90 90),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2081,(R Z6464 u95 95),Z2081,Z2081⟩,⟨Z2845,Z7532,Z2845,Z2845⟩⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z4737 u8 8) u72 72),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1519,Z5392,Z1519,Z1519⟩,⟨(R u107 Z2277 107),Z6802,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u43 Z3015 43),Z7650,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3300,(R Z7804 u95 95),(R u65 Z63 65)⟩,⟨(R Z1089 u81 81),(R (R Z4860 u8 8) u72 72),(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u43 Z1789 43),(R (R Z5621 u26 26) u90 90),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),Z7165,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3581,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1190,Z5016,Z1190,Z1190⟩,⟨Z1975,Z6182,Z1975,Z1975⟩,⟨Z2757,Z7433,Z2757,Z2757⟩⟩,⟨⟨Z593,Z3794,Z593,Z593⟩,⟨Z1390,Z5271,Z1390,Z1390⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6582,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2864,Z7566,Z2864,Z2864⟩⟩,⟨⟨Z979,(R (R Z4773 u8 8) u72 72),Z979,Z979⟩,⟨Z1579,Z5430,Z1579,Z1579⟩,⟨(R u109 Z2324 109),Z6842,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u60 Z3071 60),Z7676,(R u60 Z3071 60),(R u60 Z3071 60)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3351,Z7839,(R u1 Z104 1)⟩,⟨(R Z1119 u6 6),(R (R Z4885 u8 8) u72 72),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨Z1850,Z5662,Z1850,Z1850⟩,⟨(R u113 Z2604 113),Z7222,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3633,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1223,Z5198,Z1223,Z1223⟩,⟨Z2018,Z6328,Z2018,Z2018⟩,⟨Z2806,Z7460,Z2806,Z2806⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3828,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u60 Z1432 60),(R (R Z5327 u26 26) u90 90),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2213 43),Z6698,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2882,Z7593,Z2882,Z2882⟩⟩,⟨⟨Z998,(R (R Z4792 u8 8) u72 72),Z998,Z998⟩,⟨Z1597,Z5460,Z1597,Z1597⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6863,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u109 Z3150 109),Z7737,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3469,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u70 Z1140 70),(R (R Z4939 u26 26) u90 90),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1879,Z5749,Z1879,Z1879⟩,⟨Z2661,Z7264,Z2661,Z2661⟩⟩,⟨⟨(R Z483 u26 26),Z3683,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R Z1250 u72 72),Z5224,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2051,Z6416,Z2051,Z2051⟩,⟨Z2827,Z7483,Z2827,Z2827⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z3873,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨Z1472,Z5354,Z1472,Z1472⟩,⟨(R u107 Z2241 107),Z6779,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2928 113),Z7612,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1020,(R (R (R (R Z4813 u8 8) u26 26) u72 72) u90 90),Z1020,Z1020⟩,⟨(R u16 Z1642 16),Z5541,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R Z2484 u80 80),Z7072,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3220,Z7765,Z3220,Z3220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3272,Z7787,(R u65 Z24 65)⟩,⟨Z1040,(R (R Z4841 u8 8) u72 72),Z1040,Z1040⟩,⟨Z1768,(R (R Z5597 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u49 Z2525 49),Z7136,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3545,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1165,(R (R Z4984 u26 26) u90 90),Z1165,Z1165⟩,⟨(R u109 Z1931 109),Z5903,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),Z7419,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3756,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1361,Z5253,Z1361,Z1361⟩,⟨Z2089,Z6478,Z2089,Z2089⟩,⟨Z2849,Z7536,Z2849,Z2849⟩⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z4742 u8 8) u72 72),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5402,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2307 45),(R Z6810 u95 95),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3042 107),Z7654,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3313 u124 124) u126 126),(R Z7813 u95 95),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1094 u81 81),(R (R Z4867 u8 8) u72 72),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨(R u107 Z1818 107),(R (R Z5632 u26 26) u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),Z7172,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z323 u8 8),Z3591,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1197,Z5023,Z1197,Z1197⟩,⟨(R u70 Z1982 70),Z6298,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2773,Z7447,Z2773,Z2773⟩⟩,⟨⟨Z607,Z3810,Z607,Z607⟩,⟨Z1401,Z5279,Z1401,Z1401⟩,⟨Z2176,Z6587,Z2176,Z2176⟩,⟨Z2868,Z7573,Z2868,Z2868⟩⟩,⟨⟨(R Z985 u81 81),(R (R Z4777 u8 8) u72 72),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1584,(R (R Z5435 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u109 Z2328 109),(R Z6848 u95 95),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u60 Z3076 60),Z7683,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3359,Z7845,(R u65 Z118 65)⟩,⟨Z1125,(R (R Z4893 u8 8) u72 72),Z1125,Z1125⟩,⟨Z1856,Z5686,Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R Z7230 u95 95),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,Z3641,Z406,Z406⟩,⟨(R Z1227 u8 8),Z5202,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2026,Z6338,Z2026,Z2026⟩,⟨Z2810,(R Z7467 u95 95),Z2810,Z2810⟩⟩,⟨⟨(R u109 Z663 109),Z3833,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1445,Z5333,Z1445,Z1445⟩,⟨(R u107 Z2226 107),Z6712,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2886,Z7599,Z2886,Z2886⟩⟩,⟨⟨Z1002,(R (R Z4798 u8 8) u72 72),Z1002,Z1002⟩,⟨(R u16 Z1628 16),Z5495,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6871,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u62 Z3163 62),(R Z7743 u95 95),(R u62 Z3163 62),(R u62 Z3163 62)⟩⟩⟩,⟨⟨⟨Z177,Z3493,Z177,Z177⟩,⟨Z1149,Z4945,Z1149,Z1149⟩,⟨Z1883,Z5767,Z1883,Z1883⟩,⟨Z2673,Z7292,Z2673,Z2673⟩⟩,⟨⟨(R u78 Z492 78),Z3696,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1254,Z5229,Z1254,Z1254⟩,⟨Z2057,Z6428,Z2057,Z2057⟩,⟨Z2833,Z7488,Z2833,Z2833⟩⟩,⟨⟨(R u16 Z784 16),Z3877,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1497,Z5364,Z1497,Z1497⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6784,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u62 (R u60 Z2947 60) 62),Z7621,(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩⟩,⟨⟨Z1024,(R (R Z4818 u8 8) u72 72),Z1024,Z1024⟩,⟨Z1647,Z5545,Z1647,Z1647⟩,⟨(R u49 Z2491 49),Z7078,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3236,(R Z7771 u95 95),Z3236,Z3236⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R u62 Z3278 62),Z7791,Z35⟩,⟨(R Z1064 u17 17),(R (R Z4848 u8 8) u72 72),(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1774,(R (R Z5604 u26 26) u90 90),Z1774,Z1774⟩,⟨(R u49 Z2530 49),Z7140,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3551,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1175,(R (R Z4990 u26 26) u90 90),Z1175,Z1175⟩,⟨Z1949,Z5994,Z1949,Z1949⟩,⟨(R u113 Z2726 113),Z7424,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z565,Z3761,Z565,Z565⟩,⟨Z1369,Z5261,Z1369,Z1369⟩,⟨(R Z2099 u72 72),Z6550,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2853,Z7548,Z2853,Z2853⟩⟩,⟨⟨(R Z958 u17 17),(R (R Z4746 u8 8) u72 72),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u78 Z1559 78),Z5408,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2315 109),Z6815,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u60 Z3054 60),Z7658,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3319,Z7825,(R u65 Z71 65)⟩,⟨Z1099,(R (R Z4871 u8 8) u72 72),Z1099,Z1099⟩,⟨(R Z1833 u97 97),(R (R Z5639 u26 26) u90 90),(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u49 Z2577 49),Z7193,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z340,Z3606,Z340,Z340⟩,⟨Z1201,Z5035,Z1201,Z1201⟩,⟨(R u70 Z1987 70),Z6312,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2784 u126 126),Z7451,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R Z614 u80 80),Z3817,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R Z1411 u95 95),Z5288,(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨Z2195,Z6597,Z2195,Z2195⟩,⟨Z2873,Z7577,Z2873,Z2873⟩⟩,⟨⟨Z990,(R (R Z4784 u8 8) u72 72),Z990,Z990⟩,⟨Z1588,Z5443,Z1588,Z1588⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6852,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R u62 (R u45 Z3108 45) 62),Z7704,(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3386,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1130,Z4927,Z1130,Z1130⟩,⟨Z1863,Z5708,Z1863,Z1863⟩,⟨(R u60 Z2636 60),Z7248,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3656,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1232,Z5208,Z1232,Z1232⟩,⟨Z2041,Z6350,Z2041,Z2041⟩,⟨Z2816,Z7475,Z2816,Z2816⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z3859,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5341 u26 26) u90 90),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2230 107),(R Z6740 u95 95),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2890,Z7603,Z2890,Z2890⟩⟩,⟨⟨Z1006,(R (R Z4802 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1632,(R (R Z5512 u26 26) u90 90),Z1632,Z1632⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6875,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u62 Z3176 62),(R Z7747 u95 95),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3500,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1153,Z4955,Z1153,Z1153⟩,⟨Z1887,Z5785,Z1887,Z1887⟩,⟨(R Z2678 u124 124),Z7402,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z509 u90 90),Z3712,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R (R Z1278 u17 17) u26 26),(R (R Z5235 u26 26) u90 90),(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨Z2066,Z6440,Z2066,Z2066⟩,⟨Z2837,Z7497,Z2837,Z2837⟩⟩,⟨⟨Z883,Z3882,Z883,Z883⟩,⟨Z1501,Z5375,Z1501,Z1501⟩,⟨(R u43 Z2249 43),Z6789,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7626,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z1028,(R (R Z4825 u8 8) u72 72),Z1028,Z1028⟩,⟨Z1669,Z5566,Z1669,Z1669⟩,⟨(R u49 Z2499 49),Z7097,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R Z3260 u95 95),(R Z7775 u95 95),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u62 (R u60 Z3265 60) 62),Z7780,(R u1 Z5 1)⟩,⟨Z1033,(R (R (R (R Z4830 u8 8) u26 26) u72 72) u90 90),Z1033,Z1033⟩,⟨(R (R Z1676 u80 80) u95 95),(R (R Z5587 u26 26) u90 90),(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨(R u113 Z2511 113),Z7104,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z194,Z3517,Z194,Z194⟩,⟨Z1158,Z4972,Z1158,Z1158⟩,⟨(R u45 Z1898 45),Z5828,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2688 49),Z7410,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3719,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1299,(R (R Z5240 u26 26) u90 90),Z1299,Z1299⟩,⟨Z2077,Z6458,Z2077,Z2077⟩,⟨Z2842,Z7526,Z2842,Z2842⟩⟩,⟨⟨(R (R Z907 u17 17) u26 26),(R (R Z4734 u8 8) u72 72),(R (R Z907 u17 17) u26 26),(R (R Z907 u17 17) u26 26)⟩,⟨(R Z1515 u95 95),Z5384,(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u107 Z2272 107),Z6797,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2999,(R Z7644 u95 95),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u60 Z3283 60),Z7796,(R u1 Z44 1)⟩,⟨Z1077,(R (R Z4855 u8 8) u72 72),Z1077,Z1077⟩,⟨(R Z1781 u97 97),(R (R Z5618 u26 26) u90 90),(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u113 Z2551 113),Z7159,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3572,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1184,Z5008,Z1184,Z1184⟩,⟨(R Z1967 u6 6),Z6118,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u62 Z2749 62),Z7430,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z579,Z3769,Z579,Z579⟩,⟨Z1385,Z5268,Z1385,Z1385⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6574,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2858,Z7558,Z2858,Z2858⟩⟩,⟨⟨Z968,(R (R Z4770 u8 8) u72 72),Z968,Z968⟩,⟨Z1576,Z5421,Z1576,Z1576⟩,⟨(R u109 Z2321 109),Z6825,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u60 Z3067 60),(R Z7666 u95 95),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3327,Z7836,(R u1 Z92 1)⟩,⟨Z1108,(R (R Z4879 u8 8) u72 72),Z1108,Z1108⟩,⟨Z1843,Z5653,Z1843,Z1843⟩,⟨(R u49 Z2591 49),Z7215,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z345,Z3619,Z345,Z345⟩,⟨Z1216,Z5046,Z1216,Z1216⟩,⟨Z2002,(R Z6320 u95 95),Z2002,Z2002⟩,⟨Z2796,Z7457,Z2796,Z2796⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3825,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u60 Z1422 60),(R (R Z5314 u26 26) u90 90),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2204,Z6693,Z2204,Z2204⟩,⟨Z2879,Z7590,Z2879,Z2879⟩⟩,⟨⟨Z995,(R (R Z4789 u8 8) u72 72),Z995,Z995⟩,⟨Z1593,Z5450,Z1593,Z1593⟩,⟨(R u109 Z2357 109),(R Z6858 u95 95),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 Z3143 109),Z7734,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3439,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1136,Z4932,Z1136,Z1136⟩,⟨Z1875,Z5739,Z1875,Z1875⟩,⟨(R u60 Z2648 60),Z7260,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z463,Z3675,Z463,Z463⟩,⟨Z1242,Z5221,Z1242,Z1242⟩,⟨Z2048,Z6406,Z2048,Z2048⟩,⟨Z2821,Z7480,Z2821,Z2821⟩⟩,⟨⟨(R u16 Z732 16),Z3864,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1467,(R (R Z5348 u26 26) u90 90),Z1467,Z1467⟩,⟨(R u107 Z2238 107),Z6755,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2916,(R Z7608 u95 95),Z2916,Z2916⟩⟩,⟨⟨Z1017,(R (R Z4808 u8 8) u72 72),Z1017,Z1017⟩,⟨(R u16 Z1637 16),Z5531,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2478,Z6883,Z2478,Z2478⟩,⟨(R u62 Z3183 62),Z7759,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u60 Z3269 60),Z7784,(R u65 Z19 65)⟩,⟨Z1037,(R (R (R (R Z4834 u8 8) u26 26) u72 72) u90 90),Z1037,Z1037⟩,⟨(R Z1754 u33 33),(R (R Z5592 u26 26) u90 90),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨Z2522,Z7132,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z213 1),Z3524,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1162,(R (R Z4981 u26 26) u90 90),Z1162,Z1162⟩,⟨(R u109 Z1918 109),Z5856,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2712 113),(R Z7415 u95 95),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3735,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R Z5246 u26 26) u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2083,Z6468,Z2083,Z2083⟩,⟨Z2846,Z7533,Z2846,Z2846⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R (R (R Z4738 u8 8) u26 26) u72 72) u90 90),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u62 Z1523 62),Z5393,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2297 45),Z6803,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u43 Z3018 43),Z7651,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3310,(R Z7806 u95 95),(R u65 Z64 65)⟩,⟨(R Z1090 u81 81),(R (R Z4861 u8 8) u72 72),(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u43 Z1792 43),(R (R Z5624 u26 26) u90 90),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2555 113),Z7167,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z300,Z3582,Z300,Z300⟩,⟨Z1193,Z5017,Z1193,Z1193⟩,⟨(R u70 Z1976 70),Z6188,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2763,Z7435,Z2763,Z2763⟩⟩,⟨⟨Z594,Z3795,Z594,Z594⟩,⟨Z1394,Z5273,Z1394,Z1394⟩,⟨Z2155,Z6584,Z2155,Z2155⟩,⟨Z2865,Z7568,Z2865,Z2865⟩⟩,⟨⟨Z980,(R (R Z4774 u8 8) u72 72),Z980,Z980⟩,⟨Z1581,(R (R Z5431 u26 26) u90 90),Z1581,Z1581⟩,⟨(R u109 Z2325 109),Z6843,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u60 Z3073 60),Z7678,(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3352,Z7842,(R u65 Z115 65)⟩,⟨Z1122,(R (R Z4888 u8 8) u72 72),Z1122,Z1122⟩,⟨Z1851,Z5667,Z1851,Z1851⟩,⟨(R u113 Z2605 113),Z7223,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3635,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1224 u8 8),Z5199,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2022,Z6332,Z2022,Z2022⟩,⟨Z2807,(R Z7462 u95 95),Z2807,Z2807⟩⟩,⟨⟨(R u109 Z657 109),Z3829,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u60 Z1433 60),Z5330,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u43 Z2222 43),Z6700,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2883,Z7594,Z2883,Z2883⟩⟩,⟨⟨Z999,(R (R Z4793 u8 8) u72 72),Z999,Z999⟩,⟨Z1625,Z5477,Z1625,Z1625⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6865,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3151 109),Z7738,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3488,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u70 Z1141 70),Z4940,(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1880,Z5757,Z1880,Z1880⟩,⟨Z2666,Z7283,Z2666,Z2666⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3684,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1251 u72 72),Z5226,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2052,(R Z6418 u95 95),Z2052,Z2052⟩,⟨Z2828,Z7484,Z2828,Z2828⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z3874,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1477,Z5356,Z1477,Z1477⟩,⟨Z2242,Z6780,Z2242,Z2242⟩,⟨(R u113 Z2934 113),Z7613,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1021,(R (R Z4814 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1643,Z5542,Z1643,Z1643⟩,⟨(R Z2485 u80 80),Z7073,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3229,Z7768,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u62 (R u60 Z3275 60) 62),Z7788,(R u65 Z25 65)⟩,⟨Z1041,(R (R Z4842 u8 8) u72 72),Z1041,Z1041⟩,⟨Z1769,(R (R Z5599 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u49 Z2526 49),(R Z7137 u95 95),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3546,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1166,(R (R Z4985 u26 26) u90 90),Z1166,Z1166⟩,⟨(R Z1939 u97 97),Z5972,(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨(R u113 Z2719 113),Z7420,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3758,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1362,Z5257,Z1362,Z1362⟩,⟨Z2092,Z6480,Z2092,Z2092⟩,⟨Z2850,Z7537,Z2850,Z2850⟩⟩,⟨⟨Z936,(R (R Z4743 u8 8) u72 72),Z936,Z936⟩,⟨Z1547,Z5403,Z1547,Z1547⟩,⟨(R u45 Z2309 45),Z6812,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3044 107),Z7655,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3315 u124 124),(R Z7814 u95 95),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1095,(R (R Z4868 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u107 Z1819 107),(R (R Z5633 u26 26) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2574,Z7189,Z2574,Z2574⟩⟩,⟨⟨(R Z324 u8 8),Z3598,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1198 u95 95),Z5025,(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨(R u70 Z1984 70),Z6300,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2781 u126 126),Z7448,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z611,Z3811,Z611,Z611⟩,⟨(R Z1407 u95 95),Z5280,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨Z2177,Z6588,Z2177,Z2177⟩,⟨Z2869,Z7574,Z2869,Z2869⟩⟩,⟨⟨(R Z986 u81 81),(R (R Z4779 u8 8) u72 72),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1585,(R (R Z5437 u26 26) u90 90),Z1585,Z1585⟩,⟨Z2329,Z6849,Z2329,Z2329⟩,⟨(R u60 Z3077 60),Z7684,(R u60 Z3077 60),(R u60 Z3077 60)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3382,Z7848,(R u65 Z125 65)⟩,⟨(R u70 Z1127 70),(R (R Z4894 u8 8) u72 72),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1858,Z5697,Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z7232,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3652,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1228,Z5203,Z1228,Z1228⟩,⟨Z2029,Z6344,Z2029,Z2029⟩,⟨Z2811,Z7468,Z2811,Z2811⟩⟩,⟨⟨(R u109 Z664 109),Z3835,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1447,Z5336,Z1447,Z1447⟩,⟨(R u107 Z2227 107),Z6733,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2887,Z7600,Z2887,Z2887⟩⟩,⟨⟨Z1003,(R (R Z4799 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1629,Z5499,Z1629,Z1629⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6872,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u62 Z3169 62),(R Z7744 u95 95),(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩⟩,⟨⟨⟨Z181,Z3495,Z181,Z181⟩,⟨Z1150,Z4946,Z1150,Z1150⟩,⟨Z1884,Z5770,Z1884,Z1884⟩,⟨(R Z2675 u124 124),Z7398,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u78 Z496 78),Z3707,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1267,Z5230,Z1267,Z1267⟩,⟨Z2060,Z6430,Z2060,Z2060⟩,⟨Z2834,Z7491,Z2834,Z2834⟩⟩,⟨⟨(R u16 Z787 16),Z3878,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1498,Z5367,Z1498,Z1498⟩,⟨(R u43 Z2246 43),(R Z6785 u95 95),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u62 Z2952 62),Z7623,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z1025,(R (R Z4819 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1662,Z5546,Z1662,Z1662⟩,⟨(R u49 Z2492 49),Z7079,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3239,(R Z7772 u95 95),Z3239,Z3239⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R u62 Z3279 62),Z7792,(R u1 Z37 1)⟩,⟨(R Z1065 u17 17),(R (R Z4849 u8 8) u72 72),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1775,(R (R Z5607 u26 26) u90 90),Z1775,Z1775⟩,⟨(R u49 Z2531 49),Z7141,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3553,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1177,Z4996,Z1177,Z1177⟩,⟨Z1955,Z5996,Z1955,Z1955⟩,⟨Z2731,Z7425,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z566 16),Z3762,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1371,Z5262,Z1371,Z1371⟩,⟨(R Z2100 u72 72),Z6554,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2854,Z7552,Z2854,Z2854⟩⟩,⟨⟨(R Z959 u17 17),(R (R Z4747 u8 8) u72 72),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R (R Z1567 u90 90) u126 126),Z5411,(R (R Z1567 u90 90) u126 126),(R (R Z1567 u90 90) u126 126)⟩,⟨(R u109 Z2316 109),Z6816,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u60 Z3057 60),Z7659,(R u60 Z3057 60),(R u60 Z3057 60)⟩⟩⟩,⟨⟨⟨Z88,Z3320,Z7828,Z88⟩,⟨Z1100,(R (R Z4872 u8 8) u72 72),Z1100,Z1100⟩,⟨Z1837,(R (R Z5642 u26 26) u90 90),Z1837,Z1837⟩,⟨(R u49 Z2578 49),Z7196,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z341,Z3608,Z341,Z341⟩,⟨Z1205,Z5036,Z1205,Z1205⟩,⟨(R u70 Z1988 70),Z6313,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2785 u126 126),(R Z7453 u95 95),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z615,Z3818,Z615,Z615⟩,⟨(R Z1412 u95 95),Z5291,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2197,Z6598,Z2197,Z2197⟩,⟨Z2875,Z7579,Z2875,Z2875⟩⟩,⟨⟨Z991,(R (R Z4785 u8 8) u72 72),Z991,Z991⟩,⟨Z1589,Z5445,Z1589,Z1589⟩,⟨(R u45 Z2334 45),Z6853,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u62 (R u45 Z3111 45) 62),(R Z7708 u95 95),(R u62 (R u45 Z3111 45) 62),(R u62 (R u45 Z3111 45) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3388,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u70 Z1131 70),Z4928,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1866,Z5713,Z1866,Z1866⟩,⟨(R u60 Z2642 60),Z7253,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3658,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1234,(R (R Z5209 u26 26) u90 90),Z1234,Z1234⟩,⟨Z2043,Z6366,Z2043,Z2043⟩,⟨Z2817,Z7476,Z2817,Z2817⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z3860,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R (R Z1463 u90 90) u124 124),(R (R Z5342 u26 26) u90 90),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u107 Z2232 107),Z6742,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2891,Z7604,Z2891,Z2891⟩⟩,⟨⟨Z1007,(R (R Z4803 u8 8) u72 72),Z1007,Z1007⟩,⟨(R u16 Z1633 16),(R (R Z5514 u26 26) u90 90),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6876,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u62 Z3179 62),Z7750,(R u62 Z3179 62),(R u62 Z3179 62)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3501,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1154,Z4961,Z1154,Z1154⟩,⟨Z1888,Z5791,Z1888,Z1888⟩,⟨(R Z2679 u124 124),Z7405,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z512,Z3713,Z512,Z512⟩,⟨(R (R Z1279 u17 17) u26 26),(R (R Z5236 u26 26) u90 90),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨(R Z2072 u8 8),Z6442,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2838,Z7499,Z2838,Z2838⟩⟩,⟨⟨Z895,Z3883,Z895,Z895⟩,⟨Z1509,Z5377,Z1509,Z1509⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6790,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7627,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z1029,(R (R (R (R Z4826 u8 8) u26 26) u72 72) u90 90),Z1029,Z1029⟩,⟨(R (R Z1672 u80 80) u95 95),Z5573,(R (R Z1672 u80 80) u95 95),(R (R Z1672 u80 80) u95 95)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7098,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨(R Z3261 u95 95),Z7776,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u62 Z3266 62),Z7781,(R u1 Z8 1)⟩,⟨Z1034,(R (R (R (R Z4831 u8 8) u26 26) u72 72) u90 90),Z1034,Z1034⟩,⟨(R Z1677 u80 80),(R (R Z5589 u26 26) u90 90),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R u113 Z2512 113),Z7109,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3519,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1159,Z4973,Z1159,Z1159⟩,⟨(R u45 Z1899 45),Z5831,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2694 49),Z7411,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3721,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R Z5241 u26 26) u90 90),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2078,Z6460,Z2078,Z2078⟩,⟨Z2843,Z7527,Z2843,Z2843⟩⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R (R Z4735 u8 8) u72 72),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨(R Z1516 u95 95),Z5389,(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u107 Z2273 107),Z6800,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7645,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3298,(R Z7799 u95 95),(R u1 Z45 1)⟩,⟨Z1082,(R (R Z4858 u8 8) u72 72),Z1082,Z1082⟩,⟨(R Z1782 u97 97),(R (R Z5619 u26 26) u90 90),(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u113 Z2552 113),Z7160,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3578,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1186,Z5012,Z1186,Z1186⟩,⟨(R Z1969 u6 6),Z6134,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2750,Z7431,Z2750,Z2750⟩⟩,⟨⟨(R u16 Z582 16),Z3774,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1388,Z5269,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6576,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2859,Z7561,Z2859,Z2859⟩⟩,⟨⟨Z970,(R (R (R (R Z4771 u8 8) u26 26) u72 72) u90 90),Z970,Z970⟩,⟨Z1577,Z5426,Z1577,Z1577⟩,⟨(R u109 Z2322 109),Z6833,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u60 Z3069 60),Z7668,(R u60 Z3069 60),(R u60 Z3069 60)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3328,Z7837,(R u1 Z100 1)⟩,⟨Z1110,(R (R Z4882 u8 8) u72 72),Z1110,Z1110⟩,⟨Z1847,Z5657,Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z7217,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z346,Z3620,Z346,Z346⟩,⟨Z1219,Z5196,Z1219,Z1219⟩,⟨Z2006,Z6324,Z2006,Z2006⟩,⟨Z2797,Z7458,Z2797,Z2797⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3826,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u60 Z1423 60),Z5316,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2206,Z6694,Z2206,Z2206⟩,⟨Z2880,Z7591,Z2880,Z2880⟩⟩,⟨⟨Z996,(R (R Z4790 u8 8) u72 72),Z996,Z996⟩,⟨Z1594,Z5454,Z1594,Z1594⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6859 u95 95),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u109 Z3145 109),Z7735,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3460,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u70 Z1137 70),Z4933,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1876,Z5743,Z1876,Z1876⟩,⟨Z2651,Z7261,Z2651,Z2651⟩⟩,⟨⟨Z474,Z3677,Z474,Z474⟩,⟨Z1245,(R (R Z5222 u26 26) u90 90),Z1245,Z1245⟩,⟨Z2049,Z6410,Z2049,Z2049⟩,⟨Z2822,Z7481,Z2822,Z2822⟩⟩,⟨⟨Z750,Z3866,Z750,Z750⟩,⟨Z1468,(R (R Z5351 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u107 Z2239 107),Z6758,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2921 113),(R Z7610 u95 95),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1018,(R (R Z4809 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1638,Z5533,Z1638,Z1638⟩,⟨Z2482,Z7044,Z2482,Z2482⟩,⟨(R u62 Z3184 62),Z7761,(R u62 Z3184 62),(R u62 Z3184 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u60 Z3270 60),Z7785,(R u65 Z20 65)⟩,⟨Z1038,(R (R (R (R Z4837 u8 8) u26 26) u72 72) u90 90),Z1038,Z1038⟩,⟨(R Z1755 u33 33),(R (R Z5593 u26 26) u90 90),(R Z1755 u33 33),(R Z1755 u33 33)⟩,⟨(R u49 Z2523 49),Z7133,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3525,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1163,(R (R Z4982 u26 26) u90 90),Z1163,Z1163⟩,⟨(R u109 Z1924 109),Z5859,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2713 113),Z7417,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3737,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1306 u81 81),Z5247,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2086,Z6472,Z2086,Z2086⟩,⟨Z2847,Z7534,Z2847,Z2847⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z4740 u8 8) u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u62 Z1528 62),Z5396,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u45 Z2300 45),Z6808,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3037 107),(R Z7652 u95 95),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3311 u124 124) u126 126),(R Z7808 u95 95),(R u65 Z65 65)⟩,⟨(R Z1091 u81 81),(R (R Z4863 u8 8) u72 72),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u43 Z1793 43),(R (R Z5625 u26 26) u90 90),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2556 113),Z7168,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z320,Z3585,Z320,Z320⟩,⟨(R Z1195 u95 95),Z5021,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R u70 Z1979 70),Z6218,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2764,Z7444,Z2764,Z2764⟩⟩,⟨⟨Z599,Z3799,Z599,Z599⟩,⟨Z1395,Z5276,Z1395,Z1395⟩,⟨Z2169,Z6585,Z2169,Z2169⟩,⟨Z2866,Z7569,Z2866,Z2866⟩⟩,⟨⟨(R Z983 u81 81),(R (R Z4775 u8 8) u72 72),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1582,(R (R Z5432 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u109 Z2326 109),Z6844,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u60 Z3074 60),Z7680,(R u60 Z3074 60),(R u60 Z3074 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3353,Z7843,(R u65 Z116 65)⟩,⟨Z1123,(R (R Z4889 u8 8) u72 72),Z1123,Z1123⟩,⟨Z1852,Z5679,Z1852,Z1852⟩,⟨(R u113 Z2613 113),Z7228,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3637,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1225 u8 8),Z5200,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2023,Z6334,Z2023,Z2023⟩,⟨Z2808,(R Z7463 u95 95),Z2808,Z2808⟩⟩,⟨⟨(R u109 Z659 109),Z3830,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1434 u26 26),Z5331,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2224 43),Z6709,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2884,(R Z7597 u95 95),Z2884,Z2884⟩⟩,⟨⟨Z1000,(R (R Z4794 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1626,Z5483,Z1626,Z1626⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6869,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3153 u126 126),Z7739,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z175,Z3489,Z175,Z175⟩,⟨Z1143,Z4942,Z1143,Z1143⟩,⟨Z1881,Z5763,Z1881,Z1881⟩,⟨Z2667,Z7288,Z2667,Z2667⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3691,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1252 u72 72),Z5227,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2054,Z6422,Z2054,Z2054⟩,⟨Z2830,Z7485,Z2830,Z2830⟩⟩,⟨⟨(R Z776 u95 95),Z3875,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1483,Z5357,Z1483,Z1483⟩,⟨(R u43 Z2243 43),Z6781,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u113 Z2937 113),Z7618,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1022,(R (R Z4816 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u16 Z1644 16),Z5543,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R Z2486 u80 80),Z7076,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3232,(R Z7769 u95 95),Z3232,Z3232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u62 (R u60 Z3276 60) 62),Z7789,(R u65 Z28 65)⟩,⟨Z1044,(R (R Z4844 u8 8) u72 72),Z1044,Z1044⟩,⟨Z1771,(R (R Z5602 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u49 Z2528 49),Z7138,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3547,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1167,(R (R Z4986 u26 26) u90 90),Z1167,Z1167⟩,⟨Z1943,Z5978,Z1943,Z1943⟩,⟨(R u113 Z2720 113),Z7421,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3759,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1365,Z5259,Z1365,Z1365⟩,⟨(R Z2097 u72 72),Z6488,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2851,Z7538,Z2851,Z2851⟩⟩,⟨⟨Z941,(R (R Z4744 u8 8) u72 72),Z941,Z941⟩,⟨(R u78 Z1548 78),Z5404,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u45 Z2312 45),Z6813,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3045 107),Z7656,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3316 u124 124) u126 126),(R Z7817 u95 95),(R u65 Z69 65)⟩,⟨Z1096,(R (R Z4869 u8 8) u72 72),Z1096,Z1096⟩,⟨(R u107 Z1827 107),(R (R Z5637 u26 26) u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,Z7190,Z2575,Z2575⟩⟩,⟨⟨(R Z325 u8 8),Z3599,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1199 u95 95),Z5031,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u70 Z1985 70),Z6302,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2782 u126 126),Z7449,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z612 u80 80),Z3813,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1408 u95 95),Z5281,(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2178,Z6590,Z2178,Z2178⟩,⟨Z2870,Z7575,Z2870,Z2870⟩⟩,⟨⟨(R Z988 u81 81),(R (R Z4780 u8 8) u72 72),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1586,(R (R Z5439 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u45 Z2330 45),Z6850,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u60 Z3078 60),Z7687,(R u60 Z3078 60),(R u60 Z3078 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3384,Z7850,(R u65 Z126 65)⟩,⟨Z1128,(R (R Z4900 u8 8) u72 72),Z1128,Z1128⟩,⟨Z1859,Z5701,Z1859,Z1859⟩,⟨Z2626,Z7233,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z414 1),Z3653,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1229,Z5204,Z1229,Z1229⟩,⟨Z2032,Z6346,Z2032,Z2032⟩,⟨Z2812,Z7469,Z2812,Z2812⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z3854,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1456,Z5339,Z1456,Z1456⟩,⟨(R u107 Z2228 107),Z6735,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2888,Z7601,Z2888,Z2888⟩⟩,⟨⟨Z1004,(R (R (R (R Z4800 u8 8) u26 26) u72 72) u90 90),Z1004,Z1004⟩,⟨Z1630,Z5505,Z1630,Z1630⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6873,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u62 Z3171 62),(R Z7745 u95 95),(R u62 Z3171 62),(R u62 Z3171 62)⟩⟩⟩,⟨⟨⟨Z182,Z3496,Z182,Z182⟩,⟨Z1151,Z4952,Z1151,Z1151⟩,⟨Z1885,Z5779,Z1885,Z1885⟩,⟨(R Z2676 u124 124),Z7399,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u78 Z498 78),Z3708,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R (R Z1275 u17 17) u26 26),Z5231,(R (R Z1275 u17 17) u26 26),(R (R Z1275 u17 17) u26 26)⟩,⟨Z2061,Z6434,Z2061,Z2061⟩,⟨Z2835,Z7492,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z796 16),Z3880,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1499,Z5368,Z1499,Z1499⟩,⟨(R u43 Z2247 43),Z6787,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u62 (R u60 Z2958 60) 62),Z7624,(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩⟩,⟨⟨Z1026,(R (R Z4821 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1664,Z5547,Z1664,Z1664⟩,⟨(R u49 Z2495 49),Z7086,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3242,(R Z7773 u95 95),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R u62 Z3280 62),Z7793,(R u1 Z38 1)⟩,⟨(R Z1067 u17 17),(R (R Z4850 u8 8) u72 72),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨(R Z1778 u97 97),(R (R Z5609 u26 26) u90 90),(R Z1778 u97 97),(R Z1778 u97 97)⟩,⟨(R u49 Z2532 49),Z7142,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3555,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1178,Z4997,Z1178,Z1178⟩,⟨Z1960,Z6006,Z1960,Z1960⟩,⟨Z2734,(R Z7426 u95 95),Z2734,Z2734⟩⟩,⟨⟨Z568,Z3763,Z568,Z568⟩,⟨Z1377,Z5263,Z1377,Z1377⟩,⟨(R Z2101 u72 72),Z6558,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2855,Z7553,Z2855,Z2855⟩⟩,⟨⟨(R Z960 u17 17),(R (R Z4750 u8 8) u72 72),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1573,Z5414,Z1573,Z1573⟩,⟨(R u109 Z2317 109),Z6820,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u60 Z3061 60),(R Z7660 u95 95),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3322,Z7832,(R u1 Z89 1)⟩,⟨Z1102,(R (R Z4875 u8 8) u72 72),Z1102,Z1102⟩,⟨Z1838,(R (R Z5643 u26 26) u90 90),Z1838,Z1838⟩,⟨(R u49 Z2579 49),Z7197,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z342,Z3609,Z342,Z342⟩,⟨Z1208,Z5038,Z1208,Z1208⟩,⟨(R u70 Z1989 70),Z6314,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2786 u126 126),Z7454,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R Z616 u80 80),Z3820,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1413,Z5299,Z1413,Z1413⟩,⟨Z2201,Z6599,Z2201,Z2201⟩,⟨Z2876,Z7584,Z2876,Z2876⟩⟩,⟨⟨Z992,(R (R (R (R Z4786 u8 8) u26 26) u72 72) u90 90),Z992,Z992⟩,⟨Z1590,Z5446,Z1590,Z1590⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6854,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7709 u95 95),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩⟩,⟨⟨⟨Z139,Z3417,Z139,Z139⟩,⟨(R u70 Z1133 70),Z4929,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1869,Z5718,Z1869,Z1869⟩,⟨(R u60 Z2645 60),(R Z7257 u95 95),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨(R u65 Z449 65),Z3670,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1236,Z5212,Z1236,Z1236⟩,⟨Z2044,Z6368,Z2044,Z2044⟩,⟨Z2818,Z7477,Z2818,Z2818⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),Z3861,(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨(R Z1464 u124 124),(R (R Z5343 u26 26) u90 90),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u107 Z2233 107),Z6744,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2892,(R Z7605 u95 95),Z2892,Z2892⟩⟩,⟨⟨Z1008,(R (R Z4804 u8 8) u72 72),Z1008,Z1008⟩,⟨Z1634,(R (R Z5517 u26 26) u90 90),Z1634,Z1634⟩,⟨Z2435,Z6878,Z2435,Z2435⟩,⟨(R u62 Z3180 62),Z7752,(R u62 Z3180 62),(R u62 Z3180 62)⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3503,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1155,Z4962,Z1155,Z1155⟩,⟨Z1889,Z5792,Z1889,Z1889⟩,⟨(R Z2680 u124 124),Z7406,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u43 Z519 43),Z3715,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1292,(R (R Z5237 u26 26) u90 90),Z1292,Z1292⟩,⟨(R Z2074 u8 8),Z6446,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2839,Z7503,Z2839,Z2839⟩⟩,⟨⟨(R (R Z904 u17 17) u26 26),Z3884,(R (R Z904 u17 17) u26 26),(R (R Z904 u17 17) u26 26)⟩,⟨Z1510,Z5378,Z1510,Z1510⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6792,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7628,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z1030,(R (R (R (R Z4827 u8 8) u26 26) u72 72) u90 90),Z1030,Z1030⟩,⟨(R Z1673 u95 95),Z5576,(R Z1673 u95 95),(R Z1673 u95 95)⟩,⟨(R u113 Z2506 113),Z7101,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3262 u95 95),Z7777,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38294 ok38294)
